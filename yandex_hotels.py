#!/usr/bin/env python3
"""Поиск отелей с телефоном и без сайта через API Поиска по организациям Яндекс Карт."""

from __future__ import annotations

import argparse
import csv
import http.client
import json
import math
import os
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass
from datetime import datetime, timezone
from email.utils import parsedate_to_datetime
from pathlib import Path
from typing import Any, Optional

API_URL = "https://search-maps.yandex.ru/v1/"
DEFAULT_QUERY = "отели"
DEFAULT_LANG = "ru_RU"
DEFAULT_CATEGORY_CLASS = "hotels"
DEFAULT_OUTPUT = "hotels.csv"
PAGE_SIZE = 50
MAX_SKIP = 1000
MAX_ATTEMPTS = 5
REQUEST_TIMEOUT = 20.0
EARTH_RADIUS_M = 6_371_008.8
USER_AGENT = "yandex-hotels-finder/1.0"
DEFAULT_REFERER = "https://yandex.ru/"

CSV_COLUMNS = (
    "id",
    "name",
    "address",
    "phones",
    "categories",
    "latitude",
    "longitude",
    "distance_m",
    "uri",
)

HOTEL_CATEGORY_CLASSES = frozenset({"hotels", "hotel"})
HOTEL_CATEGORY_NAMES = frozenset(
    {"отели", "отель", "гостиницы", "гостиница", "hotels", "hotel"}
)


class YandexMapsError(RuntimeError):
    """Ошибка обращения к API Яндекс Карт или некорректный ответ API."""

    def __init__(self, message: str, status: Optional[int] = None) -> None:
        super().__init__(message)
        self.status = status


@dataclass(frozen=True)
class BoundingBox:
    lon_min: float
    lat_min: float
    lon_max: float
    lat_max: float

    def to_bbox_param(self) -> str:
        return (
            f"{self.lon_min:.10f},{self.lat_min:.10f}"
            f"~{self.lon_max:.10f},{self.lat_max:.10f}"
        )


@dataclass(frozen=True)
class Hotel:
    org_id: str
    name: str
    address: str
    phones: tuple[str, ...]
    categories: tuple[str, ...]
    latitude: float
    longitude: float
    distance_m: float
    uri: str


@dataclass
class SearchOutcome:
    hotels: list[Hotel]
    pages: int
    fetched_features: int
    found_reported: Optional[int]
    truncated: bool


def validate_point_and_radius(lat: float, lon: float, radius_m: float) -> None:
    if not math.isfinite(lat) or not -90.0 <= lat <= 90.0:
        raise ValueError("Широта --lat должна быть числом от -90 до 90.")
    if not math.isfinite(lon) or not -180.0 <= lon <= 180.0:
        raise ValueError("Долгота --lon должна быть числом от -180 до 180.")
    if not math.isfinite(radius_m) or radius_m <= 0.0:
        raise ValueError("Радиус --radius должен быть положительным числом метров.")


def build_search_boxes(lat: float, lon: float, radius_m: float) -> list[BoundingBox]:
    """Строит прямоугольники, покрывающие круг поиска.

    API принимает только прямоугольную область, поэтому круг сначала
    описывается охватывающим bbox, а точная проверка радиуса выполняется
    потом по формуле гаверсинуса. У антимеридиана bbox разбивается на два.
    """
    validate_point_and_radius(lat, lon, radius_m)

    angular = radius_m / EARTH_RADIUS_M
    if angular >= math.pi:
        return [BoundingBox(-180.0, -90.0, 180.0, 90.0)]

    delta_lat = math.degrees(angular)
    lat_min = max(-90.0, lat - delta_lat)
    lat_max = min(90.0, lat + delta_lat)

    # Если круг накрывает полюс, он занимает все долготы. В этом случае
    # также страхуемся от деления на косинус широты, близкий к нулю.
    if abs(lat) + delta_lat >= 90.0:
        return [BoundingBox(-180.0, lat_min, 180.0, lat_max)]

    sin_delta_lon = math.sin(angular) / math.cos(math.radians(lat))
    delta_lon = math.degrees(math.asin(min(1.0, sin_delta_lon)))

    left = lon - delta_lon
    right = lon + delta_lon
    eps = 1e-7

    if left < -180.0 - eps:
        return [
            BoundingBox(-180.0, lat_min, right, lat_max),
            BoundingBox(left + 360.0, lat_min, 180.0, lat_max),
        ]
    if right > 180.0 + eps:
        return [
            BoundingBox(left, lat_min, 180.0, lat_max),
            BoundingBox(-180.0, lat_min, right - 360.0, lat_max),
        ]

    return [
        BoundingBox(
            max(-180.0, left),
            lat_min,
            min(180.0, right),
            lat_max,
        )
    ]


def haversine_m(lat1: float, lon1: float, lat2: float, lon2: float) -> float:
    """Расстояние между двумя точками по сфере, в метрах."""
    phi1 = math.radians(lat1)
    phi2 = math.radians(lat2)
    delta_phi = math.radians(lat2 - lat1)
    delta_lambda = math.radians(lon2 - lon1)

    value = (
        math.sin(delta_phi / 2.0) ** 2
        + math.cos(phi1) * math.cos(phi2) * math.sin(delta_lambda / 2.0) ** 2
    )
    return 2.0 * EARTH_RADIUS_M * math.asin(math.sqrt(min(1.0, max(0.0, value))))


def extract_phone_numbers(raw_phones: Any) -> tuple[str, ...]:
    """Возвращает телефоны из поля Phones, игнорируя факсы и дубли."""
    if not isinstance(raw_phones, list):
        return ()

    phones: list[str] = []
    for item in raw_phones:
        if not isinstance(item, Mapping):
            continue

        raw_type = str(item.get("type") or "").strip().casefold()
        # В Phones могут быть не только телефоны (например, факс).
        # Тип phone_fax считается телефоном, тип fax — нет.
        if raw_type and not ("phone" in raw_type or "tel" in raw_type):
            continue

        formatted = item.get("formatted")
        if not isinstance(formatted, str) or not formatted.strip():
            formatted = item.get("number")
        if not isinstance(formatted, str):
            continue

        number = formatted.strip()
        if number and number not in phones:
            phones.append(number)

    return tuple(phones)


def has_website(meta: Mapping[str, Any]) -> bool:
    url = meta.get("url")
    return url is not None and str(url).strip() != ""


def is_hotel_category(meta: Mapping[str, Any], category_class: str) -> bool:
    wanted = category_class.strip().casefold()
    if not wanted or wanted == "*":
        return True

    hotel_filter = wanted in HOTEL_CATEGORY_CLASSES
    raw_categories = meta.get("Categories")
    if not isinstance(raw_categories, list):
        return False

    for category in raw_categories:
        if not isinstance(category, Mapping):
            continue
        raw_class = category.get("class")
        if isinstance(raw_class, str) and raw_class.strip():
            class_name = raw_class.strip().casefold()
            if class_name == wanted:
                return True
            if hotel_filter and class_name in HOTEL_CATEGORY_CLASSES:
                return True
        if hotel_filter:
            # В реальных ответах API класс рубрики — "hotels", а название
            # может отличаться в зависимости от языка. Для отелей допускаем
            # распознавание и по названию рубрики.
            name = str(category.get("name") or "").strip().casefold()
            if name in HOTEL_CATEGORY_NAMES:
                return True
    return False


def _category_names(meta: Mapping[str, Any]) -> tuple[str, ...]:
    raw_categories = meta.get("Categories")
    names: list[str] = []
    if isinstance(raw_categories, list):
        for category in raw_categories:
            if not isinstance(category, Mapping):
                continue
            name = category.get("name")
            if isinstance(name, str) and name.strip():
                clean_name = name.strip()
                if clean_name not in names:
                    names.append(clean_name)
    return tuple(names)


def _address(meta: Mapping[str, Any], properties: Mapping[str, Any]) -> str:
    address = meta.get("address")
    if isinstance(address, str) and address.strip():
        return address.strip()

    address_object = meta.get("Address")
    if isinstance(address_object, Mapping):
        formatted = address_object.get("formatted")
        if isinstance(formatted, str) and formatted.strip():
            return formatted.strip()

    description = properties.get("description")
    if isinstance(description, str) and description.strip():
        return description.strip()
    return ""


def feature_to_hotel(
    feature: Any,
    *,
    center_lat: float,
    center_lon: float,
    radius_m: float,
    category_class: str = DEFAULT_CATEGORY_CLASS,
) -> Optional[Hotel]:
    """Проверяет одну организацию из ответа API и возвращает отель или None."""
    if not isinstance(feature, Mapping):
        return None

    properties = feature.get("properties")
    if not isinstance(properties, Mapping):
        return None
    meta = properties.get("CompanyMetaData")
    if not isinstance(meta, Mapping):
        return None

    if not is_hotel_category(meta, category_class):
        return None
    if has_website(meta):
        return None
    phones = extract_phone_numbers(meta.get("Phones"))
    if not phones:
        return None

    geometry = feature.get("geometry")
    if not isinstance(geometry, Mapping):
        return None
    coordinates = geometry.get("coordinates")
    if (
        not isinstance(coordinates, Sequence)
        or isinstance(coordinates, (str, bytes))
        or len(coordinates) < 2
    ):
        return None

    try:
        longitude = float(coordinates[0])
        latitude = float(coordinates[1])
    except (TypeError, ValueError):
        return None
    if not (math.isfinite(latitude) and math.isfinite(longitude)):
        return None

    distance = haversine_m(center_lat, center_lon, latitude, longitude)
    if distance > radius_m + 1e-6:
        return None

    raw_name = meta.get("name")
    if not isinstance(raw_name, str) or not raw_name.strip():
        raw_name = properties.get("name")
    name = str(raw_name).strip() if raw_name is not None else ""
    if not name:
        name = "Без названия"

    raw_id = meta.get("id")
    org_id = str(raw_id).strip() if raw_id is not None else ""
    raw_uri = properties.get("uri")
    uri = raw_uri.strip() if isinstance(raw_uri, str) else ""
    if not org_id:
        org_id = uri

    return Hotel(
        org_id=org_id,
        name=name,
        address=_address(meta, properties),
        phones=phones,
        categories=_category_names(meta),
        latitude=latitude,
        longitude=longitude,
        distance_m=distance,
        uri=uri,
    )


def _reported_found(response: Mapping[str, Any]) -> Optional[int]:
    properties = response.get("properties")
    if not isinstance(properties, Mapping):
        return None
    response_meta = properties.get("ResponseMetaData")
    if not isinstance(response_meta, Mapping):
        return None
    search_response = response_meta.get("SearchResponse")
    if not isinstance(search_response, Mapping):
        return None

    found = search_response.get("found")
    if found is None or isinstance(found, bool):
        return None
    try:
        value = int(found)
    except (TypeError, ValueError):
        return None
    return value if value >= 0 else None


def _hotel_key(hotel: Hotel) -> str:
    if hotel.org_id:
        return f"id:{hotel.org_id}"
    if hotel.uri:
        return f"uri:{hotel.uri}"
    return (
        f"name:{hotel.name.casefold()}|"
        f"{hotel.latitude:.6f}|{hotel.longitude:.6f}"
    )


def search_hotels(
    client: "YandexMapsClient",
    *,
    lat: float,
    lon: float,
    radius_m: float,
    query: str = DEFAULT_QUERY,
    lang: str = DEFAULT_LANG,
    category_class: str = DEFAULT_CATEGORY_CLASS,
) -> SearchOutcome:
    """Ищет отели в радиусе и возвращает подходящие под условия."""
    boxes = build_search_boxes(lat, lon, radius_m)

    hotels_by_key: dict[str, Hotel] = {}
    pages = 0
    fetched_features = 0
    found_sum = 0
    found_unknown = False
    truncated = False

    for box in boxes:
        skip = 0
        box_fetched = 0
        box_found: Optional[int] = None

        while True:
            params: dict[str, Any] = {
                "text": query,
                "type": "biz",
                "lang": lang,
                "bbox": box.to_bbox_param(),
                "rspn": 1,
                "results": PAGE_SIZE,
            }
            if skip:
                params["skip"] = skip

            response = client.search(params)
            pages += 1

            raw_features = response.get("features")
            if raw_features is None:
                features: list[Any] = []
            elif isinstance(raw_features, list):
                features = raw_features
            else:
                raise YandexMapsError(
                    "Поле features в ответе API имеет неожиданный формат."
                )

            page_found = _reported_found(response)
            if page_found is not None:
                box_found = page_found

            if not features:
                break

            fetched_features += len(features)
            box_fetched += len(features)

            for feature in features:
                hotel = feature_to_hotel(
                    feature,
                    center_lat=lat,
                    center_lon=lon,
                    radius_m=radius_m,
                    category_class=category_class,
                )
                if hotel is None:
                    continue
                key = _hotel_key(hotel)
                if key not in hotels_by_key:
                    hotels_by_key[key] = hotel

            if len(features) < PAGE_SIZE:
                break

            skip += PAGE_SIZE
            if skip > MAX_SKIP:
                # API не отдаёт skip больше 1000. Если найдено больше,
                # чем успели получить, предупреждаем о неполноте списка.
                if box_found is None or box_fetched < box_found:
                    truncated = True
                break
            if box_found is not None and skip >= box_found:
                break

        if box_found is None:
            found_unknown = True
        else:
            found_sum += box_found

    hotels = sorted(
        hotels_by_key.values(),
        key=lambda hotel: (
            hotel.distance_m,
            hotel.name.casefold(),
            hotel.org_id,
        ),
    )
    return SearchOutcome(
        hotels=hotels,
        pages=pages,
        fetched_features=fetched_features,
        found_reported=None if found_unknown else found_sum,
        truncated=truncated,
    )


class YandexMapsClient:
    """HTTP-клиент API Поиска по организациям с повторами временных ошибок."""

    def __init__(
        self,
        api_key: str,
        *,
        timeout: float = REQUEST_TIMEOUT,
        max_attempts: int = MAX_ATTEMPTS,
        base_delay: float = 1.0,
        referer: str = DEFAULT_REFERER,
        opener: Optional[Callable[..., Any]] = None,
        sleep: Callable[[float], None] = time.sleep,
    ) -> None:
        api_key = api_key.strip()
        if not api_key:
            raise ValueError("API-ключ не может быть пустым.")
        if not math.isfinite(timeout) or timeout <= 0.0:
            raise ValueError("timeout должен быть положительным числом.")
        if max_attempts < 1:
            raise ValueError("max_attempts должно быть не меньше 1.")

        self._api_key = api_key
        self._timeout = timeout
        self._max_attempts = max_attempts
        self._base_delay = max(0.0, base_delay)
        self._referer = referer.strip()
        self._opener = opener or urllib.request.urlopen
        self._sleep = sleep

    def search(self, params: Mapping[str, Any]) -> dict[str, Any]:
        query = dict(params)
        query["apikey"] = self._api_key
        url = f"{API_URL}?{urllib.parse.urlencode(query)}"
        headers = {"User-Agent": USER_AGENT, "Accept": "application/json"}
        if self._referer:
            # Некоторые ключи ограничены по домену: тогда API проверяет
            # заголовок Referer и без него отвечает 403 Invalid api key.
            headers["Referer"] = self._referer
        request = urllib.request.Request(
            url,
            headers=headers,
            method="GET",
        )

        for attempt in range(self._max_attempts):
            try:
                with self._opener(request, timeout=self._timeout) as response:
                    raw_body = response.read()
                    response_headers = getattr(response, "headers", None)
                    charset: Optional[str] = None
                    if response_headers is not None and hasattr(
                        response_headers, "get_content_charset"
                    ):
                        charset = response_headers.get_content_charset()
            except urllib.error.HTTPError as exc:
                status = exc.code
                reason = getattr(exc, "reason", "")
                error_headers = exc.headers
                try:
                    raw_error = exc.read()
                except Exception:
                    raw_error = b""
                finally:
                    try:
                        exc.close()
                    except Exception:
                        pass

                retryable = status == 429 or 500 <= status < 600
                if retryable and attempt + 1 < self._max_attempts:
                    self._sleep(self._retry_delay(error_headers, attempt))
                    continue

                message = self._format_http_error(status, raw_error, reason)
                raise YandexMapsError(message, status=status) from exc
            except (
                urllib.error.URLError,
                OSError,
                TimeoutError,
                http.client.HTTPException,
            ) as exc:
                if attempt + 1 < self._max_attempts:
                    delay = min(self._base_delay * (2**attempt), 30.0)
                    self._sleep(delay)
                    continue
                reason = getattr(exc, "reason", None) or exc
                raise YandexMapsError(
                    f"Не удалось выполнить запрос к API: {reason}"
                ) from exc

            try:
                text = raw_body.decode(charset or "utf-8")
            except (LookupError, UnicodeDecodeError):
                text = raw_body.decode("utf-8", errors="replace")
            text = text.lstrip("\ufeff")

            try:
                payload = json.loads(text)
            except json.JSONDecodeError as exc:
                raise YandexMapsError(
                    "API вернул ответ, который не является корректным JSON."
                ) from exc
            if not isinstance(payload, dict):
                raise YandexMapsError("API вернул JSON неожиданного формата.")
            return payload

        raise YandexMapsError("Не удалось выполнить запрос к API.")  # pragma: no cover

    def _retry_delay(self, headers: Any, attempt: int) -> float:
        if headers is not None:
            raw_retry_after = headers.get("Retry-After")
            if raw_retry_after:
                seconds: Optional[float] = None
                try:
                    seconds = float(raw_retry_after)
                except (TypeError, ValueError):
                    try:
                        moment = parsedate_to_datetime(str(raw_retry_after))
                        if moment.tzinfo is None:
                            moment = moment.replace(tzinfo=timezone.utc)
                        seconds = (
                            moment - datetime.now(timezone.utc)
                        ).total_seconds()
                    except (TypeError, ValueError, OverflowError):
                        seconds = None
                if seconds is not None:
                    return min(max(0.0, seconds), 60.0)
        return min(self._base_delay * (2**attempt), 30.0)

    @staticmethod
    def _format_http_error(status: int, raw_body: bytes, reason: Any) -> str:
        body = raw_body.decode("utf-8", errors="replace").strip()
        message = ""

        if body:
            try:
                payload = json.loads(body)
            except json.JSONDecodeError:
                payload = None
            if isinstance(payload, Mapping):
                for key in ("message", "error"):
                    value = payload.get(key)
                    if isinstance(value, str) and value.strip():
                        message = value.strip()
                        break
            if not message and body.startswith("<"):
                # Не все ошибки API приходят в JSON: например, ответ без
                # apikey возвращается в XML.
                try:
                    root = ET.fromstring(body)
                except ET.ParseError:
                    pass
                else:
                    xml_message = root.findtext("message")
                    if xml_message and xml_message.strip():
                        message = xml_message.strip()
            if not message:
                message = body[:300]

        if not message:
            message = str(reason) if reason else "ошибка HTTP"
        return f"HTTP {status}: {message}"


def detect_output_format(path: Path) -> str:
    suffix = path.suffix.casefold()
    if suffix == ".csv":
        return "csv"
    if suffix == ".json":
        return "json"
    raise ValueError(
        "Формат вывода определяется по расширению файла: используйте .csv или .json."
    )


def hotel_to_dict(hotel: Hotel) -> dict[str, Any]:
    return {
        "id": hotel.org_id,
        "name": hotel.name,
        "address": hotel.address,
        "phones": list(hotel.phones),
        "categories": list(hotel.categories),
        "latitude": round(hotel.latitude, 7),
        "longitude": round(hotel.longitude, 7),
        "distance_m": round(hotel.distance_m, 1),
        "uri": hotel.uri,
    }


def write_hotels(hotels: Sequence[Hotel], output: Path | str) -> Path:
    """Сохраняет список в CSV (UTF-8 с BOM) или JSON по расширению файла."""
    path = Path(output)
    output_format = detect_output_format(path)
    path.parent.mkdir(parents=True, exist_ok=True)

    if output_format == "json":
        payload = [hotel_to_dict(hotel) for hotel in hotels]
        path.write_text(
            json.dumps(payload, ensure_ascii=False, indent=2) + "\n",
            encoding="utf-8",
        )
    else:
        with path.open("w", encoding="utf-8-sig", newline="") as file:
            writer = csv.writer(file)
            writer.writerow(CSV_COLUMNS)
            for hotel in hotels:
                record = hotel_to_dict(hotel)
                row: list[Any] = []
                for column in CSV_COLUMNS:
                    value = record[column]
                    if isinstance(value, (list, tuple)):
                        value = "; ".join(str(item) for item in value)
                    row.append(value)
                writer.writerow(row)

    return path.resolve()


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="yandex_hotels.py",
        description=(
            "Ищет отели в радиусе заданной точки через API Поиска по организациям "
            "Яндекс Карт и сохраняет отели, у которых есть телефон, но нет сайта."
        ),
        epilog=(
            "Примеры:\n"
            "  python yandex_hotels.py --lat 55.7558 --lon 37.6173 --radius 1500\n"
            "  python yandex_hotels.py --lat 55.7558 --lon 37.6173 --radius 1500 "
            "--output hotels.json\n"
        ),
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    parser.add_argument(
        "--lat",
        type=float,
        required=True,
        help="Широта центра зоны поиска в градусах.",
    )
    parser.add_argument(
        "--lon",
        type=float,
        required=True,
        help="Долгота центра зоны поиска в градусах.",
    )
    parser.add_argument(
        "--radius",
        type=float,
        required=True,
        help="Радиус зоны поиска в метрах.",
    )
    parser.add_argument(
        "--output",
        default=DEFAULT_OUTPUT,
        help="Путь к файлу .csv или .json. По умолчанию: hotels.csv.",
    )
    parser.add_argument(
        "--query",
        default=DEFAULT_QUERY,
        help="Текст поискового запроса API (параметр text). По умолчанию: отели.",
    )
    parser.add_argument(
        "--lang",
        default=DEFAULT_LANG,
        help="Язык ответа API (например, ru_RU или en_US). По умолчанию: ru_RU.",
    )
    parser.add_argument(
        "--category-class",
        default=DEFAULT_CATEGORY_CLASS,
        help=(
            "Класс рубрики организации в ответе API. Значение * отключает "
            "фильтр по рубрике. По умолчанию: hotels."
        ),
    )
    parser.add_argument(
        "--api-key",
        default=None,
        help=(
            "Ключ API. Если не указан, берётся из переменной окружения "
            "YANDEX_API_KEY."
        ),
    )
    parser.add_argument(
        "--referer",
        default=DEFAULT_REFERER,
        help=(
            "Заголовок Referer для ключей с ограничением по домену. "
            "Пустая строка отключает заголовок. По умолчанию: https://yandex.ru/."
        ),
    )
    parser.add_argument(
        "--timeout",
        type=float,
        default=REQUEST_TIMEOUT,
        help="Таймаут одного HTTP-запроса в секундах. По умолчанию: 20.",
    )
    return parser


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)

    try:
        validate_point_and_radius(args.lat, args.lon, args.radius)
    except ValueError as exc:
        parser.error(str(exc))

    query = args.query.strip()
    if not query:
        parser.error("--query не может быть пустым.")
    lang = args.lang.strip()
    if not lang:
        parser.error("--lang не может быть пустым.")
    category_class = args.category_class.strip()

    if not math.isfinite(args.timeout) or args.timeout <= 0.0:
        parser.error("--timeout должен быть положительным числом.")

    output_path = Path(args.output)
    try:
        detect_output_format(output_path)
    except ValueError as exc:
        parser.error(str(exc))

    api_key = (args.api_key or os.environ.get("YANDEX_API_KEY") or "").strip()
    if not api_key:
        parser.error(
            "не задан API-ключ. Укажите --api-key или установите переменную "
            "окружения YANDEX_API_KEY."
        )

    referer = args.referer.strip()
    client = YandexMapsClient(api_key, timeout=args.timeout, referer=referer)
    try:
        outcome = search_hotels(
            client,
            lat=args.lat,
            lon=args.lon,
            radius_m=args.radius,
            query=query,
            lang=lang,
            category_class=category_class,
        )
    except YandexMapsError as exc:
        print(f"Ошибка обращения к API: {exc}", file=sys.stderr)
        if exc.status == 403:
            print(
                "Проверьте API-ключ, ограничения ключа (домен/Referer, IP) и то, "
                "что в кабинете разработчика подключён «API Поиска по организациям». "
                "Для ключа с ограничением по домену задайте его через --referer.",
                file=sys.stderr,
            )
        elif exc.status == 429:
            print("Слишком много запросов. Повторите попытку позже.", file=sys.stderr)
        elif exc.status == 400:
            print(
                "Проверьте координаты, радиус и поисковый запрос.",
                file=sys.stderr,
            )
        return 1

    try:
        saved_path = write_hotels(outcome.hotels, output_path)
    except OSError as exc:
        print(
            f"Не удалось сохранить файл «{output_path}»: {exc}",
            file=sys.stderr,
        )
        return 1

    print(
        f"Запросов к API: {outcome.pages}, получено организаций: "
        f"{outcome.fetched_features}."
    )
    print(f"Подходящих отелей: {len(outcome.hotels)}.")
    print(f"Файл сохранён: {saved_path}")
    if not outcome.hotels:
        print("Подходящие отели не найдены; файл сохранён с пустым списком.")

    if outcome.truncated:
        limit = MAX_SKIP + PAGE_SIZE
        if outcome.found_reported is not None:
            details = (
                f"API сообщил о {outcome.found_reported} результатах, но за один "
                f"прямоугольник можно получить не более {limit}."
            )
        else:
            details = f"За один прямоугольник можно получить не более {limit} результатов."
        print(
            f"Внимание: список может быть неполным — {details} "
            "Уменьшите радиус или разбейте зону на несколько частей.",
            file=sys.stderr,
        )

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
