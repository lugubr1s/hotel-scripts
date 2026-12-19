#!/usr/bin/env python3
"""Генератор локальной HTML-страницы для ручной отправки сообщений в WhatsApp."""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import re
import sys
import tomllib
import urllib.parse
import webbrowser
from collections.abc import Mapping, Sequence
from dataclasses import dataclass, replace
from datetime import datetime
from pathlib import Path
from typing import Any, Optional

DEFAULT_INPUT = "hotels.json"
DEFAULT_MESSAGES = "messages.toml"
DEFAULT_OUTPUT = "whatsapp_leads.html"
DEFAULT_COUNTRY_CODE = "7"
DEFAULT_TEMPLATE = Path(__file__).with_name("whatsapp_leads_template.html")
FALLBACK_RULE_LABEL = "Запасной текст"
DEFAULT_DUPLICATE_NAME = "Общий номер у нескольких объектов"
PLACEHOLDER_MARKER = "__LEADS_JSON__"
MAX_PREFILL_URL_LENGTH = 1900
LINK_MODES = ("web", "wa.me")
ALLOWED_PLACEHOLDERS = ("name", "address", "category", "categories")
DUPLICATE_ALLOWED_PLACEHOLDERS = (*ALLOWED_PLACEHOLDERS, "names", "count", "addresses")
PLACEHOLDER_RE = re.compile(r"\{([a-zA-Z_][a-zA-Z0-9_]*)\}")
STORAGE_KEY = "whatsapp_assistant_sent_v1"


class AssistantError(RuntimeError):
    """Ошибка входных данных или конфигурации WhatsApp-помощника."""


@dataclass(frozen=True)
class MessageRule:
    name: str
    categories: tuple[str, ...]
    text: str


@dataclass(frozen=True)
class MessagesConfig:
    country_code: str
    rules: tuple[MessageRule, ...]
    fallback_text: str
    duplicate_text: Optional[str] = None
    duplicate_name: str = DEFAULT_DUPLICATE_NAME


@dataclass
class _ParsedHotel:
    key: str
    name: str
    address: str
    categories: tuple[str, ...]
    distance_m: Optional[float]
    phones: tuple[tuple[str, str], ...]
    invalid_phones: tuple[dict[str, str], ...]
    maps_url: Optional[str] = None


class _DisjointSet:
    def __init__(self, size: int) -> None:
        self.parent = list(range(size))
        self.rank = [0] * size

    def find(self, item: int) -> int:
        while self.parent[item] != item:
            self.parent[item] = self.parent[self.parent[item]]
            item = self.parent[item]
        return item

    def union(self, left: int, right: int) -> None:
        left_root = self.find(left)
        right_root = self.find(right)
        if left_root == right_root:
            return
        if self.rank[left_root] < self.rank[right_root]:
            left_root, right_root = right_root, left_root
        self.parent[right_root] = left_root
        if self.rank[left_root] == self.rank[right_root]:
            self.rank[left_root] += 1


def normalize_country_code(value: Any) -> str:
    code = str(value).strip().lstrip("+")
    if not re.fullmatch(r"[1-9][0-9]{0,2}", code):
        raise AssistantError(
            "Код страны должен состоять из 1–3 цифр и не начинаться с нуля "
            "(например, 7 для России)."
        )
    return code


def _validate_text(
    value: Any,
    where: str,
    allowed: Sequence[str] = ALLOWED_PLACEHOLDERS,
) -> str:
    if not isinstance(value, str) or not value.strip():
        raise AssistantError(f"{where}: поле text должно быть непустой строкой.")

    text = value.strip()
    unknown = sorted(
        {
            match.group(1)
            for match in PLACEHOLDER_RE.finditer(text)
            if match.group(1) not in allowed
        }
    )
    if unknown:
        allowed_text = ", ".join(f"{{{name}}}" for name in allowed)
        found = ", ".join(f"{{{name}}}" for name in unknown)
        raise AssistantError(
            f"{where}: неизвестные плейсхолдеры {found}. Допустимые: {allowed_text}."
        )
    return text


def load_messages(path: Path) -> MessagesConfig:
    try:
        raw_text = path.read_text(encoding="utf-8")
    except OSError as exc:
        raise AssistantError(
            f"Не удалось прочитать файл сообщений «{path}»: {exc}. "
            "Проверьте путь в --messages."
        ) from exc

    try:
        data = tomllib.loads(raw_text)
    except tomllib.TOMLDecodeError as exc:
        raise AssistantError(f"Не удалось разобрать TOML-файл «{path}»: {exc}") from exc

    settings = data.get("settings", {})
    if not isinstance(settings, Mapping):
        raise AssistantError("В messages.toml раздел [settings] должен быть таблицей.")
    country_code = normalize_country_code(
        settings.get("country_code", DEFAULT_COUNTRY_CODE)
    )

    raw_rules = data.get("rules", [])
    if not isinstance(raw_rules, list):
        raise AssistantError(
            "В messages.toml правила должны быть заданы массивом таблиц [[rules]]."
        )

    rules: list[MessageRule] = []
    for index, raw_rule in enumerate(raw_rules, start=1):
        if not isinstance(raw_rule, Mapping):
            raise AssistantError(f"Правило №{index} в messages.toml должно быть таблицей.")

        raw_name = raw_rule.get("name")
        name = str(raw_name).strip() if raw_name is not None else ""
        if not name:
            name = f"Правило {index}"

        raw_categories = raw_rule.get("categories")
        if not isinstance(raw_categories, list) or not raw_categories:
            raise AssistantError(
                f"Правило «{name}»: укажите непустой список categories = [...]."
            )

        categories: list[str] = []
        for raw_category in raw_categories:
            if not isinstance(raw_category, str) or not raw_category.strip():
                raise AssistantError(
                    f"Правило «{name}»: все категории должны быть непустыми строками."
                )
            category = raw_category.strip()
            if category not in categories:
                categories.append(category)

        text = _validate_text(raw_rule.get("text"), f"Правило «{name}»")
        rules.append(MessageRule(name=name, categories=tuple(categories), text=text))

    raw_fallback = data.get("fallback")
    if not isinstance(raw_fallback, Mapping):
        raise AssistantError(
            "В messages.toml нет раздела [fallback] с запасным текстом."
        )
    fallback_text = _validate_text(raw_fallback.get("text"), "Запасной текст [fallback]")

    raw_duplicate = data.get("duplicate")
    duplicate_name = DEFAULT_DUPLICATE_NAME
    duplicate_text: Optional[str] = None
    if raw_duplicate is not None:
        if not isinstance(raw_duplicate, Mapping):
            raise AssistantError("В messages.toml раздел [duplicate] должен быть таблицей.")
        raw_duplicate_name = raw_duplicate.get("name")
        if raw_duplicate_name is not None and str(raw_duplicate_name).strip():
            duplicate_name = str(raw_duplicate_name).strip()
        duplicate_text = _validate_text(
            raw_duplicate.get("text"),
            "Шаблон для дублей [duplicate]",
            DUPLICATE_ALLOWED_PLACEHOLDERS,
        )

    return MessagesConfig(
        country_code=country_code,
        rules=tuple(rules),
        fallback_text=fallback_text,
        duplicate_text=duplicate_text,
        duplicate_name=duplicate_name,
    )


def _substitute_placeholders(
    template: str,
    values: Mapping[str, str],
    allowed: Sequence[str],
) -> str:
    def replace_placeholder(match: re.Match[str]) -> str:
        key = match.group(1)
        if key not in values:
            allowed_text = ", ".join(f"{{{name}}}" for name in allowed)
            raise AssistantError(
                f"Неизвестный плейсхолдер {{{key}}}. Допустимые: {allowed_text}."
            )
        return values[key]

    return PLACEHOLDER_RE.sub(replace_placeholder, template).strip()


def render_message(
    template: str,
    *,
    name: str,
    address: str,
    categories: Sequence[str],
    category: str,
) -> str:
    values = {
        "name": name,
        "address": address,
        "category": category,
        "categories": ", ".join(categories),
    }
    return _substitute_placeholders(template, values, ALLOWED_PLACEHOLDERS)


def render_duplicate_message(
    template: str,
    objects: Sequence[Mapping[str, Any]],
) -> str:
    """Текст для карточки, объединяющей несколько объектов с общим номером."""
    names: list[str] = []
    addresses: list[str] = []
    categories: list[str] = []
    seen_categories: set[str] = set()

    for obj in objects:
        name = str(obj.get("name") or "").strip()
        if name:
            names.append(name)
        address = str(obj.get("address") or "").strip()
        if address:
            addresses.append(address)
        for raw_category in obj.get("categories") or []:
            if not isinstance(raw_category, str) or not raw_category.strip():
                continue
            category = raw_category.strip()
            key = category.casefold()
            if key not in seen_categories:
                seen_categories.add(key)
                categories.append(category)

    values = {
        "name": names[0] if names else "",
        "names": ", ".join(names),
        "count": str(len(objects)),
        "address": addresses[0] if addresses else "",
        "addresses": "; ".join(addresses),
        "category": categories[0] if categories else "",
        "categories": ", ".join(categories),
    }
    return _substitute_placeholders(template, values, DUPLICATE_ALLOWED_PLACEHOLDERS)


def select_message(
    *,
    name: str,
    address: str,
    categories: Sequence[str],
    config: MessagesConfig,
) -> tuple[str, str, str]:
    """Возвращает (текст, название правила, совпавшая категория)."""
    clean_categories = [
        category.strip()
        for category in categories
        if isinstance(category, str) and category.strip()
    ]

    # Сначала смотрим на первую категорию объекта, затем на следующую.
    # Если для категории подходит несколько правил, побеждает верхнее.
    for category in clean_categories:
        wanted = category.casefold()
        for rule in config.rules:
            if wanted in {item.casefold() for item in rule.categories}:
                message = render_message(
                    rule.text,
                    name=name,
                    address=address,
                    categories=clean_categories,
                    category=category,
                )
                return message, rule.name, category

    fallback_category = clean_categories[0] if clean_categories else ""
    message = render_message(
        config.fallback_text,
        name=name,
        address=address,
        categories=clean_categories,
        category=fallback_category,
    )
    return message, FALLBACK_RULE_LABEL, fallback_category


def normalize_phone(raw: Any, country_code: str) -> tuple[Optional[str], Optional[str]]:
    """Приводит номер к цифровому формату WhatsApp и возвращает (номер, ошибку)."""
    if not isinstance(raw, str):
        return None, "номер не является строкой"

    text = raw.strip()
    if not text:
        return None, "пустой номер"

    digits = re.sub(r"\D", "", text)
    if not digits:
        return None, "нет цифр"

    if text.startswith("+"):
        number = digits
    elif digits.startswith("00"):
        number = digits[2:]
    elif len(digits) == 10:
        number = country_code + digits
    elif country_code == "7" and len(digits) == 11 and digits.startswith("8"):
        number = "7" + digits[1:]
    else:
        number = digits

    if not 7 <= len(number) <= 15:
        return None, f"получилось {len(number)} цифр вместо 7–15"
    return number, None


def build_chat_url(
    number: str,
    message: Optional[str] = None,
    *,
    link_mode: str = "web",
) -> str:
    """Строит ссылку на чат WhatsApp в режиме web (WhatsApp Web) или wa.me."""
    if link_mode == "web":
        url = (
            "https://web.whatsapp.com/send?phone="
            + urllib.parse.quote(number, safe="")
        )
        if message:
            url += "&text=" + urllib.parse.quote(message, safe="")
        return url
    if link_mode == "wa.me":
        url = "https://wa.me/" + urllib.parse.quote(number, safe="")
        if message:
            url += "?text=" + urllib.parse.quote(message, safe="")
        return url
    raise AssistantError(
        f"Неизвестный режим ссылок «{link_mode}». Допустимые: {', '.join(LINK_MODES)}."
    )


def _clean_text(value: Any) -> str:
    return value.strip() if isinstance(value, str) else ""


def _clean_categories(value: Any) -> list[str]:
    if isinstance(value, str):
        raw_categories: list[Any] = [value]
    elif isinstance(value, list):
        raw_categories = value
    else:
        return []

    categories: list[str] = []
    seen: set[str] = set()
    for raw_category in raw_categories:
        if not isinstance(raw_category, str) or not raw_category.strip():
            continue
        category = raw_category.strip()
        key = category.casefold()
        if key not in seen:
            seen.add(key)
            categories.append(category)
    return categories


def _clean_phones(value: Any) -> list[str]:
    if isinstance(value, str):
        raw_phones: list[Any] = [value]
    elif isinstance(value, list):
        raw_phones = value
    else:
        return []
    return [
        phone.strip()
        for phone in raw_phones
        if isinstance(phone, str) and phone.strip()
    ]


def _clean_distance(value: Any) -> Optional[float]:
    if isinstance(value, bool) or not isinstance(value, (int, float)):
        return None
    distance = float(value)
    return distance if math.isfinite(distance) else None


def _make_key(
    hotel: Mapping[str, Any],
    name: str,
    address: str,
    phones: Sequence[str],
) -> str:
    raw_id = hotel.get("id")
    if raw_id is not None and str(raw_id).strip():
        return f"id:{str(raw_id).strip()}"

    raw_uri = hotel.get("uri")
    if isinstance(raw_uri, str) and raw_uri.strip():
        return f"uri:{raw_uri.strip()}"

    payload = "\x1f".join([name, address, *phones])
    digest = hashlib.sha1(payload.encode("utf-8")).hexdigest()[:16]
    return f"hash:{digest}"


def build_yandex_maps_url(org_id: Any, uri: Any) -> Optional[str]:
    """Ссылка на карточку организации в Яндекс Картах."""
    org_id_text = str(org_id).strip() if org_id is not None else ""
    if org_id_text:
        return (
            "https://yandex.ru/maps/org/"
            + urllib.parse.quote(org_id_text, safe="")
            + "/"
        )
    uri_text = uri.strip() if isinstance(uri, str) else ""
    if uri_text:
        return "https://yandex.ru/maps/?uri=" + urllib.parse.quote(uri_text, safe="")
    return None


def load_hotels(path: Path) -> list[Any]:
    try:
        raw_text = path.read_text(encoding="utf-8")
    except OSError as exc:
        raise AssistantError(
            f"Не удалось прочитать JSON «{path}»: {exc}. "
            "Сохраните результат первого скрипта в JSON и укажите путь в --input."
        ) from exc

    try:
        data = json.loads(raw_text)
    except json.JSONDecodeError as exc:
        raise AssistantError(
            f"Не удалось разобрать JSON «{path}»: {exc.msg} "
            f"(строка {exc.lineno}, столбец {exc.colno})."
        ) from exc

    if not isinstance(data, list):
        raise AssistantError(
            "Ожидался JSON-массив отелей, как его сохраняет yandex_hotels.py "
            "при выводе в .json."
        )
    return data


def _object_sort_key(obj: _ParsedHotel) -> tuple[bool, float, str, str]:
    return (
        obj.distance_m is None,
        float(obj.distance_m) if obj.distance_m is not None else float("inf"),
        obj.name.casefold(),
        obj.key,
    )


def _lead_sort_key(item: dict[str, Any]) -> tuple[bool, float, str, str]:
    distance = item.get("distance_m")
    return (
        distance is None,
        float(distance) if distance is not None else float("inf"),
        item["name"].casefold(),
        item["key"],
    )


def _min_distance(objects: Sequence[_ParsedHotel]) -> Optional[float]:
    distances = [
        obj.distance_m for obj in objects if obj.distance_m is not None
    ]
    return min(distances) if distances else None


def build_leads(
    hotels: Sequence[Any],
    config: MessagesConfig,
    *,
    link_mode: str = "web",
) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    if link_mode not in LINK_MODES:
        raise AssistantError(
            f"Неизвестный режим ссылок «{link_mode}». Допустимые: {', '.join(LINK_MODES)}."
        )

    parsed_hotels: list[_ParsedHotel] = []
    skipped: list[dict[str, Any]] = []
    used_keys: set[str] = set()

    for index, hotel in enumerate(hotels, start=1):
        if not isinstance(hotel, Mapping):
            raise AssistantError(f"Элемент №{index} в JSON не является объектом отеля.")

        name = _clean_text(hotel.get("name")) or "Без названия"
        address = _clean_text(hotel.get("address"))
        categories = _clean_categories(hotel.get("categories"))
        phones = _clean_phones(hotel.get("phones"))
        distance = _clean_distance(hotel.get("distance_m"))

        base_key = _make_key(hotel, name, address, phones)
        key = base_key
        suffix = 1
        while key in used_keys:
            suffix += 1
            key = f"{base_key}#{suffix}"
        used_keys.add(key)

        valid_phones: list[tuple[str, str]] = []
        invalid_phones: list[dict[str, str]] = []
        maps_url = build_yandex_maps_url(hotel.get("id"), hotel.get("uri"))
        seen_numbers: set[str] = set()
        for original in phones:
            digits, error = normalize_phone(original, config.country_code)
            if digits is None:
                invalid_phones.append(
                    {"original": original, "error": error or "не удалось распознать номер"}
                )
            elif digits not in seen_numbers:
                seen_numbers.add(digits)
                valid_phones.append((original, digits))

        parsed_hotels.append(
            _ParsedHotel(
                key=key,
                name=name,
                address=address,
                categories=tuple(categories),
                distance_m=distance,
                phones=tuple(valid_phones),
                invalid_phones=tuple(invalid_phones),
                maps_url=maps_url,
            )
        )

    # Объединяем объекты, у которых совпал хотя бы один нормализованный номер.
    # Для цепочек (A—B по одному номеру, B—C по другому) используется
    # система непересекающихся множеств.
    dsu = _DisjointSet(len(parsed_hotels))
    phone_owner: dict[str, int] = {}
    for index, hotel in enumerate(parsed_hotels):
        for _, digits in hotel.phones:
            if digits in phone_owner:
                dsu.union(index, phone_owner[digits])
            else:
                phone_owner[digits] = index

    grouped_indexes: dict[int, list[int]] = {}
    for index in range(len(parsed_hotels)):
        grouped_indexes.setdefault(dsu.find(index), []).append(index)

    leads: list[dict[str, Any]] = []
    for indexes in grouped_indexes.values():
        group = [parsed_hotels[index] for index in indexes]
        with_phones = [hotel for hotel in group if hotel.phones]
        without_phones = [hotel for hotel in group if not hotel.phones]

        for hotel in without_phones:
            reason = (
                "Не удалось распознать телефон."
                if hotel.invalid_phones
                else "В карточке нет телефонов."
            )
            skipped.append(
                {
                    "key": hotel.key,
                    "name": hotel.name,
                    "address": hotel.address,
                    "categories": list(hotel.categories),
                    "reason": reason,
                    "phones": list(hotel.invalid_phones),
                }
            )
        if not with_phones:
            continue

        objects = sorted(with_phones, key=_object_sort_key)
        is_duplicate = len(objects) > 1
        object_payloads = [
            {
                "name": obj.name,
                "address": obj.address,
                "categories": list(obj.categories),
                "distance_m": obj.distance_m,
                "maps_url": obj.maps_url,
            }
            for obj in objects
        ]

        if is_duplicate:
            if config.duplicate_text is None:
                names_preview = ", ".join(obj.name for obj in objects)
                raise AssistantError(
                    "Найдены объекты с общим номером "
                    f"({names_preview}), но в messages.toml нет раздела [duplicate] "
                    "с отдельным текстом. Добавьте его."
                )
            message = render_duplicate_message(config.duplicate_text, object_payloads)
            rule_label = config.duplicate_name
            matched_category = ""
            group_key = "dup:" + hashlib.sha1(
                "|".join(sorted(obj.key for obj in objects)).encode("utf-8")
            ).hexdigest()[:16]
        else:
            single = objects[0]
            message, rule_label, matched_category = select_message(
                name=single.name,
                address=single.address,
                categories=single.categories,
                config=config,
            )
            group_key = single.key

        category_union: list[str] = []
        seen_categories: set[str] = set()
        for obj in objects:
            for category in obj.categories:
                key = category.casefold()
                if key not in seen_categories:
                    seen_categories.add(key)
                    category_union.append(category)

        phone_records: dict[str, dict[str, Any]] = {}
        phone_order: list[str] = []
        for obj in objects:
            for original, digits in obj.phones:
                record = phone_records.get(digits)
                if record is None:
                    record = {
                        "original": original,
                        "digits": digits,
                        "shared_by": 0,
                        "first_seen": len(phone_order),
                    }
                    phone_records[digits] = record
                    phone_order.append(digits)
                record["shared_by"] += 1

        if is_duplicate:
            ordered_numbers = sorted(
                phone_order,
                key=lambda digits: (
                    -phone_records[digits]["shared_by"],
                    phone_records[digits]["first_seen"],
                ),
            )
        else:
            ordered_numbers = phone_order

        text_urls = {
            digits: build_chat_url(digits, message, link_mode=link_mode)
            for digits in ordered_numbers
        }
        use_prefill = all(
            len(url) <= MAX_PREFILL_URL_LENGTH for url in text_urls.values()
        )
        phone_payload = [
            {
                "original": phone_records[digits]["original"],
                "digits": digits,
                "shared_by": phone_records[digits]["shared_by"],
                "wa_url": (
                    text_urls[digits]
                    if use_prefill
                    else build_chat_url(digits, link_mode=link_mode)
                ),
            }
            for digits in ordered_numbers
        ]

        invalid_phones: list[dict[str, str]] = []
        seen_invalid: set[tuple[str, str]] = set()
        for obj in objects:
            for item in obj.invalid_phones:
                invalid_key = (item["original"], item["error"])
                if invalid_key not in seen_invalid:
                    seen_invalid.add(invalid_key)
                    invalid_phones.append(item)

        first_object = objects[0]
        leads.append(
            {
                "key": group_key,
                "name": first_object.name,
                "address": first_object.address,
                "categories": category_union,
                "distance_m": _min_distance(objects),
                "rule": rule_label,
                "matched_category": matched_category,
                "message": message,
                "prefill": use_prefill,
                "phones": phone_payload,
                "invalid_phones": invalid_phones,
                "duplicate": is_duplicate,
                "objects": object_payloads,
            }
        )

    leads.sort(key=_lead_sort_key)
    skipped.sort(key=lambda item: (item["name"].casefold(), item["key"]))
    return leads, skipped


def render_html(
    leads: Sequence[Mapping[str, Any]],
    skipped: Sequence[Mapping[str, Any]],
    *,
    source_name: str,
    generated_at: str,
    template_path: Path = DEFAULT_TEMPLATE,
) -> str:
    try:
        template = template_path.read_text(encoding="utf-8")
    except OSError as exc:
        raise AssistantError(
            f"Не удалось прочитать HTML-шаблон «{template_path}»: {exc}."
        ) from exc

    if template.count(PLACEHOLDER_MARKER) != 1:
        raise AssistantError(
            f"HTML-шаблон «{template_path}» должен содержать ровно один маркер "
            f"{PLACEHOLDER_MARKER}."
        )

    total_objects = sum(len(lead.get("objects", [])) for lead in leads) + len(skipped)
    duplicate_cards = sum(1 for lead in leads if lead.get("duplicate"))
    payload = {
        "meta": {
            "source": source_name,
            "generated_at": generated_at,
            "total_hotels": total_objects,
            "cards": len(leads),
            "duplicate_cards": duplicate_cards,
            "leads": len(leads),
            "skipped": len(skipped),
        },
        "leads": list(leads),
        "skipped": list(skipped),
    }
    data_json = json.dumps(payload, ensure_ascii=False, separators=(",", ":"))
    data_json = (
        data_json.replace("&", "\\u0026")
        .replace("<", "\\u003c")
        .replace(">", "\\u003e")
        .replace("\u2028", "\\u2028")
        .replace("\u2029", "\\u2029")
    )
    return template.replace(PLACEHOLDER_MARKER, data_json)


def write_html(path: Path, html_text: str) -> Path:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(html_text, encoding="utf-8")
    return path.resolve()


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="whatsapp_assistant.py",
        description=(
            "Готовит локальную HTML-страницу с сообщениями и ссылками на чат "
            "WhatsApp для ручной отправки. Страница ничего не отправляет сама."
        ),
        epilog=(
            "Примеры:\n"
            "  python whatsapp_assistant.py\n"
            "  python whatsapp_assistant.py --input hotels.json --open\n"
            "  python whatsapp_assistant.py --messages messages.toml --output leads.html\n"
        ),
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    parser.add_argument(
        "--input",
        default=DEFAULT_INPUT,
        help="JSON-файл с отелями от yandex_hotels.py. По умолчанию: hotels.json.",
    )
    parser.add_argument(
        "--messages",
        default=DEFAULT_MESSAGES,
        help="TOML-файл с текстами сообщений. По умолчанию: messages.toml.",
    )
    parser.add_argument(
        "--output",
        default=DEFAULT_OUTPUT,
        help="Куда сохранить HTML-страницу. По умолчанию: whatsapp_leads.html.",
    )
    parser.add_argument(
        "--country-code",
        default=None,
        help=(
            "Код страны для номеров без «+» — переопределяет country_code из "
            "messages.toml."
        ),
    )
    parser.add_argument(
        "--link-mode",
        choices=LINK_MODES,
        default="web",
        help=(
            "web — прямые ссылки WhatsApp Web без промежуточной страницы; "
            "wa.me — универсальные ссылки wa.me. По умолчанию: web."
        ),
    )
    parser.add_argument(
        "--open",
        action="store_true",
        help="Открыть готовую страницу в браузере по умолчанию.",
    )
    return parser


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)

    try:
        config = load_messages(Path(args.messages))
        if args.country_code is not None:
            config = replace(
                config, country_code=normalize_country_code(args.country_code)
            )
        hotels = load_hotels(Path(args.input))
        leads, skipped = build_leads(hotels, config, link_mode=args.link_mode)
        generated_at = datetime.now().astimezone().strftime("%d.%m.%Y %H:%M")
        html_text = render_html(
            leads,
            skipped,
            source_name=Path(args.input).name,
            generated_at=generated_at,
        )
        saved_path = write_html(Path(args.output), html_text)
    except AssistantError as exc:
        print(f"Ошибка: {exc}", file=sys.stderr)
        return 1
    except OSError as exc:
        print(f"Ошибка файловой системы: {exc}", file=sys.stderr)
        return 1

    duplicate_cards = [lead for lead in leads if lead.get("duplicate")]
    print(f"Отелей в исходном файле: {len(hotels)}.")
    if duplicate_cards:
        grouped_objects = sum(len(lead.get("objects", [])) for lead in duplicate_cards)
        print(
            f"Карточек с общим номером: {len(duplicate_cards)} "
            f"(объектов: {grouped_objects})."
        )
    print(f"Готово к ручной отправке: {len(leads)}.")
    if skipped:
        print(f"Пропущено без корректного телефона: {len(skipped)}.")
    long_message_count = sum(1 for lead in leads if not lead.get("prefill", True))
    if long_message_count:
        print(
            f"Длинный текст в {long_message_count} карточках: чат откроется без "
            "предзаполнения, текст нужно скопировать кнопкой на странице."
        )
    print(f"Страница: {saved_path}")
    print("Открытие WhatsApp и отправка выполняются вручную; страница ничего не отправляет.")

    if args.open:
        try:
            opened = webbrowser.open(saved_path.as_uri())
        except Exception:
            opened = False
        if not opened:
            print("Не удалось открыть браузер автоматически — откройте файл вручную.")

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
