"""Pathfinder Tactical — тактическая навигация СК-42, многорежимная маршрутизация и GPX для AlpineQuest.

Python 3.11+, Streamlit >= 1.49.0.
Запуск: streamlit run app.py
"""
from __future__ import annotations

import base64
import bisect
import concurrent.futures
import io
import math
import re
import threading
from datetime import datetime, time, timedelta
from typing import Any

import altair as alt
from PIL import Image
import gpxpy
import gpxpy.gpx
import numpy as np
import pandas as pd
import pydeck as pdk
from pydeck.types import String as PdkString
import requests
import streamlit as st
from pyproj import CRS, Geod, Transformer
from pyproj.enums import TransformDirection
from shapely import make_valid, wkt as shapely_wkt
from shapely.geometry import LineString, MultiLineString, Point, Polygon
from shapely.ops import nearest_points, polygonize, unary_union

try:
    from streamlit.runtime.scriptrunner import add_script_run_ctx, get_script_run_ctx
except Exception:
    add_script_run_ctx = None
    get_script_run_ctx = None


# =============================================================================
# БАЗОВЫЕ КОНСТАНТЫ И КОНФИГУРАЦИЯ
# =============================================================================

APP_TITLE = "Pathfinder Tactical · СК-42"
GEOD = Geod(ellps="WGS84")
HTTP_HEADERS = {"User-Agent": "PathfinderTactical/5.1 (field-navigation-planner)"}

BROUTER_BASE_URL = "https://brouter.de/brouter"
OVERPASS_ENDPOINTS = (
    "https://overpass-api.de/api/interpreter",
    "https://lz4.overpass-api.de/api/interpreter",
    "https://overpass.private.coffee/api/interpreter",
)
OPEN_METEO_ELEV_URL = "https://api.open-meteo.com/v1/elevation"

MODE_HYBRID = "Тактический гибрид (тропы + полигоны + срез по лесу)"
MODE_POLYGON = "Проход сквозь полигоны (снятие запретов access=military/private)"
MODE_OFFROAD = "Внедорожный по земле / лесу (азимут с сухим обходом воды)"
MODE_BEELINE = "Чистый азимут («по птичке»)"
ROUTING_MODES = [MODE_HYBRID, MODE_POLYGON, MODE_OFFROAD, MODE_BEELINE]

SEG_OVERRIDE_AUTO = "Авто"
SEG_OVERRIDE_TRAIL = "Только тропа"
SEG_OVERRIDE_FOREST = "Напрямую по лесу"
SEG_OVERRIDES = [SEG_OVERRIDE_AUTO, SEG_OVERRIDE_TRAIL, SEG_OVERRIDE_FOREST]

MAP_LAYERS = {
    "OSM Standard (топо/дороги)": {
        "tiles": ["https://tile.openstreetmap.org/{z}/{x}/{y}.png"],
        "maxzoom": 19,
        "attribution": "© OpenStreetMap contributors",
    },
    "Esri Спутник (World Imagery)": {
        "tiles": [
            "https://server.arcgisonline.com/ArcGIS/rest/services/World_Imagery/MapServer/tile/{z}/{y}/{x}"
        ],
        "maxzoom": 18,
        "attribution": "Esri, Maxar, Earthstar Geographics",
    },
    "Carto Вектор (быстрая)": {
        "tiles": [],
        "maxzoom": 19,
        "attribution": "© Carto, OpenStreetMap",
    },
    "OpenTopoMap (рельеф)": {
        "tiles": [
            "https://a.tile.opentopomap.org/{z}/{x}/{y}.png",
            "https://b.tile.opentopomap.org/{z}/{x}/{y}.png",
            "https://c.tile.opentopomap.org/{z}/{x}/{y}.png",
        ],
        "maxzoom": 17,
        "attribution": "© OpenStreetMap, SRTM | OpenTopoMap",
    },
}

# Цвета нитки маршрута (RGBA)
COLOR_TRAIL = [16, 185, 129, 235]        # Изумрудно-зеленый — лесная дорога / тропа
COLOR_POLYGON = [14, 165, 233, 235]      # Сине-голубой — закрытая просека внутри полигона
COLOR_FOREST = [249, 115, 22, 240]       # Ярко-оранжевый — напрямую по лесу / обход по берегу
COLOR_WATER_DANGER = [239, 68, 68, 250]  # Ярко-красный — опасное пересечение открытой воды

# Кастомный .brf профиль без accesspenalty для прохода сквозь военные полигоны и лесные просеки
MILITARY_POLYGON_BRF = """# Tactical Pathfinder — Polygon & Forest Clearing Pedestrian Profile
---context:global
assign validForFoot = true
assign validForBikes = false
assign validForCars = false
assign considerTurnRestrictions = false
assign turnInstructionMode = 0
assign processUnusedTags = false
assign uphillcost = 50
assign uphillcutoff = 2.0
assign downhillcost = 25
assign downhillcutoff = 2.0

---context:way
assign turncost = 0
assign initialcost = 0
assign costfactor =
  if highway=motorway|motorway_link|trunk|trunk_link then 10000
  else if route=ferry then 10000
  else if highway= then 10000
  else if highway=track then
    if tracktype=grade1|grade2 then 1.0
    else if tracktype=grade3 then 1.15
    else 1.35
  else if highway=path|footway|bridleway|cycleway then 1.1
  else if highway=service|unclassified|residential|living_street then 1.25
  else if highway=tertiary|tertiary_link then 1.6
  else if highway=secondary|secondary_link then 2.5
  else if highway=primary|primary_link then 4.0
  else 1.5

---context:node
assign initialcost = 0
"""

# Армейская «улитка» 3x3 (строка 0 = юг, строка 2 = север; колонка 0 = запад, колонка 2 = восток)
SNAIL_GRID = [
    [7, 6, 5],  # Юг (0..333 м)
    [8, 9, 4],  # Центр (333..666 м)
    [1, 2, 3],  # Север (666..1000 м)
]
SNAIL_TO_RC = {
    1: (2, 0), 2: (2, 1), 3: (2, 2),
    8: (1, 0), 9: (1, 1), 4: (1, 2),
    7: (0, 0), 6: (0, 1), 5: (0, 2),
}

# Эталонный пресет: Марш Лосвидо — Должа (~30 км, Зона 6)
PRESET_LOSVIDO_DOLZHA = [
    ("Старт (Лосвидо)", 55.3200, 30.1400, SEG_OVERRIDE_AUTO),
    ("КП-1 (Просека З)", 55.3440, 30.1000, SEG_OVERRIDE_AUTO),
    ("КП-2 (Полигон СЗ)", 55.3780, 30.1180, SEG_OVERRIDE_AUTO),
    ("КП-3 (Высота С)", 55.3900, 30.1750, SEG_OVERRIDE_AUTO),
    ("КП-4 (Урочище СВ)", 55.3720, 30.2320, SEG_OVERRIDE_AUTO),
    ("КП-5 (Рубеж В)", 55.3350, 30.2580, SEG_OVERRIDE_AUTO),
    ("КП-6 (Опушка ЮВ)", 55.3120, 30.2150, SEG_OVERRIDE_AUTO),
    ("Финиш (Должа)", 55.3480, 30.2180, SEG_OVERRIDE_AUTO),
]


# =============================================================================
# ШАГ 1. ВСЕПРОХОДНОЕ ПАРАЛЛЕЛЬНОЕ ЯДРО МАРШРУТИЗАЦИИ
# (Тропы + Военные полигоны + Лес/земля напрямую + Anti-Detour + Island Fallback)
# =============================================================================

@st.cache_data(ttl=3600, show_spinner=False)
def upload_military_profile(brouter_url: str = BROUTER_BASE_URL) -> str | None:
    """Загружает кастомный .brf профиль без accesspenalty в BRouter API (кэш 1 час)."""
    try:
        resp = requests.post(
            f"{brouter_url.rstrip('/')}/profile",
            data=MILITARY_POLYGON_BRF.encode("utf-8"),
            headers={**HTTP_HEADERS, "Content-Type": "text/plain; charset=utf-8"},
            timeout=3.5,
        )
        if resp.ok:
            pid = str(resp.json().get("profileid", ""))
            if re.fullmatch(r"custom_[A-Za-z0-9_-]+", pid):
                return pid
    except Exception:
        pass
    return None


@st.cache_data(ttl=3600, show_spinner=False)
def query_brouter_pair(
    lat1: float,
    lon1: float,
    lat2: float,
    lon2: float,
    profile: str,
    brouter_url: str = BROUTER_BASE_URL,
) -> tuple[list[tuple[float, float]] | None, str]:
    """Запрос одного плеча (P_i -> P_{i+1}) в BRouter с таймаутом 3.5 сек и кэшем 1 час."""
    params = {
        "lonlats": f"{lon1:.6f},{lat1:.6f}|{lon2:.6f},{lat2:.6f}",
        "profile": profile,
        "alternativeidx": "0",
        "format": "geojson",
    }
    try:
        resp = requests.get(
            brouter_url.rstrip("/"),
            params=params,
            headers=HTTP_HEADERS,
            timeout=3.5,
        )
        if not resp.ok:
            return None, f"HTTP {resp.status_code}: {resp.text[:120]}"
        data = resp.json()
        for feat in data.get("features") or []:
            geom = feat.get("geometry") or {}
            if geom.get("type") == "LineString":
                raw = geom.get("coordinates") or []
                if len(raw) >= 2:
                    return [(float(c[1]), float(c[0])) for c in raw], "ok"
        return None, "Пустая геометрия BRouter"
    except requests.Timeout:
        return None, "Таймаут BRouter (3.5с)"
    except Exception as exc:
        return None, str(exc)[:120]


def _compute_single_leg_task(
    leg_idx: int,
    p1: dict[str, Any],
    p2: dict[str, Any],
    mode: str,
    max_detour: float,
    auto_avoid_water: bool,
    custom_pid: str | None,
    water_wkts: list[str],
    zone: int,
    mag_decl: float,
    script_ctx: Any = None,
) -> dict[str, Any]:
    """Независимый расчет одного плеча маршрута P_i -> P_{i+1} в рабочем потоке."""
    if script_ctx is not None and add_script_run_ctx is not None:
        try:
            add_script_run_ctx(threading.current_thread(), script_ctx)
        except Exception:
            pass

    lat1, lon1 = float(p1["lat"]), float(p1["lon"])
    lat2, lon2 = float(p2["lat"]), float(p2["lon"])
    override = str(p1.get("Тип участка", SEG_OVERRIDE_AUTO))

    angles = compute_leg_angles(lat1, lon1, lat2, lon2, zone, mag_decl)
    bird_m = angles["bird_m"]
    water_polys = [shapely_wkt.loads(w) for w in water_wkts] if water_wkts else []

    base_meta = {
        "leg_idx": leg_idx,
        "from_name": str(p1["Имя"]),
        "to_name": str(p2["Имя"]),
        "from_no": int(p1["№"]),
        "to_no": int(p2["№"]),
        **angles,
    }

    if bird_m < 2.0:
        coords = [(lat1, lon1), (lat2, lon2)]
        return {
            **base_meta,
            "coords": coords,
            "subsegments": [{"coords": coords, "kind": "forest"}],
            "real_m": 0.0,
            "surface_type": "Лес по азимуту",
            "surface_kind": "forest",
            "status_note": "Совпадающие точки",
            "water_warning": False,
        }

    # Режим 4: Чистый азимут («по птичке»)
    if mode == MODE_BEELINE and override != SEG_OVERRIDE_TRAIL:
        coords = [(lat1, lon1), (lat2, lon2)]
        return {
            **base_meta,
            "coords": coords,
            "subsegments": [{"coords": coords, "kind": "forest"}],
            "real_m": bird_m,
            "surface_type": "Чистый азимут",
            "surface_kind": "forest",
            "status_note": "Геодезическая прямая «по птичке»",
            "water_warning": False,
        }

    # Режим 3: Внедорожный ИЛИ принудительный оверрайд «Напрямую по лесу»
    if mode == MODE_OFFROAD or override == SEG_OVERRIDE_FOREST:
        coords, subsegs, water_warn, w_note = route_overland_segment(
            lat1, lon1, lat2, lon2, water_polys, auto_avoid_water
        )
        real_m = polyline_length_m(coords)
        note = "Напрямую по лесу / земле" + (f" ({w_note})" if w_note else "")
        return {
            **base_meta,
            "coords": coords,
            "subsegments": subsegs,
            "real_m": real_m,
            "surface_type": "Лес по азимуту",
            "surface_kind": "water_danger" if water_warn else "forest",
            "status_note": note,
            "water_warning": water_warn,
        }

    # Режим 1 (Тактический гибрид), Режим 2 (Проход сквозь полигоны) или оверрайд «Только тропа»
    effective_detour = 5.0 if override == SEG_OVERRIDE_TRAIL else max_detour
    routed_coords: list[tuple[float, float]] | None = None
    used_polygon_profile = False

    if mode == MODE_POLYGON:
        # Сначала пеший профиль hiking-mountain; при HTTP 400 или крюке — кастомный .brf без accesspenalty
        routed_coords, _ = query_brouter_pair(lat1, lon1, lat2, lon2, "hiking-mountain")
        if routed_coords is not None:
            road_m_check = polyline_length_m(routed_coords)
            if road_m_check > bird_m * effective_detour and custom_pid:
                poly_coords, _ = query_brouter_pair(lat1, lon1, lat2, lon2, custom_pid)
                if poly_coords is not None and polyline_length_m(poly_coords) < road_m_check:
                    routed_coords = poly_coords
                    used_polygon_profile = True
        else:
            if custom_pid:
                routed_coords, _ = query_brouter_pair(lat1, lon1, lat2, lon2, custom_pid)
                if routed_coords is not None:
                    used_polygon_profile = True
            if routed_coords is None:
                routed_coords, _ = query_brouter_pair(lat1, lon1, lat2, lon2, "trekking")
    else:
        # Режим 1: Тактический гибрид
        routed_coords, _ = query_brouter_pair(lat1, lon1, lat2, lon2, "hiking-mountain")
        if routed_coords is None and custom_pid:
            routed_coords, _ = query_brouter_pair(lat1, lon1, lat2, lon2, custom_pid)
            if routed_coords is not None:
                used_polygon_profile = True
        elif routed_coords is not None and custom_pid:
            if polyline_length_m(routed_coords) > bird_m * effective_detour:
                poly_coords, _ = query_brouter_pair(lat1, lon1, lat2, lon2, custom_pid)
                if poly_coords is not None and polyline_length_m(poly_coords) < polyline_length_m(routed_coords):
                    routed_coords = poly_coords
                    used_polygon_profile = True

    # Anti-Detour Engine
    if routed_coords is not None:
        road_m = polyline_length_m(routed_coords)
        if road_m <= bird_m * effective_detour:
            kind = "polygon" if used_polygon_profile else "trail"
            label = "Полигон" if used_polygon_profile else "Тропа"
            note = (
                "Закрытая просека полигона (BRouter custom .brf)"
                if used_polygon_profile
                else "Лесная дорога / тропа (BRouter)"
            )
            return {
                **base_meta,
                "coords": routed_coords,
                "subsegments": [{"coords": routed_coords, "kind": kind}],
                "real_m": road_m,
                "surface_type": label,
                "surface_kind": kind,
                "status_note": note,
                "water_warning": False,
            }

        # Сработал Anti-Detour Engine: срез через лес по азимуту
        coords, subsegs, water_warn, w_note = route_overland_segment(
            lat1, lon1, lat2, lon2, water_polys, auto_avoid_water
        )
        real_m = polyline_length_m(coords)
        note = f"Срез через лес по азимуту (обход по дорогам был {road_m / 1000.0:.1f} км)"
        if w_note:
            note += f" · {w_note}"
        return {
            **base_meta,
            "coords": coords,
            "subsegments": subsegs,
            "real_m": real_m,
            "surface_type": "Лес по азимуту",
            "surface_kind": "water_danger" if water_warn else "forest",
            "status_note": note,
            "water_warning": water_warn,
        }

    # Безотказный фолбэк «Островов» (HTTP 400 / таймаут / вне OSM-троп)
    coords, subsegs, water_warn, w_note = route_overland_segment(
        lat1, lon1, lat2, lon2, water_polys, auto_avoid_water
    )
    real_m = polyline_length_m(coords)
    note = "По целине / лесу (вне троп)"
    if w_note:
        note += f" · {w_note}"
    return {
        **base_meta,
        "coords": coords,
        "subsegments": subsegs,
        "real_m": real_m,
        "surface_type": "Лес по азимуту",
        "surface_kind": "water_danger" if water_warn else "forest",
        "status_note": note,
        "water_warning": water_warn,
    }


def compute_all_legs(
    active_df: pd.DataFrame,
    mode: str,
    max_detour: float,
    auto_avoid_water: bool,
    water_polys: list[Polygon],
    zone: int,
    mag_decl: float,
) -> list[dict[str, Any]]:
    """Параллельный расчет всех независимых пар (P_i -> P_{i+1}) в ThreadPoolExecutor(max_workers=8)."""
    if len(active_df) < 2:
        return []

    rows = active_df.to_dict(orient="records")
    water_wkts = [p.wkt for p in water_polys]
    custom_pid = upload_military_profile() if mode in (MODE_HYBRID, MODE_POLYGON) else None

    if "leg_cache" not in st.session_state:
        st.session_state.leg_cache = {}
    leg_cache: dict[tuple[Any, ...], dict[str, Any]] = st.session_state.leg_cache

    results: list[dict[str, Any] | None] = [None] * (len(rows) - 1)
    to_compute: list[tuple[int, tuple[Any, ...], dict[str, Any], dict[str, Any]]] = []

    water_sig = hash(tuple(water_wkts)) if water_wkts else 0
    for i in range(len(rows) - 1):
        p1, p2 = rows[i], rows[i + 1]
        cache_key = (
            round(float(p1["lat"]), 6),
            round(float(p1["lon"]), 6),
            round(float(p2["lat"]), 6),
            round(float(p2["lon"]), 6),
            str(p1.get("Тип участка", SEG_OVERRIDE_AUTO)),
            mode,
            round(max_detour, 2),
            auto_avoid_water,
            custom_pid,
            water_sig,
            zone,
            round(mag_decl, 2),
        )
        cached = leg_cache.get(cache_key)
        if cached is not None:
            results[i] = {
                **cached,
                "leg_idx": i,
                "from_name": str(p1["Имя"]),
                "to_name": str(p2["Имя"]),
                "from_no": int(p1["№"]),
                "to_no": int(p2["№"]),
            }
        else:
            to_compute.append((i, cache_key, p1, p2))

    if to_compute:
        script_ctx = get_script_run_ctx() if get_script_run_ctx is not None else None
        with concurrent.futures.ThreadPoolExecutor(max_workers=8) as pool:
            future_map = {
                pool.submit(
                    _compute_single_leg_task,
                    idx,
                    p1,
                    p2,
                    mode,
                    max_detour,
                    auto_avoid_water,
                    custom_pid,
                    water_wkts,
                    zone,
                    mag_decl,
                    script_ctx,
                ): (idx, key)
                for idx, key, p1, p2 in to_compute
            }
            for fut in concurrent.futures.as_completed(future_map):
                idx, key = future_map[fut]
                leg_data = fut.result()
                results[idx] = leg_data
                if len(leg_cache) > 500:
                    leg_cache.clear()
                leg_cache[key] = leg_data

    return [r for r in results if r is not None]


# =============================================================================
# ШАГ 2. ОБХОД ОЗЕР И БОЛОТ (OVERPASS API + SHAPELY WATER & SWAMP AVOIDANCE)
# =============================================================================

def _build_polygons_from_osm(elements: list[dict[str, Any]]) -> tuple[list[Polygon], list[Polygon]]:
    """Собирает валидные Shapely-полигоны водоемов и болот из ответа Overpass."""
    water_polys: list[Polygon] = []
    swamp_polys: list[Polygon] = []

    def classify(tags: dict[str, Any]) -> str | None:
        if tags.get("natural") == "water" or tags.get("waterway") == "riverbank":
            return "water"
        if tags.get("natural") == "wetland":
            return "swamp"
        return None

    for el in elements:
        tags = el.get("tags") or {}
        kind = classify(tags)
        if not kind:
            continue

        extracted: list[Polygon] = []
        el_type = el.get("type")
        if el_type == "way":
            geom = el.get("geometry") or []
            pts = [(float(p["lon"]), float(p["lat"])) for p in geom if "lon" in p and "lat" in p]
            if len(pts) >= 4:
                if pts[0] != pts[-1]:
                    pts.append(pts[0])
                try:
                    poly = make_valid(Polygon(pts))
                    if poly.geom_type == "Polygon" and not poly.is_empty:
                        extracted.append(poly)
                    elif hasattr(poly, "geoms"):
                        extracted.extend(g for g in poly.geoms if g.geom_type == "Polygon" and not g.is_empty)
                except Exception:
                    pass
        elif el_type == "relation":
            outers, inners = [], []
            for m in el.get("members") or []:
                geom = m.get("geometry") or []
                pts = [(float(p["lon"]), float(p["lat"])) for p in geom if "lon" in p and "lat" in p]
                if len(pts) >= 2:
                    line = LineString(pts)
                    if m.get("role") == "inner":
                        inners.append(line)
                    else:
                        outers.append(line)
            if outers:
                try:
                    outer_polys = list(polygonize(unary_union(outers)))
                    inner_polys = list(polygonize(unary_union(inners))) if inners else []
                    if outer_polys:
                        area = unary_union(outer_polys)
                        if inner_polys:
                            area = area.difference(unary_union(inner_polys))
                        area = make_valid(area)
                        if area.geom_type == "Polygon" and not area.is_empty:
                            extracted.append(area)
                        elif hasattr(area, "geoms"):
                            extracted.extend(g for g in area.geoms if g.geom_type == "Polygon" and not g.is_empty)
                except Exception:
                    pass

        for poly in extracted:
            if poly.area < 1e-8:
                continue
            if kind == "water":
                water_polys.append(poly)
            else:
                swamp_polys.append(poly)

    return water_polys, swamp_polys


def _query_single_overpass(endpoint: str, query: str) -> tuple[list[dict[str, Any]] | None, str]:
    """Одиночный запрос к зеркалу Overpass (таймаут 3.5 сек)."""
    try:
        resp = requests.post(
            endpoint,
            data={"data": query},
            headers={**HTTP_HEADERS, "Accept": "application/json"},
            timeout=3.5,
        )
        if not resp.ok:
            return None, f"HTTP {resp.status_code}"
        raw_text = (resp.text or "").strip()
        if not raw_text or not raw_text.startswith("{"):
            return None, "пустой ответ / перегрузка зеркала"
        payload = resp.json()
        elements = payload.get("elements")
        if not isinstance(elements, list):
            return None, "нет списка elements"
        return elements, "ok"
    except requests.Timeout:
        return None, "таймаут 3.5с"
    except Exception as exc:
        return None, str(exc)[:90]


@st.cache_data(ttl=3600, show_spinner=False)
def fetch_water_swamp_wkt(
    south: float,
    west: float,
    north: float,
    east: float,
    retry_token: int = 0,
) -> tuple[list[str], list[str], bool, str]:
    """Один пакетный запрос водоемов и болот на весь район маршрута (параллельная гонка зеркал, 3.5с)."""
    _ = retry_token
    if (north - south) > 1.2 or (east - west) > 1.8:
        return [], [], False, "Район слишком велик для автозагрузки водоемов (>130 км)."

    box = f"({south:.5f},{west:.5f},{north:.5f},{east:.5f})"
    query = (
        "[out:json][timeout:3];"
        "("
        f'way["natural"="water"]{box};'
        f'relation["natural"="water"]{box};'
        f'way["waterway"="riverbank"]{box};'
        f'way["natural"="wetland"]{box};'
        ");"
        "out tags geom qt;"
    )

    last_err = ""
    pool = concurrent.futures.ThreadPoolExecutor(max_workers=len(OVERPASS_ENDPOINTS))
    try:
        futs = [pool.submit(_query_single_overpass, ep, query) for ep in OVERPASS_ENDPOINTS]
        for fut in concurrent.futures.as_completed(futs):
            elements, err = fut.result()
            if elements is not None:
                waters, swamps = _build_polygons_from_osm(elements)
                return (
                    [p.wkt for p in waters],
                    [p.wkt for p in swamps],
                    True,
                    f"Overpass онлайн: {len(waters)} водоемов, {len(swamps)} болот",
                )
            last_err = err
    finally:
        pool.shutdown(wait=False, cancel_futures=True)

    return [], [], False, f"Офлайн-режим водоемов (Overpass: {last_err})"


def load_water_swamp_polys(
    coords_latlon: list[tuple[float, float]],
    pad_deg: float = 0.03,
    retry_token: int = 0,
) -> tuple[list[Polygon], list[Polygon], bool, str]:
    """Загружает и десериализует полигоны воды и болот на весь район маршрута."""
    if not coords_latlon:
        return [], [], True, "Нет точек"
    lats = [c[0] for c in coords_latlon]
    lons = [c[1] for c in coords_latlon]
    south = round(min(lats) - pad_deg, 3)
    north = round(max(lats) + pad_deg, 3)
    west = round(min(lons) - pad_deg * 1.4, 3)
    east = round(max(lons) + pad_deg * 1.4, 3)
    w_wkts, s_wkts, online, msg = fetch_water_swamp_wkt(south, west, north, east, retry_token)
    return (
        [shapely_wkt.loads(w) for w in w_wkts],
        [shapely_wkt.loads(s) for s in s_wkts],
        online,
        msg,
    )


def find_points_in_water(df: pd.DataFrame, water_polys: list[Polygon]) -> list[int]:
    """Возвращает индексы КП, случайно попавших в акваторию водоема."""
    if not water_polys or df.empty:
        return []
    wet_indices = []
    for idx, row in df.iterrows():
        pt = Point(float(row["lon"]), float(row["lat"]))
        if any(poly.contains(pt) for poly in water_polys):
            wet_indices.append(idx)
    return wet_indices


def shift_point_to_dry_land(
    lat: float,
    lon: float,
    water_polys: list[Polygon],
    buffer_deg: float = 0.00035,
) -> tuple[float, float, bool]:
    """Авто-сдвиг точки из воды на ближайшую внешнюю границу полигона + ~30 м буфер."""
    pt = Point(lon, lat)
    for poly in water_polys:
        if poly.contains(pt) or poly.distance(pt) < 1e-6:
            buffered = poly.buffer(buffer_deg)
            if buffered.geom_type == "MultiPolygon":
                buffered = max(buffered.geoms, key=lambda g: g.area)
            _, nearest_on_shore = nearest_points(pt, buffered.exterior)
            return round(float(nearest_on_shore.y), 6), round(float(nearest_on_shore.x), 6), True
    return lat, lon, False


def _extract_ring_arc(
    ring: LineString,
    d_start: float,
    d_end: float,
    forward: bool,
) -> list[tuple[float, float]]:
    """Извлекает дугу вдоль замкнутого кольца берега от d_start до d_end (слева или справа)."""
    total_len = ring.length
    if total_len <= 0:
        return []
    ring_coords = list(ring.coords)
    cum = [0.0]
    for a, b in zip(ring_coords, ring_coords[1:]):
        cum.append(cum[-1] + math.hypot(b[0] - a[0], b[1] - a[1]))

    p_start = ring.interpolate(d_start)
    p_end = ring.interpolate(d_end)
    pts: list[tuple[float, float]] = [(p_start.x, p_start.y)]

    if forward:
        if d_start <= d_end:
            for c_val, xy in zip(cum, ring_coords):
                if d_start < c_val < d_end:
                    pts.append((xy[0], xy[1]))
        else:
            for c_val, xy in zip(cum, ring_coords):
                if c_val > d_start:
                    pts.append((xy[0], xy[1]))
            for c_val, xy in zip(cum, ring_coords):
                if 0.0 < c_val < d_end:
                    pts.append((xy[0], xy[1]))
    else:
        if d_start >= d_end:
            for c_val, xy in reversed(list(zip(cum, ring_coords))):
                if d_end < c_val < d_start:
                    pts.append((xy[0], xy[1]))
        else:
            for c_val, xy in reversed(list(zip(cum, ring_coords))):
                if 0.0 < c_val < d_start:
                    pts.append((xy[0], xy[1]))
            for c_val, xy in reversed(list(zip(cum, ring_coords))):
                if c_val > d_end:
                    pts.append((xy[0], xy[1]))

    pts.append((p_end.x, p_end.y))
    return pts


def _detour_single_polygon(
    p_from: tuple[float, float],
    p_to: tuple[float, float],
    poly: Polygon,
    buffer_deg: float = 0.0003,
) -> list[tuple[float, float]]:
    """Прокладывает кратчайший сухой обход озера по water_polygon.buffer(0.0003).exterior."""
    buffered = poly.buffer(buffer_deg)
    if buffered.is_empty:
        return [p_from, p_to]
    if buffered.geom_type == "MultiPolygon":
        buffered = max(buffered.geoms, key=lambda g: g.area)
    if buffered.geom_type != "Polygon":
        return [p_from, p_to]

    ring = buffered.exterior
    seg = LineString([p_from, p_to])
    if seg.intersection(buffered).is_empty:
        return [p_from, p_to]

    boundary_hits = seg.intersection(ring)
    hit_points: list[Point] = []
    if boundary_hits.geom_type == "Point":
        hit_points = [boundary_hits]
    elif boundary_hits.geom_type == "LineString":
        c = list(boundary_hits.coords)
        hit_points.extend([Point(c[0]), Point(c[-1])])
    elif hasattr(boundary_hits, "geoms"):
        for g in boundary_hits.geoms:
            if g.geom_type == "Point":
                hit_points.append(g)
            elif g.geom_type == "LineString":
                c = list(g.coords)
                hit_points.extend([Point(c[0]), Point(c[-1])])

    pt_from, pt_to = Point(p_from), Point(p_to)
    if len(hit_points) < 2:
        entry_pt = nearest_points(pt_from, ring)[1]
        exit_pt = nearest_points(pt_to, ring)[1]
    else:
        hit_points.sort(key=lambda pt: seg.project(pt))
        entry_pt, exit_pt = hit_points[0], hit_points[-1]

    d1, d2 = ring.project(entry_pt), ring.project(exit_pt)
    arc_fwd = _extract_ring_arc(ring, d1, d2, forward=True)
    arc_bwd = _extract_ring_arc(ring, d1, d2, forward=False)

    len_fwd = polyline_length_m([(y, x) for x, y in arc_fwd])
    len_bwd = polyline_length_m([(y, x) for x, y in arc_bwd])
    best_arc = arc_fwd if len_fwd <= len_bwd else arc_bwd

    if len(best_arc) > 6:
        simp = LineString(best_arc).simplify(0.00008, preserve_topology=False)
        cand = list(simp.coords)
        if not LineString(cand).intersects(poly):
            best_arc = cand

    result = [p_from]
    for pt in best_arc:
        if math.hypot(pt[0] - result[-1][0], pt[1] - result[-1][1]) > 1e-6:
            result.append(pt)
    if math.hypot(p_to[0] - result[-1][0], p_to[1] - result[-1][1]) > 1e-6:
        result.append(p_to)
    return result


def route_overland_segment(
    lat1: float,
    lon1: float,
    lat2: float,
    lon2: float,
    water_polys: list[Polygon],
    auto_avoid_water: bool,
) -> tuple[list[tuple[float, float]], list[dict[str, Any]], bool, str]:
    """Строит прямой лесной отрезок с проверкой LineString.intersects(water_polygon) и сухим обходом."""
    p1_xy, p2_xy = (lon1, lat1), (lon2, lat2)
    direct_line = LineString([p1_xy, p2_xy])

    if not water_polys:
        coords = [(lat1, lon1), (lat2, lon2)]
        return coords, [{"coords": coords, "kind": "forest"}], False, ""

    hit_polys = [p for p in water_polys if direct_line.intersects(p)]
    if not hit_polys:
        coords = [(lat1, lon1), (lat2, lon2)]
        return coords, [{"coords": coords, "kind": "forest"}], False, ""

    merged = unary_union(hit_polys)
    poly_list: list[Polygon] = []
    if merged.geom_type == "Polygon":
        poly_list = [merged]
    elif hasattr(merged, "geoms"):
        poly_list = [g for g in merged.geoms if g.geom_type == "Polygon"]
    poly_list.sort(key=lambda p: direct_line.project(p.centroid))

    if auto_avoid_water:
        current_path = [p1_xy, p2_xy]
        detoured = False
        for poly in poly_list[:6]:
            new_path = [current_path[0]]
            for a, b in zip(current_path, current_path[1:]):
                if LineString([a, b]).intersects(poly):
                    detour = _detour_single_polygon(a, b, poly, buffer_deg=0.0003)
                    new_path.extend(detour[1:])
                    detoured = True
                else:
                    new_path.append(b)
            current_path = new_path

        coords_latlon = [(y, x) for x, y in current_path]
        still_wet = any(LineString(current_path).crosses(p) for p in poly_list)
        if still_wet:
            return (
                coords_latlon,
                [{"coords": coords_latlon, "kind": "water_danger"}],
                True,
                "⚠️ Точка находится в воде или озеро не удалось обойти полностью",
            )
        return (
            coords_latlon,
            [{"coords": coords_latlon, "kind": "forest"}],
            False,
            "сухой обход озера по берегу" if detoured else "",
        )

    # Авто-обход выключен -> подсвечиваем пересечение воды ярко-красным
    water_union = unary_union(poly_list)
    subsegments: list[dict[str, Any]] = []
    dry_part = direct_line.difference(water_union)
    wet_part = direct_line.intersection(water_union)

    def _collect_lines(geom: Any, kind: str) -> None:
        if geom.is_empty:
            return
        if isinstance(geom, LineString) and len(geom.coords) >= 2:
            subsegments.append({"coords": [(y, x) for x, y in geom.coords], "kind": kind})
        elif isinstance(geom, MultiLineString) or hasattr(geom, "geoms"):
            for child in geom.geoms:
                _collect_lines(child, kind)

    _collect_lines(dry_part, "forest")
    _collect_lines(wet_part, "water_danger")
    if not subsegments:
        subsegments = [{"coords": [(lat1, lon1), (lat2, lon2)], "kind": "water_danger"}]

    return (
        [(lat1, lon1), (lat2, lon2)],
        subsegments,
        True,
        "⚠️ Луч пересекает открытую воду! Включите авто-обход озер по берегу.",
    )


# =============================================================================
# ШАГ 3. УПРАВЛЕНИЕ ТОЧКАМИ 1-В-1 КАК В ALPINEQUEST (БЕЗ СБРОСА СПИСКА)
# =============================================================================

def build_waypoints_df(
    items: list[tuple[str, float, float, str]],
    zone: int,
) -> pd.DataFrame:
    """Создает канонический DataFrame st.session_state.waypoints."""
    rows = []
    for i, (name, lat, lon, seg_type) in enumerate(items, start=1):
        x_sk, y_sk = wgs_to_sk(lat, lon, zone)
        rows.append(
            {
                "Активна": True,
                "№": i,
                "Имя": name,
                "X_SK42": int(x_sk),
                "Y_SK42": int(y_sk),
                "lat": round(float(lat), 6),
                "lon": round(float(lon), 6),
                "Тип участка": seg_type if seg_type in SEG_OVERRIDES else SEG_OVERRIDE_AUTO,
            }
        )
    return pd.DataFrame(rows)


def normalize_waypoints_df(df: pd.DataFrame, zone: int) -> pd.DataFrame:
    """Гарантирует строгие типы столбцов, нумерацию 1..N и полный формат Y с зоной."""
    cols = ["Активна", "№", "Имя", "X_SK42", "Y_SK42", "lat", "lon", "Тип участка"]
    if df.empty:
        return pd.DataFrame(columns=cols)
    out = df.copy().reset_index(drop=True)
    out["Активна"] = out["Активна"].fillna(True).astype(bool)
    out["№"] = list(range(1, len(out) + 1))
    out["Имя"] = [
        str(v).strip() if pd.notna(v) and str(v).strip() else f"КП {i + 1}"
        for i, v in enumerate(out["Имя"])
    ]
    out["Тип участка"] = [
        v if v in SEG_OVERRIDES else SEG_OVERRIDE_AUTO for v in out["Тип участка"]
    ]
    out["X_SK42"] = out["X_SK42"].astype(int)
    out["Y_SK42"] = [parse_sk42_y(v, zone) for v in out["Y_SK42"]]
    out["lat"] = out["lat"].astype(float).round(6)
    out["lon"] = out["lon"].astype(float).round(6)
    return out[cols]


def recalc_df_for_zone(df: pd.DataFrame, new_zone: int) -> pd.DataFrame:
    """Пересчитывает X_SK42 и Y_SK42 всех точек при смене зоны СК-42 (5 <-> 6)."""
    if df.empty:
        return df
    out = df.copy()
    xs, ys = [], []
    for _, r in out.iterrows():
        x_sk, y_sk = wgs_to_sk(float(r["lat"]), float(r["lon"]), new_zone)
        xs.append(x_sk)
        ys.append(y_sk)
    out["X_SK42"] = xs
    out["Y_SK42"] = ys
    return normalize_waypoints_df(out, new_zone)


def sync_edited_waypoints(
    orig_df: pd.DataFrame,
    edited_df: pd.DataFrame,
    coord_mode: str,
    zone: int,
) -> tuple[pd.DataFrame, bool]:
    """Двусторонняя синхронизация правок st.data_editor без сброса списка и без дрейфа."""
    if edited_df.empty:
        return normalize_waypoints_df(edited_df, zone), not orig_df.empty

    # Карта неизмененных пар координат для сохранения точности при удалении строк
    sk_to_wgs_map = {
        (int(r["X_SK42"]), int(r["Y_SK42"])): (float(r["lat"]), float(r["lon"]))
        for _, r in orig_df.iterrows()
    }
    wgs_to_sk_map = {
        (round(float(r["lat"]), 6), round(float(r["lon"]), 6)): (int(r["X_SK42"]), int(r["Y_SK42"]))
        for _, r in orig_df.iterrows()
    }

    rebuilt_rows = []
    changed = len(edited_df) != len(orig_df)

    fallback_lat = float(orig_df.iloc[-1]["lat"]) if not orig_df.empty else 55.3400
    fallback_lon = float(orig_df.iloc[-1]["lon"]) if not orig_df.empty else 30.1800

    for idx in range(len(edited_df)):
        row = edited_df.iloc[idx]
        active = True if pd.isna(row.get("Активна")) else bool(row.get("Активна"))
        name_raw = row.get("Имя")
        name = str(name_raw).strip() if pd.notna(name_raw) and str(name_raw).strip() else f"КП {idx + 1}"
        seg_type = row.get("Тип участка")
        seg_type = seg_type if seg_type in SEG_OVERRIDES else SEG_OVERRIDE_AUTO
        orig_row = orig_df.iloc[idx] if idx < len(orig_df) else None

        if coord_mode == "СК-42 (X / Y)":
            x_raw, y_raw = row.get("X_SK42"), row.get("Y_SK42")
            if pd.isna(x_raw) or pd.isna(y_raw) or float(x_raw) < 100_000:
                lat = round(fallback_lat + 0.004, 6)
                lon = round(fallback_lon + 0.004, 6)
                x_sk, y_sk = wgs_to_sk(lat, lon, zone)
                changed = True
            else:
                x_sk = int(round(float(x_raw)))
                y_sk = parse_sk42_y(float(y_raw), zone)
                if orig_row is not None and int(orig_row["X_SK42"]) == x_sk and int(orig_row["Y_SK42"]) == y_sk:
                    lat, lon = float(orig_row["lat"]), float(orig_row["lon"])
                elif (x_sk, y_sk) in sk_to_wgs_map:
                    lat, lon = sk_to_wgs_map[(x_sk, y_sk)]
                    changed = True
                else:
                    try:
                        lat, lon = sk_to_wgs(x_sk, y_sk, zone)
                        if not (-85.0 <= lat <= 85.0 and -180.0 <= lon <= 180.0):
                            raise ValueError("Out of bounds")
                    except Exception:
                        lat, lon = fallback_lat, fallback_lon
                        x_sk, y_sk = wgs_to_sk(lat, lon, zone)
                    changed = True
        else:
            lat_raw, lon_raw = row.get("lat"), row.get("lon")
            if pd.isna(lat_raw) or pd.isna(lon_raw):
                lat = round(fallback_lat + 0.004, 6)
                lon = round(fallback_lon + 0.004, 6)
                x_sk, y_sk = wgs_to_sk(lat, lon, zone)
                changed = True
            else:
                lat = round(float(lat_raw), 6)
                lon = round(float(lon_raw), 6)
                if (
                    orig_row is not None
                    and abs(float(orig_row["lat"]) - lat) < 1e-6
                    and abs(float(orig_row["lon"]) - lon) < 1e-6
                ):
                    x_sk, y_sk = int(orig_row["X_SK42"]), int(orig_row["Y_SK42"])
                elif (lat, lon) in wgs_to_sk_map:
                    x_sk, y_sk = wgs_to_sk_map[(lat, lon)]
                    changed = True
                else:
                    x_sk, y_sk = wgs_to_sk(lat, lon, zone)
                    changed = True

        if orig_row is not None:
            if (
                bool(orig_row["Активна"]) != active
                or str(orig_row["Имя"]) != name
                or str(orig_row["Тип участка"]) != seg_type
            ):
                changed = True

        fallback_lat, fallback_lon = lat, lon
        rebuilt_rows.append(
            {
                "Активна": active,
                "№": idx + 1,
                "Имя": name,
                "X_SK42": int(x_sk),
                "Y_SK42": int(y_sk),
                "lat": lat,
                "lon": lon,
                "Тип участка": seg_type,
            }
        )

    return pd.DataFrame(rebuilt_rows), changed


def init_session_state() -> None:
    """Инициализация состояния приложения в st.session_state."""
    if "sk42_zone" not in st.session_state:
        st.session_state.sk42_zone = 6
    if "waypoints" not in st.session_state:
        st.session_state.waypoints = build_waypoints_df(PRESET_LOSVIDO_DOLZHA, st.session_state.sk42_zone)
    if "wp_ver" not in st.session_state:
        st.session_state.wp_ver = 0
    if "map_focus" not in st.session_state:
        st.session_state.map_focus = None
    if "map_focus_label" not in st.session_state:
        st.session_state.map_focus_label = "Весь маршрут (авто)"
    if st.session_state.pop("pending_reset_focus", False):
        st.session_state.map_focus_label = "Весь маршрут (авто)"
    if "auto_avoid_water" not in st.session_state:
        st.session_state.auto_avoid_water = True
    if "pending_auto_avoid_water" in st.session_state:
        st.session_state.auto_avoid_water = bool(st.session_state.pop("pending_auto_avoid_water"))
    if "overpass_retry" not in st.session_state:
        st.session_state.overpass_retry = 0
    if "notice_msg" not in st.session_state:
        st.session_state.notice_msg = None


def bump_waypoints(new_df: pd.DataFrame, zone: int, notice: str | None = None) -> None:
    """Обновляет таблицу точек, инкрементирует версию редактора и перерисовывает UI."""
    st.session_state.waypoints = normalize_waypoints_df(new_df, zone)
    st.session_state.wp_ver += 1
    if notice:
        st.session_state.notice_msg = notice
    st.rerun()


# =============================================================================
# ШАГ 4. ВОЕННАЯ ГЕОДЕЗИЯ СК-42 И ЦЕЛЕУКАЗАНИЕ (PYPROJ)
# =============================================================================

@st.cache_resource(show_spinner=False)
def get_sk42_transformer(zone: int) -> Transformer:
    """Трансформер СК-42 Гаусса — Крюгера (EPSG:28405 / EPSG:28406) <-> WGS-84 (EPSG:4326)."""
    epsg = 28405 if zone == 5 else 28406
    return Transformer.from_crs(CRS.from_epsg(epsg), CRS.from_epsg(4326), always_xy=True)


def parse_sk42_y(y_val: float | int, zone: int) -> int:
    """Умный парсер Y: если введено 6 цифр без номера зоны (314420), добавляет zone * 1_000_000."""
    y_int = int(round(float(y_val)))
    if 0 < y_int < 1_000_000:
        return zone * 1_000_000 + y_int
    return y_int


def sk_to_wgs(x_north: float, y_east: float, zone: int) -> tuple[float, float]:
    """СК-42 (X — север, Y — восток с зоной) -> WGS-84 (lat, lon)."""
    y_full = parse_sk42_y(y_east, zone)
    lon, lat = get_sk42_transformer(zone).transform(float(y_full), float(x_north))
    return round(float(lat), 6), round(float(lon), 6)


def wgs_to_sk(lat: float, lon: float, zone: int) -> tuple[int, int]:
    """WGS-84 (lat, lon) -> СК-42 (X_SK42 — север, Y_SK42 — восток с зоной)."""
    y_east, x_north = get_sk42_transformer(zone).transform(
        float(lon), float(lat), direction=TransformDirection.INVERSE
    )
    return int(round(x_north)), int(round(y_east))


def haversine_m(lat1: float, lon1: float, lat2: float, lon2: float) -> float:
    """Прямая геодезическая дистанция «по птичке» (формула гаверсинуса, м)."""
    r = 6_371_008.8
    phi1, phi2 = math.radians(lat1), math.radians(lat2)
    dphi = math.radians(lat2 - lat1)
    dlam = math.radians(lon2 - lon1)
    a = math.sin(dphi / 2.0) ** 2 + math.cos(phi1) * math.cos(phi2) * math.sin(dlam / 2.0) ** 2
    return 2.0 * r * math.atan2(math.sqrt(a), math.sqrt(max(0.0, 1.0 - a)))


def polyline_length_m(coords_latlon: list[tuple[float, float]]) -> float:
    """Суммарная длина ломаной [(lat, lon), ...] в метрах."""
    if len(coords_latlon) < 2:
        return 0.0
    return sum(haversine_m(a[0], a[1], b[0], b[1]) for a, b in zip(coords_latlon, coords_latlon[1:]))


def meridian_convergence_deg(lat: float, lon: float, zone: int) -> float:
    """Сближение меридианов γ = (λ - L0) * sin(φ) в градусах."""
    l0 = 6.0 * zone - 3.0  # 27° для зоны 5, 33° для зоны 6
    return (lon - l0) * math.sin(math.radians(lat))


def deg_to_mils_str(deg: float) -> str:
    """Перевод градусов в деления угломера (00-00, где 60-00 = 360°)."""
    mils = int(round((deg % 360.0) * 6000.0 / 360.0)) % 6000
    return f"{mils // 100:02d}-{mils % 100:02d}"


def parse_mils_to_deg(mils_text: str) -> float:
    """Парсер дирекционного угла формата '15-25' или '1525' в градусы."""
    cleaned = mils_text.strip().replace(" ", "").replace(".", "-")
    if "-" in cleaned:
        parts = cleaned.split("-", 1)
        total_mils = int(parts[0] or "0") * 100 + int(parts[1] or "0")
    else:
        total_mils = int(float(cleaned))
    return (total_mils % 6000) * 360.0 / 6000.0


def compute_leg_angles(
    lat1: float,
    lon1: float,
    lat2: float,
    lon2: float,
    zone: int,
    mag_decl_deg: float,
) -> dict[str, Any]:
    """Истинный азимут, магнитный азимут, дирекционный угол (градусы и ДД-ДД) и сближение меридианов."""
    az_true, _, dist_geod = GEOD.inv(lon1, lat1, lon2, lat2)
    az_true = az_true % 360.0
    az_mag = (az_true - mag_decl_deg) % 360.0

    x1, y1 = wgs_to_sk(lat1, lon1, zone)
    x2, y2 = wgs_to_sk(lat2, lon2, zone)
    dir_deg = 0.0 if (x1 == x2 and y1 == y2) else math.degrees(math.atan2(y2 - y1, x2 - x1)) % 360.0
    gamma = meridian_convergence_deg(lat1, lon1, zone)

    return {
        "true_az": az_true,
        "mag_az": az_mag,
        "dir_deg": dir_deg,
        "dir_mils": deg_to_mils_str(dir_deg),
        "gamma": gamma,
        "bird_m": haversine_m(lat1, lon1, lat2, lon2),
        "geod_m": dist_geod,
    }


def sk42_square_and_snail(x_north: int, y_east: int) -> str:
    """Армейский квадрат и «улитка» (1..9), например 'Кв. 4014-7'."""
    x_km = (int(x_north) // 1000) % 100
    y_km = (int(y_east) // 1000) % 100
    dx = int(x_north) % 1000
    dy = int(y_east) % 1000
    row = min(2, max(0, int(dx * 3 // 1000)))
    col = min(2, max(0, int(dy * 3 // 1000)))
    return f"Кв. {x_km:02d}{y_km:02d}-{SNAIL_GRID[row][col]}"


def square_snail_to_sk42(
    x_prefix_100k: int,
    y_prefix_100k: int,
    square_4digits: str,
    snail: int,
    zone: int,
) -> tuple[int, int]:
    """Конвертер ввода точки по «Квадрату и Улитке» в центр ячейки СК-42 (X, Y)."""
    digits = re.sub(r"\D", "", square_4digits)
    if len(digits) != 4:
        raise ValueError("Квадрат должен состоять ровно из 4 цифр (например, 4014).")
    if snail not in SNAIL_TO_RC:
        raise ValueError("Улитка должна быть цифрой от 1 до 9.")
    x_km, y_km = int(digits[:2]), int(digits[2:])
    row, col = SNAIL_TO_RC[snail]
    dx = int(round((row + 0.5) * (1000.0 / 3.0)))
    dy = int(round((col + 0.5) * (1000.0 / 3.0)))
    x_full = x_prefix_100k * 100_000 + x_km * 1000 + dx
    y_full = parse_sk42_y(y_prefix_100k * 100_000 + y_km * 1000 + dy, zone)
    return x_full, y_full


def polar_resection(
    lat0: float,
    lon0: float,
    angle_kind: str,
    angle_value: float,
    distance_m: float,
    zone: int,
    mag_decl_deg: float,
) -> tuple[float, float, int, int]:
    """Полярная засечка: опорная точка + угол (Аз.м / Аз.и / ДУ) + дальность -> новая точка."""
    gamma = meridian_convergence_deg(lat0, lon0, zone)
    if angle_kind == "Магнитный азимут (°)":
        az_true = (angle_value + mag_decl_deg) % 360.0
    elif angle_kind == "Истинный азимут (°)":
        az_true = angle_value % 360.0
    else:
        az_true = (angle_value + gamma) % 360.0

    lon_new, lat_new, _ = GEOD.fwd(lon0, lat0, az_true, distance_m)
    lat_new, lon_new = round(float(lat_new), 6), round(float(lon_new), 6)
    x_new, y_new = wgs_to_sk(lat_new, lon_new, zone)
    return lat_new, lon_new, x_new, y_new


# =============================================================================
# ШАГ 5. МУЛЬТИСЛОЙНАЯ ТОПОКАРТА И КИЛОМЕТРОВАЯ СЕТКА СК-42 (PYDECK)
# =============================================================================

def flatten_route_coords(legs: list[dict[str, Any]]) -> tuple[list[tuple[float, float]], list[float]]:
    """Объединяет треки всех плеч в единую линию и возвращает накопленный километраж КП (м)."""
    all_coords: list[tuple[float, float]] = []
    cp_cum_m: list[float] = [0.0]
    cum = 0.0
    for leg in legs:
        pts = leg["coords"]
        if not pts:
            cp_cum_m.append(cum)
            continue
        start_i = 1 if all_coords and all_coords[-1] == pts[0] else 0
        for p in pts[start_i:]:
            if all_coords:
                cum += haversine_m(all_coords[-1][0], all_coords[-1][1], p[0], p[1])
            all_coords.append(p)
        cp_cum_m.append(cum)
    return all_coords, cp_cum_m


def generate_sk42_grid(
    coords_latlon: list[tuple[float, float]],
    zone: int,
    margin_m: int = 2000,
) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    """Генерирует настоящую 1-км сетку Гаусса — Крюгера (СК-42) и двузначные подписи Генштаба."""
    if not coords_latlon:
        return [], []

    sk_pts = [wgs_to_sk(lat, lon, zone) for lat, lon in coords_latlon]
    min_x = ((min(p[0] for p in sk_pts) - margin_m) // 1000) * 1000
    max_x = ((max(p[0] for p in sk_pts) + margin_m) // 1000 + 1) * 1000
    min_y = ((min(p[1] for p in sk_pts) - margin_m) // 1000) * 1000
    max_y = ((max(p[1] for p in sk_pts) + margin_m) // 1000 + 1) * 1000

    span = max(max_x - min_x, max_y - min_y)
    step = 1000 if span <= 45_000 else (2000 if span <= 90_000 else 5000)

    lines_data: list[dict[str, Any]] = []
    labels_data: list[dict[str, Any]] = []
    xs = list(range(min_x, max_x + 1, step))
    ys = list(range(min_y, max_y + 1, step))

    y_samples = np.linspace(min_y, max_y, min(12, max(2, len(ys))))
    for x_val in xs:
        path = []
        for y_s in y_samples:
            lat, lon = sk_to_wgs(x_val, float(y_s), zone)
            path.append([lon, lat])
        label_2d = f"{(x_val // 1000) % 100:02d}"
        lines_data.append(
            {"path": path, "name": f"X={x_val // 1000}", "info": f"Горизонталь СК-42 (Зона {zone}): X={x_val}"}
        )
        labels_data.append(
            {"position": path[0], "label": label_2d, "name": f"X={x_val // 1000}", "info": f"X={x_val}"}
        )

    x_samples = np.linspace(min_x, max_x, min(12, max(2, len(xs))))
    for y_val in ys:
        path = []
        for x_s in x_samples:
            lat, lon = sk_to_wgs(float(x_s), y_val, zone)
            path.append([lon, lat])
        label_2d = f"{(y_val // 1000) % 100:02d}"
        lines_data.append(
            {"path": path, "name": f"Y={y_val // 1000}", "info": f"Вертикаль СК-42 (Зона {zone}): Y={y_val}"}
        )
        labels_data.append(
            {"position": path[0], "label": label_2d, "name": f"Y={y_val // 1000}", "info": f"Y={y_val}"}
        )

    return lines_data, labels_data


def generate_km_posts(coords_latlon: list[tuple[float, float]]) -> list[dict[str, Any]]:
    """Расставляет километровые столбики вдоль трека (1 км, 2 км, ...)."""
    if len(coords_latlon) < 2:
        return []
    cum = [0.0]
    for a, b in zip(coords_latlon, coords_latlon[1:]):
        cum.append(cum[-1] + haversine_m(a[0], a[1], b[0], b[1]))
    total = cum[-1]
    posts = []
    km = 1
    while km * 1000.0 < total:
        target = km * 1000.0
        idx = max(0, min(len(coords_latlon) - 2, bisect.bisect_right(cum, target) - 1))
        seg_len = cum[idx + 1] - cum[idx]
        t = (target - cum[idx]) / seg_len if seg_len > 0 else 0.0
        lat = coords_latlon[idx][0] + t * (coords_latlon[idx + 1][0] - coords_latlon[idx][0])
        lon = coords_latlon[idx][1] + t * (coords_latlon[idx + 1][1] - coords_latlon[idx][1])
        posts.append(
            {
                "position": [lon, lat],
                "label": f"{km} км",
                "name": f"Отметка {km} км",
                "info": f"{lat:.5f}, {lon:.5f}",
            }
        )
        km += 1
    return posts


def auto_view_for_coords(coords: list[tuple[float, float]]) -> tuple[float, float, float]:
    """Вычисляет центр и оптимальный зум по набору координат."""
    if not coords:
        return 55.348, 30.180, 11.5
    lats = [c[0] for c in coords]
    lons = [c[1] for c in coords]
    clat = (min(lats) + max(lats)) / 2.0
    clon = (min(lons) + max(lons)) / 2.0
    span = max(max(lats) - min(lats), (max(lons) - min(lons)) * math.cos(math.radians(clat)))
    if span < 0.01:
        z = 14.0
    elif span < 0.03:
        z = 13.0
    elif span < 0.08:
        z = 12.0
    elif span < 0.16:
        z = 11.0
    elif span < 0.35:
        z = 10.0
    else:
        z = 9.0
    return clat, clon, z


def _latlon_to_tile(lat: float, lon: float, z: int) -> tuple[int, int]:
    """Перевод WGS-84 (lat, lon) в индексы XYZ-тайла (x, y) на масштабе z."""
    lat_c = max(-85.05112878, min(85.05112878, lat))
    n = 2 ** z
    x = int((lon + 180.0) / 360.0 * n)
    y = int((1.0 - math.asinh(math.tan(math.radians(lat_c))) / math.pi) / 2.0 * n)
    return max(0, min(n - 1, x)), max(0, min(n - 1, y))


def _tile_to_latlon(x: int, y: int, z: int) -> tuple[float, float]:
    """Перевод северо-западного угла XYZ-тайла (x, y) обратно в WGS-84 (lat, lon)."""
    n = 2 ** z
    lon = x / n * 360.0 - 180.0
    lat = math.degrees(math.atan(math.sinh(math.pi * (1.0 - 2.0 * y / n))))
    return lat, lon


def _download_single_tile(url: str) -> bytes | None:
    """Загружает один растровый тайл с коротким таймаутом."""
    try:
        r = requests.get(url, headers=HTTP_HEADERS, timeout=2.5)
        if r.ok and r.headers.get("Content-Type", "").lower().startswith("image/"):
            return r.content
    except Exception:
        pass
    return None


@st.cache_data(ttl=3600, max_entries=24, show_spinner=False)
def fetch_basemap_mosaic(
    layer_name: str,
    z: int,
    x_min: int,
    y_min: int,
    x_max: int,
    y_max: int,
) -> tuple[str | None, list[float]]:
    """Склеивает растровую подложку (OSM / Esri / OpenTopoMap) в JPEG data-URI для BitmapLayer."""
    cfg = MAP_LAYERS.get(layer_name)
    if not cfg or not cfg.get("tiles"):
        return None, [0.0, 0.0, 0.0, 0.0]

    templates = cfg["tiles"]
    cols = x_max - x_min + 1
    rows = y_max - y_min + 1

    # Точные границы Web Mercator для бесшовного наложения в deck.gl BitmapLayer
    north, west = _tile_to_latlon(x_min, y_min, z)
    south, east = _tile_to_latlon(x_max + 1, y_max + 1, z)
    bounds = [west, south, east, north]

    # Быстрая проверка одного центрального тайла — чтобы не висеть на недоступном сервере
    probe_x = (x_min + x_max) // 2
    probe_y = (y_min + y_max) // 2
    probe_url = (
        templates[0]
        .replace("{z}", str(z))
        .replace("{x}", str(probe_x))
        .replace("{y}", str(probe_y))
    )
    probe_raw = _download_single_tile(probe_url)
    if probe_raw is None:
        return None, bounds

    tasks: list[tuple[int, int, str]] = []
    idx = 0
    for tx in range(x_min, x_max + 1):
        for ty in range(y_min, y_max + 1):
            if tx == probe_x and ty == probe_y:
                continue
            tpl = templates[idx % len(templates)]
            url = tpl.replace("{z}", str(z)).replace("{x}", str(tx)).replace("{y}", str(ty))
            tasks.append((tx - x_min, ty - y_min, url))
            idx += 1

    canvas = Image.new("RGB", (cols * 256, rows * 256), (235, 240, 238))
    ok_count = 0

    try:
        with Image.open(io.BytesIO(probe_raw)) as tile_im:
            canvas.paste(tile_im.convert("RGB"), ((probe_x - x_min) * 256, (probe_y - y_min) * 256))
            ok_count += 1
    except Exception:
        return None, bounds

    with concurrent.futures.ThreadPoolExecutor(max_workers=6) as pool:
        fut_map = {pool.submit(_download_single_tile, url): (cx, cy) for cx, cy, url in tasks}
        for fut in concurrent.futures.as_completed(fut_map):
            cx, cy = fut_map[fut]
            raw = fut.result()
            if raw:
                try:
                    with Image.open(io.BytesIO(raw)) as tile_im:
                        canvas.paste(tile_im.convert("RGB"), (cx * 256, cy * 256))
                        ok_count += 1
                except Exception:
                    pass

    total_tiles = len(tasks) + 1
    if ok_count == 0 or ok_count < total_tiles * 0.25:
        return None, bounds

    buf = io.BytesIO()
    canvas.save(buf, format="JPEG", quality=85, optimize=True)
    b64 = base64.b64encode(buf.getvalue()).decode("ascii")
    return f"data:image/jpeg;base64,{b64}", bounds


def build_raster_basemap_layer(
    layer_name: str,
    ref_coords: list[tuple[float, float]],
    center_lat: float,
    center_lon: float,
    zoom: float,
) -> pdk.Layer | None:
    """Формирует растровый слой подложки (OSM / Esri / OpenTopoMap); для Carto Вектор возвращает None."""
    cfg = MAP_LAYERS.get(layer_name)
    if not cfg or not cfg.get("tiles"):
        return None
    if ref_coords:
        lats = [c[0] for c in ref_coords]
        lons = [c[1] for c in ref_coords]
        pad_lat = max(0.025, (max(lats) - min(lats)) * 0.30)
        pad_lon = max(0.04, (max(lons) - min(lons)) * 0.30)
        south, north = min(lats) - pad_lat, max(lats) + pad_lat
        west, east = min(lons) - pad_lon, max(lons) + pad_lon
    else:
        south, north = center_lat - 0.05, center_lat + 0.05
        west, east = center_lon - 0.08, center_lon + 0.08

    max_z = min(14, int(MAP_LAYERS[layer_name]["maxzoom"]))
    chosen_z = max_z
    x_min = y_min = x_max = y_max = 0

    for z in range(max_z, 8, -1):
        x0, y0 = _latlon_to_tile(north, west, z)
        x1, y1 = _latlon_to_tile(south, east, z)
        x_lo, x_hi = min(x0, x1), max(x0, x1)
        y_lo, y_hi = min(y0, y1), max(y0, y1)
        if (x_hi - x_lo + 1) * (y_hi - y_lo + 1) <= 36:
            chosen_z = z
            x_min, x_max, y_min, y_max = x_lo, x_hi, y_lo, y_hi
            break
    else:
        chosen_z = 9
        x0, y0 = _latlon_to_tile(north, west, chosen_z)
        x1, y1 = _latlon_to_tile(south, east, chosen_z)
        x_min, x_max = min(x0, x1), max(x0, x1)
        y_min, y_max = min(y0, y1), max(y0, y1)

    data_uri, bounds = fetch_basemap_mosaic(layer_name, chosen_z, x_min, y_min, x_max, y_max)
    if not data_uri:
        return None

    return pdk.Layer(
        "BitmapLayer",
        id=f"raster-basemap-{layer_name}",
        image=PdkString(data_uri),
        bounds=bounds,
        pickable=False,
    )


def build_pydeck_map(
    waypoints_df: pd.DataFrame,
    legs: list[dict[str, Any]],
    water_polys: list[Polygon],
    swamp_polys: list[Polygon],
    layer_name: str,
    show_sk42_grid: bool,
    show_km_posts: bool,
    zone: int,
    center_lat: float,
    center_lon: float,
    zoom: float,
) -> pdk.Deck:
    """Собирает мультислойную тактическую карту PyDeck с сеткой СК-42 и цветной ниткой."""
    layers: list[pdk.Layer] = []

    all_route_coords, _ = flatten_route_coords(legs)
    ref_coords = all_route_coords or [
        (float(r["lat"]), float(r["lon"])) for _, r in waypoints_df.iterrows()
    ]

    # 0. Растровая подложка (OpenTopoMap / OSM Standard / Esri World Imagery) через BitmapLayer
    basemap_layer = build_raster_basemap_layer(layer_name, ref_coords, center_lat, center_lon, zoom)
    if basemap_layer is not None:
        layers.append(basemap_layer)

    # 1. Болота и открытая вода (Overpass)
    if swamp_polys:
        swamp_data = [
            {
                "polygon": [[float(x), float(y)] for x, y in p.exterior.coords],
                "name": "Болото / заболоченность",
                "info": "OSM natural=wetland",
            }
            for p in swamp_polys
            if not p.is_empty and len(p.exterior.coords) >= 4
        ]
        if swamp_data:
            layers.append(
                pdk.Layer(
                    "PolygonLayer",
                    data=swamp_data,
                    get_polygon="polygon",
                    get_fill_color=[20, 184, 166, 65],
                    get_line_color=[15, 118, 110, 140],
                    line_width_min_pixels=1,
                    pickable=True,
                )
            )

    if water_polys:
        water_data = [
            {
                "polygon": [[float(x), float(y)] for x, y in p.exterior.coords],
                "name": "Открытая вода / озеро",
                "info": "OSM natural=water / riverbank",
            }
            for p in water_polys
            if not p.is_empty and len(p.exterior.coords) >= 4
        ]
        if water_data:
            layers.append(
                pdk.Layer(
                    "PolygonLayer",
                    data=water_data,
                    get_polygon="polygon",
                    get_fill_color=[59, 130, 246, 95],
                    get_line_color=[29, 78, 216, 180],
                    line_width_min_pixels=1,
                    pickable=True,
                )
            )

    # 2. Километровая сетка СК-42 (1 км)
    if show_sk42_grid and ref_coords:
        grid_lines, grid_labels = generate_sk42_grid(ref_coords, zone)
        if grid_lines:
            layers.append(
                pdk.Layer(
                    "PathLayer",
                    data=grid_lines,
                    get_path="path",
                    get_color=[30, 41, 59, 135],
                    width_scale=1,
                    width_min_pixels=1,
                    get_width=1,
                    pickable=False,
                )
            )
        if grid_labels:
            layers.append(
                pdk.Layer(
                    "TextLayer",
                    data=grid_labels,
                    get_position="position",
                    get_text="label",
                    get_color=[15, 23, 42, 230],
                    get_background_color=[255, 255, 255, 195],
                    background=True,
                    background_padding=[2, 1],
                    get_size=12,
                    character_set=PdkString("auto"),
                    pickable=False,
                )
            )

    # 3. Нитка маршрута (4 тактических цвета)
    color_map = {
        "trail": COLOR_TRAIL,
        "polygon": COLOR_POLYGON,
        "forest": COLOR_FOREST,
        "water_danger": COLOR_WATER_DANGER,
    }
    path_records = []
    for leg in legs:
        for sub in leg["subsegments"]:
            coords = sub["coords"]
            if len(coords) < 2:
                continue
            path_records.append(
                {
                    "path": [[lon, lat] for lat, lon in coords],
                    "color": color_map.get(sub["kind"], COLOR_FOREST),
                    "name": f"Этап {leg['leg_idx'] + 1}: {leg['from_name']} → {leg['to_name']}",
                    "info": (
                        f"{leg['surface_type']} · {leg['real_m'] / 1000.0:.2f} км · "
                        f"Аз.м {leg['mag_az']:.1f}° (ДУ {leg['dir_mils']}) · {leg['status_note']}"
                    ),
                }
            )

    if path_records:
        layers.append(
            pdk.Layer(
                "PathLayer",
                data=path_records,
                get_path="path",
                get_color=[15, 23, 42, 210],
                width_min_pixels=7,
                get_width=7,
                cap_rounded=True,
                joint_rounded=True,
                pickable=False,
            )
        )
        layers.append(
            pdk.Layer(
                "PathLayer",
                data=path_records,
                get_path="path",
                get_color="color",
                width_min_pixels=4,
                get_width=4,
                cap_rounded=True,
                joint_rounded=True,
                pickable=True,
            )
        )

    # 4. Километровые столбики вдоль трека
    if show_km_posts and all_route_coords:
        km_posts = generate_km_posts(all_route_coords)
        if km_posts:
            layers.append(
                pdk.Layer(
                    "ScatterplotLayer",
                    data=km_posts,
                    get_position="position",
                    get_fill_color=[15, 23, 42, 230],
                    get_line_color=[255, 255, 255, 240],
                    stroked=True,
                    line_width_min_pixels=1.5,
                    radius_min_pixels=4,
                    radius_max_pixels=6,
                    pickable=True,
                )
            )
            layers.append(
                pdk.Layer(
                    "TextLayer",
                    data=km_posts,
                    get_position="position",
                    get_text="label",
                    get_color=[255, 255, 255, 245],
                    get_background_color=[15, 23, 42, 200],
                    background=True,
                    background_padding=[3, 1],
                    get_size=11,
                    get_pixel_offset=[0, -14],
                    character_set=PdkString("auto"),
                    pickable=False,
                )
            )

    # 5. Контрольные точки (КП)
    wp_records = []
    n_total = len(waypoints_df)
    for i, (_, row) in enumerate(waypoints_df.iterrows()):
        active = bool(row["Активна"])
        sq = sk42_square_and_snail(int(row["X_SK42"]), int(row["Y_SK42"]))
        if not active:
            fill = [148, 163, 184, 200]
        elif i == 0:
            fill = [34, 197, 94, 245]
        elif i == n_total - 1:
            fill = [239, 68, 68, 245]
        else:
            fill = [37, 99, 235, 245]
        wp_records.append(
            {
                "position": [float(row["lon"]), float(row["lat"])],
                "fill": fill,
                "label": f"{int(row['№'])}. {row['Имя']}",
                "name": f"КП {int(row['№'])}: {row['Имя']}",
                "info": (
                    f"{sq} · X={int(row['X_SK42'])}, Y={int(row['Y_SK42'])} · "
                    f"WGS: {float(row['lat']):.5f}, {float(row['lon']):.5f}"
                    + ("" if active else " [ОТКЛЮЧЕНА]")
                ),
            }
        )

    if wp_records:
        layers.append(
            pdk.Layer(
                "ScatterplotLayer",
                data=wp_records,
                get_position="position",
                get_fill_color="fill",
                get_line_color=[255, 255, 255, 255],
                stroked=True,
                line_width_min_pixels=2.5,
                radius_min_pixels=7,
                radius_max_pixels=11,
                pickable=True,
            )
        )
        layers.append(
            pdk.Layer(
                "TextLayer",
                data=wp_records,
                get_position="position",
                get_text="label",
                get_color=[15, 23, 42, 255],
                get_background_color=[255, 255, 255, 225],
                background=True,
                background_padding=[4, 2],
                get_size=12,
                get_pixel_offset=[0, -18],
                character_set=PdkString("auto"),
                pickable=False,
            )
        )

    # 6. Прицел центра карты
    cx, cy = wgs_to_sk(center_lat, center_lon, zone)
    crosshair_data = [
        {
            "position": [center_lon, center_lat],
            "label": "⊕",
            "name": "Прицел центра карты",
            "info": f"{sk42_square_and_snail(cx, cy)} · X={cx}, Y={cy} · {center_lat:.5f}, {center_lon:.5f}",
        }
    ]
    layers.append(
        pdk.Layer(
            "TextLayer",
            data=crosshair_data,
            get_position="position",
            get_text="label",
            get_color=[220, 38, 38, 220],
            get_size=22,
            character_set=PdkString("auto"),
            pickable=True,
        )
    )

    return pdk.Deck(
        layers=layers,
        initial_view_state=pdk.ViewState(
            latitude=center_lat,
            longitude=center_lon,
            zoom=zoom,
            pitch=0,
            bearing=0,
        ),
        map_provider="carto",
        map_style="road",
        height=520,
        tooltip={
            "html": "<b>{name}</b><br/>{info}",
            "style": {
                "backgroundColor": "#0f172a",
                "color": "#f8fafc",
                "fontSize": "12px",
                "borderRadius": "6px",
            },
        },
    )


# =============================================================================
# ШАГ 6. РЕЛЬЕФ ВЫСОТ (OPEN-METEO), ФОРМУЛА НЕЙСМИТА И КАРТОЧКА КОМАНДИРА
# =============================================================================

def sample_polyline(
    coords: list[tuple[float, float]],
    max_samples: int = 80,
) -> tuple[list[tuple[float, float]], list[float]]:
    """Равномерно сэмплирует до 80 точек вдоль маршрута с дистанцией от старта (м)."""
    if len(coords) < 2:
        return coords, [0.0] * len(coords)
    cum = [0.0]
    for a, b in zip(coords, coords[1:]):
        cum.append(cum[-1] + haversine_m(a[0], a[1], b[0], b[1]))
    total = cum[-1]
    if total <= 0:
        return [coords[0]], [0.0]

    n = min(max_samples, max(2, len(coords)))
    targets = np.linspace(0.0, total, n)
    sampled_pts: list[tuple[float, float]] = []
    sampled_dists: list[float] = []
    for d in targets:
        idx = max(0, min(len(coords) - 2, bisect.bisect_right(cum, d) - 1))
        seg_len = cum[idx + 1] - cum[idx]
        t = (d - cum[idx]) / seg_len if seg_len > 0 else 0.0
        lat = coords[idx][0] + t * (coords[idx + 1][0] - coords[idx][0])
        lon = coords[idx][1] + t * (coords[idx + 1][1] - coords[idx][1])
        sampled_pts.append((round(lat, 5), round(lon, 5)))
        sampled_dists.append(float(d))
    return sampled_pts, sampled_dists


@st.cache_data(ttl=3600, show_spinner=False)
def fetch_elevations_open_meteo(
    coords_tuple: tuple[tuple[float, float], ...],
) -> tuple[list[float] | None, str]:
    """Пакетный запрос высот через бесплатный Open-Meteo API (кэш + таймаут 3 сек)."""
    if not coords_tuple:
        return None, "Нет координат"
    lats = ",".join(f"{p[0]:.5f}" for p in coords_tuple)
    lons = ",".join(f"{p[1]:.5f}" for p in coords_tuple)
    try:
        resp = requests.get(
            OPEN_METEO_ELEV_URL,
            params={"latitude": lats, "longitude": lons},
            headers=HTTP_HEADERS,
            timeout=3.0,
        )
        if not resp.ok:
            return None, f"Open-Meteo HTTP {resp.status_code}"
        elevs = resp.json().get("elevation")
        if isinstance(elevs, list) and len(elevs) == len(coords_tuple):
            cleaned = [
                float(e) if e is not None and math.isfinite(float(e)) else 0.0
                for e in elevs
            ]
            return cleaned, "ok"
        return None, "Некорректный формат ответа Open-Meteo"
    except Exception as exc:
        return None, f"Рельеф недоступен: {str(exc)[:100]}"


def compute_ascent_descent(elevs: list[float], deadband_m: float = 1.5) -> tuple[float, float]:
    """Считает суммарный набор (+Ascent м) и сброс (-Descent м) высоты."""
    if len(elevs) < 2:
        return 0.0, 0.0
    ascent, descent = 0.0, 0.0
    ref = elevs[0]
    for e in elevs[1:]:
        diff = e - ref
        if abs(diff) >= deadband_m:
            if diff > 0:
                ascent += diff
            else:
                descent += -diff
            ref = e
    return round(ascent, 1), round(descent, 1)


def calc_pairs_of_steps(
    dist_m: float,
    height_cm: int,
    is_offroad: bool,
    ascent_m: float,
) -> int:
    """Расчет пар шагов (ПШ) по росту бойца с учетом укорочения шага в лесу и на подъеме."""
    base_single_step_m = (height_cm / 4.0 + 37.0) / 100.0
    pair_step_m = 2.0 * base_single_step_m
    if is_offroad:
        pair_step_m *= 0.86
    if dist_m > 0 and ascent_m > 0:
        grade_pct = (ascent_m / dist_m) * 100.0
        pair_step_m *= max(0.70, 1.0 - 0.025 * grade_pct)
    return int(round(dist_m / max(0.8, pair_step_m)))


def build_commander_card(
    legs: list[dict[str, Any]],
    elev_df: pd.DataFrame | None,
    cp_cum_m: list[float],
    trail_speed_kmh: float,
    forest_speed_kmh: float,
    pack_weight_kg: float,
    height_cm: int,
    is_night: bool,
    start_clock: time,
    auto_halts: bool,
) -> tuple[pd.DataFrame, dict[str, Any]]:
    """Формирует Азимутальную карточку командира и расчет времени по формуле Нейсмита."""
    load_factor = 1.0 + max(0.0, pack_weight_kg - 10.0) * 0.012
    night_factor = 1.3 if is_night else 1.0

    rows = []
    start_dt = datetime.combine(datetime.today(), start_clock)
    cum_walk_min, cum_total_min = 0.0, 0.0
    halts_taken = 0
    total_bird_m, total_real_m, total_ps = 0.0, 0.0, 0
    total_ascent, total_descent = 0.0, 0.0

    for i, leg in enumerate(legs):
        is_offroad = leg["surface_kind"] in ("forest", "water_danger")
        speed_kmh = forest_speed_kmh if is_offroad else trail_speed_kmh
        real_m, bird_m = float(leg["real_m"]), float(leg["bird_m"])

        leg_asc, leg_desc = 0.0, 0.0
        if elev_df is not None and not elev_df.empty and len(cp_cum_m) > i + 1:
            d0, d1 = cp_cum_m[i], cp_cum_m[i + 1]
            sub = elev_df[(elev_df["dist_m"] >= d0 - 1.0) & (elev_df["dist_m"] <= d1 + 1.0)]
            if len(sub) >= 2:
                leg_asc, leg_desc = compute_ascent_descent(sub["elev_m"].tolist())

        # Формула Нейсмита: горизонтальный ход + 10 мин на 100 м подъема
        horiz_min = (real_m / 1000.0) / max(0.5, speed_kmh) * 60.0
        climb_min = (leg_asc / 100.0) * 10.0
        leg_walk_min = (horiz_min + climb_min) * load_factor * night_factor

        cum_walk_min += leg_walk_min
        new_halts = int(cum_walk_min // 50.0) if auto_halts else 0
        leg_halt_min = (new_halts - halts_taken) * 10.0
        halts_taken = new_halts

        leg_total_min = leg_walk_min + leg_halt_min
        cum_total_min += leg_total_min
        eta_dt = start_dt + timedelta(minutes=cum_total_min)

        ps = calc_pairs_of_steps(real_m, height_cm, is_offroad, leg_asc)
        total_bird_m += bird_m
        total_real_m += real_m
        total_ps += ps
        total_ascent += leg_asc
        total_descent += leg_desc

        hh, mm = divmod(int(round(leg_total_min)), 60)
        time_str = f"{hh}ч {mm:02d}м" if hh > 0 else f"{mm} мин"

        rows.append(
            {
                "№": i + 1,
                "Этап": f"{leg['from_name']} → {leg['to_name']}",
                "Магнитный азимут (°)": f"{leg['mag_az']:.1f}°",
                "ДУ (тыс.)": leg["dir_mils"],
                "Истинный азимут (°)": f"{leg['true_az']:.1f}°",
                "По птичке (м)": int(round(bird_m)),
                "Реальный ход (м)": int(round(real_m)),
                "Пары шагов (ПШ)": ps,
                "Набор/Сброс (м)": f"+{int(round(leg_asc))} / -{int(round(leg_desc))}",
                "Время этапа": time_str,
                "ETA": eta_dt.strftime("%H:%M"),
                "Покрытие": leg["surface_type"],
                "Примечание": leg["status_note"],
            }
        )

    return pd.DataFrame(rows), {
        "total_bird_km": total_bird_m / 1000.0,
        "total_real_km": total_real_m / 1000.0,
        "total_ps": total_ps,
        "total_ascent": total_ascent,
        "total_descent": total_descent,
        "total_min": cum_total_min,
        "halts_count": halts_taken,
        "eta_final": (start_dt + timedelta(minutes=cum_total_min)).strftime("%H:%M"),
    }


def format_commander_cheatsheet_txt(
    card_df: pd.DataFrame,
    active_df: pd.DataFrame,
    summary: dict[str, Any],
    zone: int,
    mag_decl: float,
    mode: str,
) -> str:
    """Компактная текстовая шпаргалка командира для печати или телефона."""
    lines = [
        "==============================================================",
        "           АЗИМУТАЛЬНАЯ КАРТОЧКА КОМАНДИРА (PATHFINDER)       ",
        "==============================================================",
        f"Режим: {mode}",
        f"Зона СК-42: {zone} | Магнитное склонение: {mag_decl:+.1f}°",
        f"Дистанция: {summary['total_real_km']:.2f} км (птичка {summary['total_bird_km']:.2f} км)",
        f"Рельеф: +{int(round(summary['total_ascent']))} м / -{int(round(summary['total_descent']))} м | ПШ: {summary['total_ps']}",
        f"Время марша: {int(summary['total_min'] // 60)}ч {int(round(summary['total_min'] % 60)):02d}м (привалов: {summary['halts_count']}) | Финиш ETA: {summary['eta_final']}",
        "",
        "--- КОНТРОЛЬНЫЕ ТОЧКИ (СК-42) ---",
    ]
    for _, row in active_df.iterrows():
        sq = sk42_square_and_snail(int(row["X_SK42"]), int(row["Y_SK42"]))
        lines.append(
            f"  #{int(row['№']):02d} {row['Имя']:<22} | X={int(row['X_SK42'])} Y={int(row['Y_SK42'])} | {sq}"
        )

    lines.append("")
    lines.append("--- ЭТАПЫ ДВИЖЕНИЯ ---")
    for _, r in card_df.iterrows():
        lines.append(
            f"{int(r['№']):02d}. {r['Этап']} | Аз.м {r['Магнитный азимут (°)']} | ДУ {r['ДУ (тыс.)']} | "
            f"Ход {r['Реальный ход (м)']}м (пт.{r['По птичке (м)']}м) | {r['Пары шагов (ПШ)']} ПШ | "
            f"{r['Набор/Сброс (м)']}м | {r['Время этапа']} (ETA {r['ETA']}) | {r['Покрытие']}"
        )
    return "\n".join(lines) + "\n"


def build_elevation_chart(elev_df: pd.DataFrame, cp_markers_df: pd.DataFrame) -> alt.Chart:
    """Интерактивный график профиля высот Altair с отметками КП."""
    base = alt.Chart(elev_df).encode(
        x=alt.X("dist_km:Q", title="Дистанция маршрута (км)"),
        y=alt.Y("elev_m:Q", title="Высота над ур. моря (м)", scale=alt.Scale(zero=False)),
    )
    area = base.mark_area(
        line={"color": "#10b981", "strokeWidth": 2.5},
        color=alt.Gradient(
            gradient="linear",
            stops=[
                alt.GradientStop(color="rgba(16, 185, 129, 0.45)", offset=0),
                alt.GradientStop(color="rgba(16, 185, 129, 0.04)", offset=1),
            ],
            x1=1, x2=1, y1=1, y2=0,
        ),
    ).encode(
        tooltip=[
            alt.Tooltip("dist_km:Q", title="Км", format=".2f"),
            alt.Tooltip("elev_m:Q", title="Высота (м)", format=".1f"),
        ]
    )
    if cp_markers_df.empty:
        return area.properties(height=280).interactive()

    rules = alt.Chart(cp_markers_df).mark_rule(color="#64748b", strokeDash=[4, 4]).encode(x="dist_km:Q")
    labels = (
        alt.Chart(cp_markers_df)
        .mark_text(align="left", dx=5, dy=-9, color="#0f172a", fontWeight="bold", fontSize=11)
        .encode(x="dist_km:Q", y="elev_m:Q", text="label:N")
    )
    pts = (
        alt.Chart(cp_markers_df)
        .mark_circle(size=55, color="#f97316")
        .encode(
            x="dist_km:Q",
            y="elev_m:Q",
            tooltip=[
                alt.Tooltip("label:N", title="Точка"),
                alt.Tooltip("dist_km:Q", title="Км", format=".2f"),
                alt.Tooltip("elev_m:Q", title="Высота (м)", format=".1f"),
            ],
        )
    )
    return (area + rules + pts + labels).properties(height=290).interactive()


# =============================================================================
# ШАГ 7. ДВУСТОРОННИЙ GPX ДЛЯ ALPINEQUEST И АВТО-ГЕНЕРАТОР МАРША 30 КМ
# =============================================================================

def export_gpx_alpinequest(
    active_df: pd.DataFrame,
    legs: list[dict[str, Any]],
    card_df: pd.DataFrame,
    elev_df: pd.DataFrame | None,
    zone: int,
    mode: str,
) -> bytes:
    """Экспорт GPX 1.1: полный GPXTrack + GPXWaypoint всех КП (с квадратом СК-42 и Аз.м)."""
    gpx = gpxpy.gpx.GPX()
    gpx.creator = "Pathfinder Tactical"
    gpx.name = f"Pathfinder — Марш ({mode})"
    gpx.description = f"Сгенерировано Pathfinder Tactical | Зона СК-42: {zone}"

    track = gpxpy.gpx.GPXTrack(name="Основной тактический трек")
    all_coords, _ = flatten_route_coords(legs)

    elev_dists = elev_df["dist_m"].tolist() if (elev_df is not None and not elev_df.empty) else []
    elev_vals = elev_df["elev_m"].tolist() if (elev_df is not None and not elev_df.empty) else []

    seg = gpxpy.gpx.GPXTrackSegment()
    cum = 0.0
    for idx, (lat, lon) in enumerate(all_coords):
        if idx > 0:
            cum += haversine_m(all_coords[idx - 1][0], all_coords[idx - 1][1], lat, lon)
        ele = float(np.interp(cum, elev_dists, elev_vals)) if elev_dists else None
        seg.points.append(gpxpy.gpx.GPXTrackPoint(lat, lon, elevation=ele))
    track.segments.append(seg)
    gpx.tracks.append(track)

    active_rows = active_df.to_dict(orient="records")
    for i, row in enumerate(active_rows):
        sq = sk42_square_and_snail(int(row["X_SK42"]), int(row["Y_SK42"]))
        if i < len(legs):
            next_leg = legs[i]
            wp_name = f"{row['Имя']} [{sq} | Аз.м {next_leg['mag_az']:.0f}°]"
            desc = (
                f"СК-42 (Зона {zone}): X={int(row['X_SK42'])}, Y={int(row['Y_SK42'])} ({sq}). "
                f"Далее на {next_leg['to_name']}: Аз.м {next_leg['mag_az']:.1f}°, "
                f"ДУ {next_leg['dir_mils']}, ход {int(round(next_leg['real_m']))} м "
                f"(птичка {int(round(next_leg['bird_m']))} м), покрытие: {next_leg['surface_type']}."
            )
        else:
            wp_name = f"{row['Имя']} [{sq} | ФИНИШ]"
            desc = f"Финиш. СК-42 (Зона {zone}): X={int(row['X_SK42'])}, Y={int(row['Y_SK42'])} ({sq})."

        if not card_df.empty and i < len(card_df):
            desc += f" ПШ: {card_df.iloc[i]['Пары шагов (ПШ)']}, ETA: {card_df.iloc[i]['ETA']}."

        gpx.waypoints.append(
            gpxpy.gpx.GPXWaypoint(
                latitude=float(row["lat"]),
                longitude=float(row["lon"]),
                name=wp_name,
                description=desc,
                symbol="Flag",
            )
        )

    return gpx.to_xml(version="1.1").encode("utf-8")


def import_gpx_to_waypoints(file_bytes: bytes, zone: int) -> pd.DataFrame:
    """Импорт путевых точек (или маршрута/трека) из .gpx сразу в таблицу СК-42."""
    gpx = gpxpy.parse(file_bytes.decode("utf-8", errors="replace"))
    extracted: list[tuple[str, float, float]] = []

    if gpx.waypoints:
        for i, wp in enumerate(gpx.waypoints, start=1):
            extracted.append(((wp.name or f"КП {i}").strip(), float(wp.latitude), float(wp.longitude)))
    elif gpx.routes:
        for i, pt in enumerate(gpx.routes[0].points, start=1):
            extracted.append(((pt.name or f"КП {i}").strip(), float(pt.latitude), float(pt.longitude)))
    elif gpx.tracks:
        pts = [p for seg in gpx.tracks[0].segments for p in seg.points]
        if pts:
            step = max(1, len(pts) // 10)
            chosen = pts[::step]
            if chosen[-1] != pts[-1]:
                chosen.append(pts[-1])
            for i, pt in enumerate(chosen, start=1):
                label = "Старт" if i == 1 else "Финиш" if i == len(chosen) else f"КП {i - 1}"
                extracted.append((label, float(pt.latitude), float(pt.longitude)))

    if not extracted:
        raise ValueError("В файле GPX не найдено путевых точек, маршрутов или треков.")

    return build_waypoints_df([(n, lat, lon, SEG_OVERRIDE_AUTO) for n, lat, lon in extracted], zone)


def generate_training_march(
    start_lat: float,
    start_lon: float,
    finish_lat: float,
    finish_lon: float,
    target_km: float,
    n_points: int,
    zone: int,
    seed: int = 42,
) -> tuple[pd.DataFrame, str]:
    """Генератор тренировочного марша: 6–8 сухих КП зигзагом в пределах ±10% от target_km."""
    rng = np.random.default_rng(seed)
    n_points = max(6, min(8, int(n_points)))
    target_m = target_km * 1000.0

    mid_lat = (start_lat + finish_lat) / 2.0
    mid_lon = (start_lon + finish_lon) / 2.0
    radius_deg = max(0.06, (target_km / 2.5) / 111.0)
    waters, swamps, online, _ = load_water_swamp_polys(
        [
            (mid_lat - radius_deg, mid_lon - radius_deg * 1.4),
            (mid_lat + radius_deg, mid_lon + radius_deg * 1.4),
        ],
        pad_deg=0.01,
    )
    hazards = waters + swamps

    az_ab, _, direct_m = GEOD.inv(start_lon, start_lat, finish_lon, finish_lat)
    is_loop = direct_m < 500.0

    def nudge_dry(lat: float, lon: float) -> tuple[float, float]:
        if not hazards:
            return round(lat, 6), round(lon, 6)
        pt = Point(lon, lat)
        for poly in hazards:
            if poly.contains(pt):
                lat_d, lon_d, _ = shift_point_to_dry_land(lat, lon, [poly], buffer_deg=0.0005)
                return lat_d, lon_d
        return round(lat, 6), round(lon, 6)

    # Фиксируем случайные джиттеры один раз на запуск, чтобы бинарный поиск был монотонным
    inner_count = n_points - 2
    base_az = float(rng.uniform(0, 360))
    jitters = [float(rng.uniform(0.88, 1.12)) for _ in range(inner_count)]

    def build_candidate(scale_m: float) -> list[tuple[float, float]]:
        pts: list[tuple[float, float]] = [(round(start_lat, 6), round(start_lon, 6))]
        if is_loop:
            for k in range(inner_count):
                frac = (k + 1) / (inner_count + 1)
                ang = (base_az + frac * 360.0) % 360.0
                r_mod = scale_m * (0.85 + 0.3 * (k % 2)) * jitters[k]
                lon_k, lat_k, _ = GEOD.fwd(start_lon, start_lat, ang, r_mod)
                pts.append(nudge_dry(lat_k, lon_k))
        else:
            perp_left = (az_ab - 90.0) % 360.0
            perp_right = (az_ab + 90.0) % 360.0
            for k in range(inner_count):
                frac = (k + 1) / (inner_count + 1)
                lon_b, lat_b, _ = GEOD.fwd(start_lon, start_lat, az_ab, direct_m * frac)
                side_az = perp_left if (k % 2 == 0) else perp_right
                lon_k, lat_k, _ = GEOD.fwd(lon_b, lat_b, side_az, scale_m * jitters[k])
                pts.append(nudge_dry(lat_k, lon_k))
        pts.append((round(finish_lat, 6), round(finish_lon, 6)))
        return pts

    lo_m = 50.0
    hi_m = max(target_m * 0.45, 5000.0)
    best_pts = build_candidate(lo_m)
    best_err = abs(polyline_length_m(best_pts) - target_m)

    for _ in range(20):
        mid_m = (lo_m + hi_m) / 2.0
        cand = build_candidate(mid_m)
        cand_len = polyline_length_m(cand)
        err = abs(cand_len - target_m)
        if err < best_err:
            best_err = err
            best_pts = cand
        if cand_len < target_m:
            lo_m = mid_m
        else:
            hi_m = mid_m

    final_km = polyline_length_m(best_pts) / 1000.0
    named = [
        (
            "Старт марша" if i == 0 else "Финиш марша" if i == len(best_pts) - 1 else f"КП-{i} (Зигзаг)",
            lat,
            lon,
            SEG_OVERRIDE_AUTO,
        )
        for i, (lat, lon) in enumerate(best_pts)
    ]

    df = build_waypoints_df(named, zone)
    extra = ""
    if not is_loop and direct_m > target_m:
        extra = f" · Внимание: прямая Старт–Финиш ({direct_m / 1000:.1f} км) больше цели"
    if not online:
        extra += " · Overpass офлайн, проверьте водоемы на карте"
    status = (
        f"Сгенерировано {len(df)} сухих КП · длина {final_km:.2f} км "
        f"(цель {target_km:.1f} км, {(final_km - target_km) / target_km * 100:+.1f}%){extra}"
    )
    return df, status


# =============================================================================
# ГЛАВНЫЙ ИНТЕРФЕЙС STREAMLIT (САЙДБАР + 3 ВКЛАДКИ)
# =============================================================================

ROUTING_MODE_LABELS = {
    MODE_HYBRID: "Гибрид (тропы + полигоны + лес)",
    MODE_POLYGON: "Сквозь полигоны (без запретов)",
    MODE_OFFROAD: "Внедорожный (лес + обход воды)",
    MODE_BEELINE: "Чистый азимут («по птичке»)",
}


def _clamp(value: float, lo: float, hi: float) -> float:
    return max(lo, min(hi, float(value)))


def main() -> None:
    st.set_page_config(
        page_title=APP_TITLE,
        page_icon="🧭",
        layout="wide",
        initial_sidebar_state="auto",
    )
    init_session_state()

    st.markdown(
        """
        <style>
        .block-container {
            padding-top: 2.6rem !important;
            padding-bottom: 2rem;
            max-width: 1440px;
        }
        .stTabs [data-baseweb="tab-list"] {
            gap: 6px;
            overflow-x: auto;
            flex-wrap: nowrap;
            padding-bottom: 4px;
            scrollbar-width: thin;
        }
        .stTabs [data-baseweb="tab"] {
            white-space: nowrap;
            flex-shrink: 0;
            padding: 8px 14px;
            font-weight: 600;
        }
        @media (max-width: 768px) {
            .block-container {
                padding-top: 3.4rem !important;
                padding-left: 0.65rem !important;
                padding-right: 0.65rem !important;
            }
            .aq-hud {
                padding: 8px 10px !important;
                font-size: 12.5px !important;
            }
        }
        /* Тактическая верхняя плашка в стиле AlpineQuest */
        .aq-hud {
            background: linear-gradient(90deg, #0b1320 0%, #162235 100%);
            color: #f1f5f9;
            border: 1px solid #2b3c54;
            border-radius: 10px;
            padding: 9px 14px;
            margin-bottom: 8px;
            display: flex;
            flex-wrap: wrap;
            align-items: center;
            justify-content: space-between;
            gap: 10px;
            font-size: 13px;
            box-shadow: 0 2px 10px rgba(15, 23, 42, 0.14);
        }
        .aq-hud-group {
            display: flex;
            flex-wrap: wrap;
            align-items: center;
            gap: 8px;
        }
        .aq-badge {
            background: #1e293b;
            border: 1px solid #334155;
            color: #38bdf8;
            padding: 2px 7px;
            border-radius: 5px;
            font-family: ui-monospace, SFMono-Regular, Menlo, monospace;
            font-size: 12.5px;
            font-weight: 600;
        }
        .aq-badge-green {
            color: #34d399;
        }
        .aq-badge-amber {
            color: #fbbf24;
        }
        .legend-strip {
            display: flex;
            flex-wrap: wrap;
            align-items: center;
            gap: 12px;
            font-size: 12.5px;
            color: #334155;
            padding: 4px 2px 6px 2px;
        }
        .legend-dot {
            display: inline-block;
            width: 14px;
            height: 4px;
            border-radius: 2px;
            vertical-align: middle;
            margin-right: 5px;
        }
        </style>
        """,
        unsafe_allow_html=True,
    )

    # -------------------------------------------------------------------------
    # САЙДБАР (КОМПАКТНЫЙ, В СТИЛЕ ALPINEQUEST)
    # -------------------------------------------------------------------------
    with st.sidebar:
        st.markdown("### 🧭 Pathfinder Tactical")
        st.caption("Навигация СК-42 · Маршрут · GPX для AlpineQuest")

        st.markdown("**🗺️ Карта и слои**")
        map_layer = st.selectbox(
            "Подложка карты",
            list(MAP_LAYERS.keys()),
            index=0,
            label_visibility="collapsed",
        )
        c_g1, c_g2 = st.columns(2)
        show_sk42_grid = c_g1.toggle("Сетка 1 км", value=True)
        show_km_posts = c_g2.toggle("Отметки км", value=True)

        st.divider()
        st.markdown("**🧭 Режим маршрута**")
        routing_mode = st.selectbox(
            "Алгоритм маршрутизации",
            ROUTING_MODES,
            index=0,
            format_func=lambda m: ROUTING_MODE_LABELS.get(m, m),
            label_visibility="collapsed",
        )
        auto_avoid_water = st.toggle(
            "Обход озёр по берегу",
            key="auto_avoid_water",
            help="При движении по лесу огибает водоёмы по сухой кромке (+30 м).",
        )
        if routing_mode in (MODE_HYBRID, MODE_POLYGON):
            max_detour = st.slider(
                "Макс. крюк по дороге (× к прямой)",
                min_value=1.1,
                max_value=3.5,
                value=1.7,
                step=0.1,
                help="Если объезд по тропе длиннее прямой больше чем в N раз — срез напрямую по лесу.",
            )
        else:
            max_detour = 1.7

        st.divider()
        with st.expander("⚙️ Геодезия СК-42 и темп марша", expanded=False):
            zone_choice = st.radio(
                "Зона СК-42",
                options=[5, 6],
                index=0 if st.session_state.sk42_zone == 5 else 1,
                format_func=lambda z: f"Зона {z} ({6 * z - 3}°E)",
                horizontal=True,
            )
            if zone_choice != st.session_state.sk42_zone:
                st.session_state.sk42_zone = zone_choice
                st.session_state.waypoints = recalc_df_for_zone(st.session_state.waypoints, zone_choice)
                st.session_state.wp_ver += 1
                st.rerun()

            zone = st.session_state.sk42_zone
            mag_decl = st.number_input(
                "Магнитное склонение (°)",
                min_value=-25.0,
                max_value=25.0,
                value=8.5,
                step=0.1,
                help="Восточное склонение со знаком '+'. Для Беларуси около +8.5°.",
            )

            c_s1, c_s2 = st.columns(2)
            trail_speed = c_s1.number_input("Тропа (км/ч)", 2.0, 9.0, 4.5, 0.1)
            forest_speed = c_s2.number_input("Лес (км/ч)", 1.0, 6.0, 2.8, 0.1)

            c_w1, c_w2 = st.columns(2)
            pack_weight = c_w1.slider("Груз (кг)", 0, 45, 22)
            soldier_height = c_w2.number_input("Рост (см)", 150, 215, 178, 1)

            is_night = st.toggle("Ночной марш (×1.3)", value=False)
            c_t1, c_t2 = st.columns(2)
            start_clock = c_t1.time_input("Старт", value=time(6, 0))
            auto_halts = c_t2.checkbox("Привалы 10/50", value=True, help="Авто-привал 10 мин каждые 50 мин хода.")

    # -------------------------------------------------------------------------
    # РАСЧЕТ ВОДОЕМОВ, ПАРАЛЛЕЛЬНЫХ ПЛЕЧ, РЕЛЬЕФА И КАРТОЧКИ
    # -------------------------------------------------------------------------
    waypoints_df: pd.DataFrame = st.session_state.waypoints
    active_df = waypoints_df[waypoints_df["Активна"]].copy().reset_index(drop=True)

    all_wp_coords = [(float(r["lat"]), float(r["lon"])) for _, r in waypoints_df.iterrows()]
    water_polys, swamp_polys, overpass_online, overpass_msg = load_water_swamp_polys(
        all_wp_coords,
        retry_token=st.session_state.overpass_retry,
    )
    wet_wp_indices = find_points_in_water(waypoints_df, water_polys)

    legs = compute_all_legs(
        active_df=active_df,
        mode=routing_mode,
        max_detour=max_detour,
        auto_avoid_water=auto_avoid_water,
        water_polys=water_polys,
        zone=zone,
        mag_decl=mag_decl,
    )

    all_route_coords, cp_cum_m = flatten_route_coords(legs)

    elev_df: pd.DataFrame | None = None
    elev_status = "Нет маршрута"
    if len(all_route_coords) >= 2:
        sampled_pts, sampled_dists = sample_polyline(all_route_coords, max_samples=80)
        elevs, elev_status = fetch_elevations_open_meteo(tuple(sampled_pts))
        if elevs is not None:
            elev_df = pd.DataFrame(
                {
                    "dist_m": sampled_dists,
                    "dist_km": [d / 1000.0 for d in sampled_dists],
                    "elev_m": elevs,
                    "lat": [p[0] for p in sampled_pts],
                    "lon": [p[1] for p in sampled_pts],
                }
            )

    card_df, summary = build_commander_card(
        legs=legs,
        elev_df=elev_df,
        cp_cum_m=cp_cum_m,
        trail_speed_kmh=trail_speed,
        forest_speed_kmh=forest_speed,
        pack_weight_kg=float(pack_weight),
        height_cm=int(soldier_height),
        is_night=is_night,
        start_clock=start_clock,
        auto_halts=auto_halts,
    )

    if st.session_state.notice_msg:
        st.toast(st.session_state.notice_msg, icon="✅")
        st.session_state.notice_msg = None

    # -------------------------------------------------------------------------
    # ТРИ ВКЛАДКИ ИНТЕРФЕЙСА (В СТИЛЕ ALPINEQUEST)
    # -------------------------------------------------------------------------
    tab_map, tab_card, tab_gpx = st.tabs(
        [
            "🗺️ Карта",
            "📋 Карточка марша",
            "📦 GPX и Генератор",
        ]
    )

    # =========================================================================
    # ВКЛАДКА 1: КАРТА И ТОЧКИ МАРШРУТА
    # =========================================================================
    with tab_map:
        auto_lat, auto_lon, auto_zoom = auto_view_for_coords(all_route_coords or all_wp_coords)

        focus_opts = ["Весь маршрут (авто)"] + [
            f"КП {int(r['№'])}: {r['Имя']}" for _, r in waypoints_df.iterrows()
        ]
        if st.session_state.map_focus_label not in focus_opts:
            st.session_state.map_focus_label = "Весь маршрут (авто)"

        # Вычисляем центр камеры без лишних st.rerun()
        cur_focus_label = st.session_state.map_focus_label
        if cur_focus_label == "Весь маршрут (авто)":
            c_lat, c_lon, c_zoom = auto_lat, auto_lon, auto_zoom
        else:
            sel_i = focus_opts.index(cur_focus_label) - 1
            c_lat = float(waypoints_df.iloc[sel_i]["lat"])
            c_lon = float(waypoints_df.iloc[sel_i]["lon"])
            c_zoom = 14.0

        cx_sk, cy_sk = wgs_to_sk(c_lat, c_lon, zone)
        c_square = sk42_square_and_snail(cx_sk, cy_sk)
        hh_hud, mm_hud = divmod(int(round(summary["total_min"])), 60)

        # Компактная тактическая HUD-плашка (прицел + сводка марша)
        st.markdown(
            f"""
            <div class="aq-hud">
                <div class="aq-hud-group">
                    <span>🎯</span>
                    <span class="aq-badge">{c_square}</span>
                    <span>СК-42 (З.{zone}):</span>
                    <span class="aq-badge">X={cx_sk}</span>
                    <span class="aq-badge">Y={cy_sk}</span>
                    <span style="opacity:0.75">({c_lat:.5f}, {c_lon:.5f})</span>
                </div>
                <div class="aq-hud-group">
                    <span class="aq-badge aq-badge-green">{summary['total_real_km']:.2f} км</span>
                    <span class="aq-badge">+{int(round(summary['total_ascent']))}м / -{int(round(summary['total_descent']))}м</span>
                    <span class="aq-badge aq-badge-amber">{hh_hud}ч {mm_hud:02d}м · ETA {summary['eta_final']}</span>
                    <span class="aq-badge">КП {len(active_df)}/{len(waypoints_df)}</span>
                </div>
            </div>
            """,
            unsafe_allow_html=True,
        )

        # Статусная строка + 1-клик исправление (показываем предупреждения только при необходимости)
        water_warn_legs = [lg for lg in legs if lg["water_warning"]]
        if not overpass_online or water_warn_legs or wet_wp_indices:
            col_st1, col_st2 = st.columns([2.8, 1.4])
            with col_st1:
                if not overpass_online:
                    st.info(f"🛰️ {overpass_msg} — лесные участки строятся в офлайн-режиме.")
                elif water_warn_legs:
                    names_w = ", ".join(f"Этап {lg['leg_idx'] + 1}" for lg in water_warn_legs)
                    st.error(
                        f"⚠️ Луч пересекает открытую воду ({names_w})! Участок подсвечен красным."
                    )
                elif wet_wp_indices:
                    st.warning(
                        f"💧 {len(wet_wp_indices)} КП попадает в акваторию водоёма — можно вынести на берег."
                    )
            with col_st2:
                if not overpass_online:
                    if st.button("🔄 Повторить Overpass", width="stretch"):
                        st.session_state.overpass_retry += 1
                        st.rerun()
                elif water_warn_legs and not auto_avoid_water:
                    if st.button("🌊 Включить обход озёр", type="primary", width="stretch"):
                        st.session_state.pending_auto_avoid_water = True
                        st.rerun()
                elif wet_wp_indices:
                    if st.button("🏖️ Вынести КП на сушу", type="primary", width="stretch"):
                        fixed_df = waypoints_df.copy()
                        shifted_count = 0
                        for idx in wet_wp_indices:
                            new_lat, new_lon, moved = shift_point_to_dry_land(
                                float(fixed_df.at[idx, "lat"]),
                                float(fixed_df.at[idx, "lon"]),
                                water_polys,
                                buffer_deg=0.00035,
                            )
                            if moved:
                                nx, ny = wgs_to_sk(new_lat, new_lon, zone)
                                fixed_df.at[idx, "lat"] = new_lat
                                fixed_df.at[idx, "lon"] = new_lon
                                fixed_df.at[idx, "X_SK42"] = nx
                                fixed_df.at[idx, "Y_SK42"] = ny
                                shifted_count += 1
                        bump_waypoints(fixed_df, zone, f"Вынесено на сушу точек: {shifted_count}")

        deck = build_pydeck_map(
            waypoints_df=waypoints_df,
            legs=legs,
            water_polys=water_polys,
            swamp_polys=swamp_polys,
            layer_name=map_layer,
            show_sk42_grid=show_sk42_grid,
            show_km_posts=show_km_posts,
            zone=zone,
            center_lat=c_lat,
            center_lon=c_lon,
            zoom=c_zoom,
        )
        st.pydeck_chart(deck, width="stretch")

        # Нижняя панель карты: легенда + фокус на КП
        c_leg, c_foc = st.columns([3.0, 1.4])
        with c_leg:
            st.markdown(
                """
                <div class="legend-strip">
                    <span><i class="legend-dot" style="background:#10b981"></i>Тропа / дорога</span>
                    <span><i class="legend-dot" style="background:#0ea5e9"></i>Полигон</span>
                    <span><i class="legend-dot" style="background:#f97316"></i>Лес / берег</span>
                    <span><i class="legend-dot" style="background:#ef4444"></i>Вода!</span>
                </div>
                """,
                unsafe_allow_html=True,
            )
        with c_foc:
            st.selectbox(
                "Фокус прицела",
                focus_opts,
                key="map_focus_label",
                label_visibility="collapsed",
            )

        st.divider()

        hdr_c1, hdr_c2 = st.columns([2.2, 1.5])
        hdr_c1.markdown("#### 📍 Точки маршрута (КП)")
        coord_mode = hdr_c2.radio(
            "Формат координат",
            ["СК-42 (X / Y)", "WGS-84 (Lat / Lon)"],
            horizontal=True,
            label_visibility="collapsed",
        )

        display_df = waypoints_df.copy()
        display_df["Квадрат"] = [
            sk42_square_and_snail(int(r["X_SK42"]), int(r["Y_SK42"]))
            for _, r in display_df.iterrows()
        ]
        col_order = (
            ["Активна", "№", "Имя", "X_SK42", "Y_SK42", "Квадрат", "Тип участка"]
            if coord_mode == "СК-42 (X / Y)"
            else ["Активна", "№", "Имя", "lat", "lon", "Квадрат", "Тип участка"]
        )

        col_cfg = {
            "Активна": st.column_config.CheckboxColumn("Активна", width="small"),
            "№": st.column_config.NumberColumn("№", disabled=True, width="small"),
            "Имя": st.column_config.TextColumn("Имя КП", width="medium"),
            "X_SK42": st.column_config.NumberColumn("X (Север, СК-42)", step=1, format="%d"),
            "Y_SK42": st.column_config.NumberColumn(
                "Y (Восток, СК-42)",
                step=1,
                format="%d",
                help="Можно ввести 6 цифр без номера зоны — зона добавится автоматически.",
            ),
            "lat": st.column_config.NumberColumn("Lat (WGS-84)", step=0.0001, format="%.6f"),
            "lon": st.column_config.NumberColumn("Lon (WGS-84)", step=0.0001, format="%.6f"),
            "Квадрат": st.column_config.TextColumn("Квадрат / Улитка", disabled=True, width="small"),
            "Тип участка": st.column_config.SelectboxColumn(
                "Тип участка (к след. КП)",
                options=SEG_OVERRIDES,
                required=True,
            ),
        }

        editor_key = f"wp_editor_{coord_mode}_{zone}_{st.session_state.wp_ver}"
        edited = st.data_editor(
            display_df[col_order],
            column_config=col_cfg,
            num_rows="dynamic",
            hide_index=True,
            width="stretch",
            key=editor_key,
        )

        new_df, was_changed = sync_edited_waypoints(waypoints_df, edited, coord_mode, zone)
        if was_changed:
            st.session_state.waypoints = normalize_waypoints_df(new_df, zone)
            st.session_state.wp_ver += 1
            st.rerun()

        # Компактные кнопки управления точками
        n_wp = len(waypoints_df)
        wp_choices = [f"#{int(r['№'])} {r['Имя']}" for _, r in waypoints_df.iterrows()]
        b_sel, b_ins, b_up, b_dn, b_inv, b_pre = st.columns([1.6, 1.3, 0.75, 0.75, 1.1, 1.4])
        selected_idx = 0
        if wp_choices:
            sel_label = b_sel.selectbox("Выбор КП", wp_choices, label_visibility="collapsed")
            selected_idx = wp_choices.index(sel_label)
        else:
            b_sel.caption("Нет точек")

        if b_ins.button("➕ Между КП", disabled=n_wp < 2 or selected_idx >= n_wp - 1, width="stretch"):
            p_a = waypoints_df.iloc[selected_idx]
            p_b = waypoints_df.iloc[selected_idx + 1]
            mid_lat = round((float(p_a["lat"]) + float(p_b["lat"])) / 2.0, 6)
            mid_lon = round((float(p_a["lon"]) + float(p_b["lon"])) / 2.0, 6)
            mx, my = wgs_to_sk(mid_lat, mid_lon, zone)
            new_row = pd.DataFrame(
                [
                    {
                        "Активна": True,
                        "№": selected_idx + 2,
                        "Имя": f"КП-{selected_idx + 1}.5",
                        "X_SK42": mx,
                        "Y_SK42": my,
                        "lat": mid_lat,
                        "lon": mid_lon,
                        "Тип участка": SEG_OVERRIDE_AUTO,
                    }
                ]
            )
            merged = pd.concat(
                [waypoints_df.iloc[: selected_idx + 1], new_row, waypoints_df.iloc[selected_idx + 1 :]],
                ignore_index=True,
            )
            bump_waypoints(merged, zone, "Вставлен новый КП ровно посередине плеча")

        if b_up.button("⬆️", help="Поднять точку выше", disabled=selected_idx <= 0, width="stretch"):
            swapped = waypoints_df.copy()
            r1, r2 = swapped.iloc[selected_idx - 1].copy(), swapped.iloc[selected_idx].copy()
            swapped.iloc[selected_idx - 1], swapped.iloc[selected_idx] = r2, r1
            bump_waypoints(swapped, zone, "Точка сдвинута вверх")

        if b_dn.button("⬇️", help="Опустить точку ниже", disabled=selected_idx >= n_wp - 1, width="stretch"):
            swapped = waypoints_df.copy()
            r1, r2 = swapped.iloc[selected_idx].copy(), swapped.iloc[selected_idx + 1].copy()
            swapped.iloc[selected_idx], swapped.iloc[selected_idx + 1] = r2, r1
            bump_waypoints(swapped, zone, "Точка сдвинута вниз")

        if b_inv.button("🔄 А ↔ Б", disabled=n_wp < 2, width="stretch"):
            bump_waypoints(waypoints_df.iloc[::-1].reset_index(drop=True), zone, "Маршрут инвертирован (А ↔ Б)")

        if b_pre.button("🌲 Пресет", help="Загрузить эталонный марш Лосвидо — Должа (~30 км)", width="stretch"):
            st.session_state.pending_reset_focus = True
            bump_waypoints(
                build_waypoints_df(PRESET_LOSVIDO_DOLZHA, zone),
                zone,
                "Загружен эталонный марш Лосвидо — Должа (~30 км)",
            )

        # Инструменты тактической геодезии
        tool_c1, tool_c2 = st.columns(2)
        with tool_c1.expander("📐 Полярная засечка (Луч + Дальность)"):
            if waypoints_df.empty:
                st.caption("Добавьте хотя бы одну опорную точку.")
            else:
                ref_opts = [f"#{int(r['№'])} {r['Имя']}" for _, r in waypoints_df.iterrows()]
                ref_sel = st.selectbox("Опорная точка", ref_opts, index=len(ref_opts) - 1)
                ref_row = waypoints_df.iloc[ref_opts.index(ref_sel)]

                p_c1, p_c2 = st.columns(2)
                angle_kind = p_c1.selectbox(
                    "Тип угла",
                    ["Магнитный азимут (°)", "Истинный азимут (°)", "Дирекционный угол (ДД-ДД)"],
                )
                if angle_kind == "Дирекционный угол (ДД-ДД)":
                    mils_in = p_c2.text_input("ДУ (например 15-00)", value="15-00")
                    angle_deg_val = None
                else:
                    angle_deg_val = p_c2.number_input("Угол (°)", 0.0, 359.9, 45.0, 1.0)
                    mils_in = ""

                d_c1, d_c2, d_c3 = st.columns([1.2, 1.2, 1.2])
                dist_unit = d_c1.selectbox("Единица дальности", ["Метры", "Пары шагов (ПШ)"])
                dist_val = d_c2.number_input("Дальность", 10.0, 50000.0, 1500.0, 50.0)
                new_cp_name = d_c3.text_input("Имя нового КП", value=f"Засечка-{len(waypoints_df) + 1}")

                if st.button("➕ Построить засечку и добавить КП", type="primary", width="stretch"):
                    try:
                        ang = parse_mils_to_deg(mils_in) if angle_deg_val is None else float(angle_deg_val)
                        if dist_unit == "Пары шагов (ПШ)":
                            dist_m = dist_val * (2.0 * ((soldier_height / 4.0 + 37.0) / 100.0))
                        else:
                            dist_m = float(dist_val)

                        n_lat, n_lon, n_x, n_y = polar_resection(
                            float(ref_row["lat"]),
                            float(ref_row["lon"]),
                            angle_kind,
                            ang,
                            dist_m,
                            zone,
                            mag_decl,
                        )
                        add_row = pd.DataFrame(
                            [
                                {
                                    "Активна": True,
                                    "№": len(waypoints_df) + 1,
                                    "Имя": new_cp_name.strip() or f"КП {len(waypoints_df) + 1}",
                                    "X_SK42": n_x,
                                    "Y_SK42": n_y,
                                    "lat": n_lat,
                                    "lon": n_lon,
                                    "Тип участка": SEG_OVERRIDE_AUTO,
                                }
                            ]
                        )
                        bump_waypoints(
                            pd.concat([waypoints_df, add_row], ignore_index=True),
                            zone,
                            f"Добавлена засечка {new_cp_name} ({sk42_square_and_snail(n_x, n_y)})",
                        )
                    except Exception as exc:
                        st.error(f"Ошибка параметров засечки: {exc}")

        with tool_c2.expander("🎯 Ввод по «Квадрату и Улитке» (СК-42)"):
            raw_x100 = int(waypoints_df.iloc[-1]["X_SK42"]) // 100_000 if not waypoints_df.empty else 61
            raw_y100 = int(waypoints_df.iloc[-1]["Y_SK42"]) // 100_000 if not waypoints_df.empty else zone * 10 + 3
            def_x100 = int(_clamp(raw_x100, 1, 99))
            def_y100 = int(_clamp(raw_y100, 10, 99))

            q_c1, q_c2, q_c3 = st.columns(3)
            x100 = q_c1.number_input("Блок X (100 км)", 1, 99, def_x100, 1)
            y100 = q_c2.number_input("Блок Y (с зоной)", 10, 99, def_y100, 1)
            sq_in = q_c3.text_input("Квадрат (4 цифры)", value="4014", max_chars=4)

            q_c4, q_c5 = st.columns(2)
            snail_in = q_c4.selectbox("Улитка (1..9)", [1, 2, 3, 4, 5, 6, 7, 8, 9], index=8)
            sq_name = q_c5.text_input("Имя КП", value=f"Кв.{sq_in}-{snail_in}")

            st.caption("Схема улитки: [1 2 3] верх · [8 9 4] центр · [7 6 5] низ")
            if st.button("➕ Добавить КП по квадрату", width="stretch"):
                try:
                    nx, ny = square_snail_to_sk42(int(x100), int(y100), sq_in, int(snail_in), zone)
                    n_lat, n_lon = sk_to_wgs(nx, ny, zone)
                    add_row = pd.DataFrame(
                        [
                            {
                                "Активна": True,
                                "№": len(waypoints_df) + 1,
                                "Имя": sq_name.strip() or f"Кв.{sq_in}-{snail_in}",
                                "X_SK42": nx,
                                "Y_SK42": ny,
                                "lat": n_lat,
                                "lon": n_lon,
                                "Тип участка": SEG_OVERRIDE_AUTO,
                            }
                        ]
                    )
                    bump_waypoints(
                        pd.concat([waypoints_df, add_row], ignore_index=True),
                        zone,
                        f"Добавлена точка {sk42_square_and_snail(nx, ny)}",
                    )
                except Exception as exc:
                    st.error(str(exc))

    # =========================================================================
    # ВКЛАДКА 2: КАРТОЧКА МАРША И РЕЛЬЕФ
    # =========================================================================
    with tab_card:
        if card_df.empty:
            st.info("Добавьте минимум 2 активные контрольные точки для формирования карточки командира.")
        else:
            m1, m2, m3, m4, m5 = st.columns(5)
            m1.metric("Реальный ход", f"{summary['total_real_km']:.2f} км", f"Птичка {summary['total_bird_km']:.2f} км")
            m2.metric(
                "Рельеф (набор / сброс)",
                f"+{int(round(summary['total_ascent']))} м",
                f"-{int(round(summary['total_descent']))} м",
            )
            m3.metric("Пары шагов", f"{summary['total_ps']:,}".replace(",", " "), f"Рост {soldier_height} см")
            hh_tot, mm_tot = divmod(int(round(summary["total_min"])), 60)
            m4.metric("Общее время", f"{hh_tot}ч {mm_tot:02d}м", f"Привалов: {summary['halts_count']}")
            m5.metric("Расчетный финиш (ETA)", summary["eta_final"], "Ночь ×1.3" if is_night else "День ×1.0")

            st.subheader("⛰️ Профиль рельефа высот (Open-Meteo)")
            if elev_df is not None and not elev_df.empty:
                cp_rows = [
                    {
                        "dist_km": cp_cum_m[idx_cp] / 1000.0,
                        "elev_m": float(np.interp(cp_cum_m[idx_cp], elev_df["dist_m"], elev_df["elev_m"])),
                        "label": f"КП{int(row_cp['№'])}",
                    }
                    for idx_cp, (_, row_cp) in enumerate(active_df.iterrows())
                    if idx_cp < len(cp_cum_m)
                ]
                st.altair_chart(build_elevation_chart(elev_df, pd.DataFrame(cp_rows)), width="stretch")
            else:
                st.warning(f"График высот временно недоступен ({elev_status}). Расчет выполнен без поправки на набор.")

            st.subheader("📋 Азимутальная карточка командира")
            st.dataframe(card_df, hide_index=True, width="stretch")

            if not active_df.empty:
                g0 = meridian_convergence_deg(
                    float(active_df.iloc[0]["lat"]),
                    float(active_df.iloc[0]["lon"]),
                    zone,
                )
                st.caption(
                    f"Зона СК-42: {zone} | Сближение меридианов γ ≈ {g0:+.2f}° | "
                    f"Магнитное склонение δ = {mag_decl:+.1f}° | Выкладка: {pack_weight} кг | "
                    f"Скорость: тропа {trail_speed:.1f} км/ч, лес {forest_speed:.1f} км/ч."
                )

            dl1, dl2 = st.columns(2)
            csv_bytes = ("\ufeff" + card_df.to_csv(index=False, sep=";")).encode("utf-8")
            dl1.download_button(
                "📥 Скачать карточку (.csv)",
                data=csv_bytes,
                file_name="azimuth_card.csv",
                mime="text/csv",
                width="stretch",
            )
            txt_str = format_commander_cheatsheet_txt(card_df, active_df, summary, zone, mag_decl, routing_mode)
            dl2.download_button(
                "📄 Скачать шпаргалку (.txt)",
                data=txt_str.encode("utf-8"),
                file_name="azimuth_cheatsheet.txt",
                mime="text/plain",
                width="stretch",
            )

    # =========================================================================
    # ВКЛАДКА 3: GPX ДЛЯ ALPINEQUEST И АВТО-ГЕНЕРАТОР МАРША
    # =========================================================================
    with tab_gpx:
        gpx_c1, gpx_c2 = st.columns(2)

        with gpx_c1:
            st.subheader("📤 Экспорт GPX для AlpineQuest")
            st.write(
                "Сохраняет `.gpx` 1.1: полный `GPXTrack` и `GPXWaypoint` всех активных КП "
                "(в имя точки вписаны квадрат СК-42 и магнитный азимут на следующий КП)."
            )
            if len(active_df) >= 2 and legs:
                gpx_bytes = export_gpx_alpinequest(active_df, legs, card_df, elev_df, zone, routing_mode)
                st.download_button(
                    "📥 Скачать GPX для AlpineQuest (.gpx)",
                    data=gpx_bytes,
                    file_name="pathfinder_tactical.gpx",
                    mime="application/gpx+xml",
                    type="primary",
                    width="stretch",
                )
            else:
                st.warning("Нужно минимум 2 активных КП для экспорта GPX.")

        with gpx_c2:
            st.subheader("📥 Импорт GPX в таблицу СК-42")
            uploaded_gpx = st.file_uploader(
                "Загрузите файл .gpx (путевые точки, маршрут или трек)",
                type=["gpx"],
            )
            if uploaded_gpx is not None:
                if st.button("📌 Импортировать точки из GPX в редактор", type="primary", width="stretch"):
                    try:
                        imp_df = import_gpx_to_waypoints(uploaded_gpx.getvalue(), zone)
                        st.session_state.pending_reset_focus = True
                        bump_waypoints(imp_df, zone, f"Импортировано КП из GPX: {len(imp_df)}")
                    except Exception as exc:
                        st.error(f"Не удалось прочитать GPX: {exc}")

        st.divider()
        st.subheader("🎯 Авто-генератор тренировочного марша")
        st.caption(
            "Подбирает 6–8 сухих КП между Стартом и Финишем (или по кольцу, если Старт = Финиш) "
            "нужной суммарной длины (±10%) с проверкой на водоемы и болота."
        )

        def_s_lat = _clamp(float(active_df.iloc[0]["lat"]) if not active_df.empty else 55.3200, -85.0, 85.0)
        def_s_lon = _clamp(float(active_df.iloc[0]["lon"]) if not active_df.empty else 30.1400, -180.0, 180.0)
        def_f_lat = _clamp(float(active_df.iloc[-1]["lat"]) if len(active_df) >= 2 else 55.3480, -85.0, 85.0)
        def_f_lon = _clamp(float(active_df.iloc[-1]["lon"]) if len(active_df) >= 2 else 30.2180, -180.0, 180.0)

        gc1, gc2, gc3 = st.columns(3)
        with gc1:
            st.markdown("**Точка Старта (WGS-84)**")
            gen_s_lat = st.number_input("Старт Lat", -85.0, 85.0, def_s_lat, 0.001, format="%.5f")
            gen_s_lon = st.number_input("Старт Lon", -180.0, 180.0, def_s_lon, 0.001, format="%.5f")
        with gc2:
            st.markdown("**Точка Финиша (WGS-84)**")
            gen_f_lat = st.number_input("Финиш Lat", -85.0, 85.0, def_f_lat, 0.001, format="%.5f")
            gen_f_lon = st.number_input("Финиш Lon", -180.0, 180.0, def_f_lon, 0.001, format="%.5f")
        with gc3:
            st.markdown("**Параметры марша**")
            gen_target_km = st.slider("Целевой километраж (км)", 5.0, 60.0, 30.0, 1.0)
            gen_n_pts = st.slider("Количество КП", 6, 8, 7, 1)
            gen_seed = st.number_input("Вариант (seed)", 1, 9999, 42, 1)

        if st.button("⚡ Сгенерировать тренировочный марш", type="primary", width="stretch"):
            with st.spinner("Подбор сухих точек и калибровка километража…"):
                gen_df, gen_msg = generate_training_march(
                    start_lat=gen_s_lat,
                    start_lon=gen_s_lon,
                    finish_lat=gen_f_lat,
                    finish_lon=gen_f_lon,
                    target_km=float(gen_target_km),
                    n_points=int(gen_n_pts),
                    zone=zone,
                    seed=int(gen_seed),
                )
            st.session_state.pending_reset_focus = True
            bump_waypoints(gen_df, zone, gen_msg)


if __name__ == "__main__":
    main()
