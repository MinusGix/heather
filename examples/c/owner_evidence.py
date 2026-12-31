"""Read a trusted local queue experiment again before attributing proofs to its C inputs."""

import json
from pathlib import Path
import struct

from k1 import require
from lift_libuv import digest
from owner_clients import CLIENT, FUNCTIONS
from owner_inputs import KEYS, PROBE, change, fields, locate
from read import sha256


def verified(folder, key, unit, layout):
    data = (folder / "original.i").read_bytes()
    require(digest(Path(unit["source"])) == unit["source_sha256"] and
            digest(Path(unit["object"])) == unit["object_sha256"] and
            digest(folder / "original.o") == unit["rebuilt_sha256"] and
            sha256(data) == unit["input_sha256"], f"changed translation unit in {folder}")
    spans = {**fields(data), **locate(data, key)}
    require({k: list(r) for k, r in spans.items()} == unit["spans"], f"changed selection in {folder}")
    parts = {k: data[slice(*r)] for k, r in spans.items()}
    probe = unit["probe"]
    raw = (folder / "measured.bin").read_bytes()
    words = struct.pack(f"<{len(KEYS)}Q", *(layout[k] for k in KEYS))
    require(probe["input_sha256"] == digest(folder / "measured.i") == sha256(data + PROBE)
            and probe["object_sha256"] == digest(folder / "measured.o")
            and probe["values"] == [layout[k] for k in KEYS]
            and raw.startswith(words) and len(raw) < len(words) + 32 and not any(raw[len(words):]),
            f"changed probe in {folder}")
    if key == "pool":
        edited, span = change(data, spans)
        other = unit["edit"]
        require(sha256(edited) == other["input_sha256"] == digest(folder / "changed.i")
                and list(span) == other["span"] and Path(other["object"]) == folder / "changed.o"
                and digest(folder / "changed.o") == other["object_sha256"], "changed replacement")
        parts["replacement"] = edited[slice(*span)]
    require({k: sha256(v) for k, v in parts.items()} == unit["slices"], "changed fragment")
    return parts


def fragments(root, build):
    folder = root / build["platform"] / build["compiler"]
    slices = {}
    for key in ("loop", "async", "pool"):
        unit = build["units"][key]
        parts = verified(folder / key, key, unit, build["layout"])
        for k, v in parts.items():
            require(slices.setdefault(k, v) == v, f"changed declaration of {k}")
    raw = (folder / "slices.json").read_bytes()
    require(sha256(raw) == build["slices_sha256"] and
            json.loads(raw) == {k: v.decode("ascii") for k, v in slices.items()}, "changed saved slices")
    return slices


def link(entry, host, pool, version):
    require(entry["version"] == version and entry["jobs"] == 512
            and entry["locks"] == ("0011" if version == "original" else "0101"), "incomplete observations")
    image = Path(entry["image"])
    mapping = Path(entry["map"])
    path = Path(entry["evidence"]["path"])
    require(digest(image) == entry["image_sha256"] and digest(mapping) == entry["map_sha256"]
            and digest(path) == entry["evidence"]["sha256"], "changed link")
    rows = json.loads(path.read_bytes())
    callback = pool["units"]["pool"]
    records = dict(loop=host["units"]["loop"], async_init=host["units"]["async"],
                   pool=callback if version == "original" else callback["edit"])
    for key, name in FUNCTIONS.items():
        unit = records[key]
        supplied = rows[key]
        require(supplied["name"] == name and supplied["object_sha256"] == unit["object_sha256"]
                and supplied["linked"]["sha256"] == entry["image_sha256"]
                and supplied["linked"]["map_sha256"] == entry["map_sha256"], f"different link for {name}")
    return rows


def collect(root):
    receipt = (root / "receipt.json").read_bytes()
    r = json.loads(receipt)
    require(r["status"] == "observed" and digest(CLIENT) == r["client_sha256"], "wrong queue experiment")
    builds = {(b["platform"], b["compiler"]): b for b in r["builds"]}
    require(0 < len(builds) == len(r["builds"]), "empty or duplicate build")
    pieces = {key: fragments(root, b) for key, b in builds.items()}
    links = {(v["platform"], v["host"], v["pool"], v["version"]): v for v in r["links"]}
    require(len(links) == len(r["links"]) == 4 * len(builds), "expected four links per host")
    pairs = []
    for platform, cc in builds:
        require(platform in ("linux", "windows") and cc in ("gcc", "clang"), "different target")
        host = builds[platform, cc]
        for provider in ("gcc", "clang"):
            name = platform.title() + cc.title() + provider.title()
            other = builds[platform, provider]
            layout = host["layout"]
            require(layout == other["layout"], f"inconsistent layouts in {name}")
            data = pieces[platform, cc].copy()
            src = pieces[platform, provider]
            for key in ("prefix", "replacement", "assignment"):
                data[key] = src[key]
            for k in ("uv_loop_t", "uv_handle_t", "uv_async_t", "uv_async_cb", "member", "mutex", "back", "alias", "callback"):
                require(data[k] == src[k], f"incompatible {k}")
            programs = {}
            for v in ("original", "changed"):
                entry = links[platform, cc, provider, v]
                programs[v] = link(entry, host, other, v)
            pairs.append(dict(name=name, data=data, layout=layout, programs=programs))
    require(digest(root / "receipt.json") == sha256(receipt), "changed receipt")
    return sha256(receipt), pairs
