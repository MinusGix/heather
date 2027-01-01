"""Inputs shared by the queue experiment and independent proof generator."""

import json
from pathlib import Path
import re
import struct

from due_select import declaration
from flags import direct_members, unique
from k1 import HERE, require
from lift_libuv import digest
import owner_clients
import owner_evidence
from read import sha256


CLIENT = HERE / "queue/client.c"
METHODS = "init empty head next add split move insert_head insert_tail remove".split()
CLIENTS = "via_library detach_first equal_links".split()
KEYS = "size align next prev loop size_loop mutex handle pointer align_ptr".split()
EXPECTED = "queues 13700 splits 82201 removals 82201 singletons 7 differences 7"
PROBE = b"""
_Static_assert(__builtin_types_compatible_p(__typeof__(&((uv_loop_t *)0)->wq),
               struct uv__queue *), "queue member");
_Static_assert(__builtin_types_compatible_p(__typeof__(&uv__queue_move),
               void (*)(struct uv__queue *, struct uv__queue *)), "move");
_Static_assert(__builtin_types_compatible_p(__typeof__(&uv_mutex_unlock),
               void (*)(uv_mutex_t *)), "unlock");
__attribute__((used, aligned(8), section(".hprobe")))
const unsigned long long heather_queue[] = {
    sizeof(struct uv__queue), _Alignof(struct uv__queue),
    __builtin_offsetof(struct uv__queue, next), __builtin_offsetof(struct uv__queue, prev),
    __builtin_offsetof(uv_loop_t, wq), sizeof(uv_loop_t),
    __builtin_offsetof(uv_loop_t, wq_mutex), __builtin_offsetof(uv_loop_t, wq_async),
    sizeof(struct uv__queue *), _Alignof(struct uv__queue *)
};
"""


def span(data, pattern):
    return list(unique(re.finditer(pattern, data, re.M), str(pattern)).span())


def definitions(data, names=METHODS):
    """Select the node declaration and complete inline definitions."""
    result = dict(node=span(data, rb"^struct uv__queue\s*\{[^{}]*\}\s*;"))
    for name in names:
        pattern = rb"^static inline [^\n{}]*\buv__queue_" + name.encode() + rb"\s*\([^{};]*\)\s*\{[^{}]*\}"
        result[name] = span(data, pattern)
    return result


def spans(data, *, pool):
    result = definitions(data)
    if pool:
        _, start = declaration(data, b"uv_loop_t")
        result["member"] = list(unique(direct_members(data, start, b"wq", rb"struct\s+uv__queue"), "queue").span())
        result["calls"] = span(data, rb"\buv_mutex_lock\(&loop->wq_mutex\);\s*uv__queue_move\(&loop->wq,\s*&wq\);"
                                     rb"\s*uv_mutex_unlock\(&loop->wq_mutex\);")
    else:
        for name in CLIENTS:
            result[name] = span(data, rb"^void " + name.encode() + rb"\([^{};]*\)\s*\{(?:[^{}]|\{[^{}]*\})*\}")
    return result


def pool_files(clients):
    stamp, pairs = owner_evidence.collect(clients)
    receipt = json.loads((clients / "receipt.json").read_bytes())
    require(stamp == digest(clients / "receipt.json"), "different callback run")
    records = {}
    for build in receipt["builds"]:
        target, cc = build["platform"], build["compiler"]
        folder = clients / target / cc / "pool"
        unit = build["units"]["pool"]
        data = (folder / "original.i").read_bytes()
        changed = (folder / "changed.i").read_bytes()
        require(unit["input_sha256"] == sha256(data) and unit["edit"]["input_sha256"] == sha256(changed),
                "callback changed")
        expected = spans(data, pool=True)
        edit = spans(changed, pool=True)
        for key, r in expected.items():
            require(data[slice(*r)] == changed[slice(*edit[key])], f"callback edit changed {key}")
        for definition, selected in ((unit["spans"]["prefix"], expected), (unit["edit"]["span"], edit)):
            require(definition[1] == selected["calls"][0] + len(b"uv_mutex_lock(&loop->wq_mutex);"),
                    "queue call does not immediately follow the checked lock")
        records[target + "_" + cc] = dict(build=build, data=data, selected=expected, changed=edit)
    return stamp, records, pairs


def sources(data, selected, client, picked):
    out = {k: data[slice(*v)] for k, v in selected.items()}
    for name, span in picked.items():
        text = client[slice(*span)]
        require(text == out.setdefault(name, text), f"{name} differs between client and libuv")
    return out


def layout(folder, data, evidence, old):
    probe = evidence["probe"]
    raw = (folder / "measured.bin").read_bytes()
    words = struct.pack(f"<{len(KEYS)}Q", *probe["values"])
    require(digest(folder / "measured.i") == probe["input_sha256"] == sha256(data + PROBE)
            and digest(folder / "measured.o") == probe["object_sha256"]
            and raw.startswith(words) and len(raw) < len(words) + 32 and not any(raw[len(words):]),
            "different layout probe")
    offsets = dict(zip(KEYS, probe["values"], strict=True))
    require(offsets["size_loop"] == old["loopSize"] and offsets["mutex"] == old["mutex"]
            and offsets["handle"] == old["member"] and offsets["pointer"] == old["pointerSize"]
            and offsets["align_ptr"] == old["pointerAlign"], "changed callback layout")
    return offsets


def collect(root, clients):
    stamp, pool, pairs = pool_files(clients)
    path = root / "observed.json"
    raw = path.read_bytes()
    record = json.loads(raw)
    require(record["client"] == digest(CLIENT) and record["callback"] == stamp
            and record["status"] == "observed" and set(pool) == set(record["builds"]), "different queue experiments")
    results = {}
    for key, item in pool.items():
        build = item["build"]
        unit = build["units"]["pool"]
        group = record["builds"][key]
        folder = root / build["platform"] / build["compiler"]
        src = (folder / "client.i").read_bytes()
        defs = spans(src, pool=False)
        require(sha256(src) == group["expanded"] and group["input"] == unit["input_sha256"]
                and (defs, item["selected"], item["changed"]) == (group["client"], group["pool"], group["edit"]),
                f"{key} different sources")
        text = sources(item["data"], item["selected"], src, defs)
        measured = layout(folder, item["data"], group, build["layout"])
        require(group["layout"] == measured and group["observed"] == EXPECTED, f"{key} incomplete observation")
        for label in ("object", "image", "map"):
            require(digest(Path(group[label])) == group[label + "_sha256"], f"changed {label}")
        obj, image, link = (Path(group[k]) for k in ("object", "image", "map"))
        functions = {name: owner_clients.load(obj, name, image, link) for name in CLIENTS}
        require(functions == group["functions"], f"{key} different linked bytes")
        results[key] = dict(text=text, layout=measured, group=group)
    require(digest(path) == sha256(raw), "observations changed")
    return sha256(raw), results, pairs
