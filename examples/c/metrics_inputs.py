"""Select the expanded metrics code and measure both versions of its containing function."""

import json
import re
import struct

from accessors import observations
from flags import unique
from k1 import ROOT, require
from lift_libuv import digest
import queue_jobs
from read import sha256

KEYS = ("size align internal internal_size internal_align member counters events waiting timeout "
        "events_at waiting_at pointer word integer").split()
PROBE = b"""
_Static_assert(__builtin_types_compatible_p(__typeof__(((uv_loop_t*)0)->internal_fields), void*), "loop internals");
_Static_assert(__builtin_types_compatible_p(__typeof__(((uv__loop_internal_fields_t*)0)->current_timeout), int), "timeout");
_Static_assert(__builtin_types_compatible_p(__typeof__(((uv_metrics_t*)0)->events), uint64_t), "events");
_Static_assert(__builtin_types_compatible_p(__typeof__(((uv_metrics_t*)0)->events_waiting), uint64_t), "waiting");
_Static_assert((uint64_t)-1 > 0 && ((unsigned char)-1) == 255, "unsigned metrics and octets");
__attribute__((used, aligned(8), section(".hprobe")))
const unsigned long long heather_metrics[] = {
    sizeof(uv_loop_t), _Alignof(uv_loop_t),
    __builtin_offsetof(uv_loop_t, internal_fields),
    sizeof(uv__loop_internal_fields_t), _Alignof(uv__loop_internal_fields_t),
    __builtin_offsetof(uv__loop_internal_fields_t, loop_metrics),
    __builtin_offsetof(uv__loop_metrics_t, metrics),
    __builtin_offsetof(uv_metrics_t, events), __builtin_offsetof(uv_metrics_t, events_waiting),
    __builtin_offsetof(uv__loop_internal_fields_t, current_timeout),
    __builtin_offsetof(uv__loop_internal_fields_t, loop_metrics.metrics.events),
    __builtin_offsetof(uv__loop_internal_fields_t, loop_metrics.metrics.events_waiting),
    sizeof(void*), sizeof(uint64_t), sizeof(int)
};
"""


def selection(data, prefix):
    def only(pattern):
        return list(unique(re.finditer(pattern, data, re.M), str(pattern)).span())
    locs = queue_jobs.selection(data, prefix)
    start = locs["rest"][1]
    # The C parser must consume every token from the function declaration
    # to this proposed end. Only the suffix is new evidence.
    end = re.search(rb"^}", data[start:], re.M)
    require(end, "missing closing brace of uv__work_done")
    labels = [b"uv_metrics", b"uv__loop_metrics", b"uv__loop_internal_fields"]
    out = dict(slot=only(rb"\bvoid\s*\*\s*internal_fields\s*;"))
    for label in labels:
        key = label.decode()
        out[key + "_alias"] = only(rb"^typedef\s+struct\s+" + label + rb"_s\s+" + label + rb"_t\s*;")
        out[key] = only(rb"^struct " + label + rb"_s\s*\{[^{}]*\}\s*;")
    out["suffix"] = [start, start + end.end()]
    return locs, out


def collect(clients, out):
    builds = json.loads((clients / "receipt.json").read_bytes())["builds"]
    items = {}
    for build in builds:
        key = build["platform"] + "_" + build["compiler"]
        unit = build["units"]["pool"]
        src = clients / build["platform"] / build["compiler"] / "pool"
        result = {}
        for version in ("original", "changed"):
            record = unit if version == "original" else unit["edit"]
            data = (src / (version + ".i")).read_bytes()
            require(sha256(data) == record["input_sha256"], "changed preprocessed C")
            prefix = unit["spans"]["prefix"] if version == "original" else record["span"]
            older, spans = selection(data, prefix)
            parts = {name: data[slice(*span)] for name, span in spans.items()}
            previous = data[slice(*older["rest"])]
            folder = out / key / version
            folder.mkdir(parents=True)
            table = observations(folder, dict(unit, build=dict(directory=str(ROOT))), data, PROBE, len(KEYS))
            measured = (folder / "measured.bin").read_bytes()
            raw = struct.pack(f"<{len(KEYS)}Q", *table["values"])
            require(measured.startswith(raw) and len(measured) < len(raw) + 32 and not any(measured[len(raw):])
                    and digest(folder / "measured.i") == table["input_sha256"] == sha256(data + PROBE)
                    and digest(folder / "measured.o") == table["object_sha256"], "changed layout evidence")
            values = dict(zip(KEYS, table["values"], strict=True))
            if version == "original":
                parts0, loop, layout = parts, previous, values
            else:
                require(parts0 == parts and previous == loop and layout == values, "changed callback or layout")
            result[version] = dict(source=sha256(data), object=record["object_sha256"], spans=spans, prefix=prefix,
                                   preceding=older["rest"], measured=table["input_sha256"], probe=table["object_sha256"],
                                   function=sha256(data[prefix[0]:spans["suffix"][1]]))
        result["layout"] = layout
        result["fields"] = {name: sha256(v) for name, v in parts0.items()}
        print(key, layout, flush=True)
        items[key] = dict(report=result, parts=parts0, loop=loop)
    return items
