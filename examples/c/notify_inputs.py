"""Measure an embedded request, its active count and its completion callback."""

import json
from pathlib import Path
import re
import struct

from accessors import observations
from flags import unique
from k1 import ROOT, require
from lift_libuv import digest
from read import sha256

KEYS = ("size align kind owner worker notify job job_size job_align done queue loop_size loop_align active count "
        "integer pointer handler status").split()
PROBE = b"""
_Static_assert(__builtin_types_compatible_p(__typeof__(((uv_work_t*)0)->work_req), struct uv__work), "embedded job");
_Static_assert(__builtin_types_compatible_p(__typeof__(((uv_work_t*)0)->loop), uv_loop_t*), "request owner");
_Static_assert(__builtin_types_compatible_p(__typeof__(((uv_work_t*)0)->after_work_cb), uv_after_work_cb), "caller");
_Static_assert(__builtin_types_compatible_p(__typeof__(((uv_work_t*)0)->work_req.done), void (*)(struct uv__work*, int)), "done");
_Static_assert(__builtin_types_compatible_p(__typeof__(((uv_loop_t*)0)->active_reqs.count), unsigned int), "count");
_Static_assert((unsigned char)-1 == 255 && (unsigned int)-1 == 4294967295U, "octets and count range");
__attribute__((used, aligned(8), section(".hprobe")))
const unsigned long long heather_completion[] = {
    sizeof(uv_work_t), _Alignof(uv_work_t), __builtin_offsetof(uv_work_t, type),
    __builtin_offsetof(uv_work_t, loop), __builtin_offsetof(uv_work_t, work_cb),
    __builtin_offsetof(uv_work_t, after_work_cb), __builtin_offsetof(uv_work_t, work_req),
    sizeof(struct uv__work), _Alignof(struct uv__work), __builtin_offsetof(struct uv__work, done),
    __builtin_offsetof(struct uv__work, wq), sizeof(uv_loop_t), _Alignof(uv_loop_t),
    __builtin_offsetof(uv_loop_t, active_reqs), __builtin_offsetof(uv_loop_t, active_reqs.count),
    sizeof(unsigned int), sizeof(uv_loop_t*), sizeof(uv_after_work_cb), sizeof(int)
};
"""

HEADER = ("loop_type", "request_type", "worker", "after", "record", "job", "active")


def select(data):
    def only(rx):
        return list(unique(re.finditer(rx, data, re.M), str(rx)).span())

    def definition(start, close=rb"}"):
        i, j = only(start)
        tail = re.search(rb"^" + close + rb"$", data[j:], re.M)
        require(tail, "missing closing brace")
        return [i, j + tail.end()]

    return dict(loop_type=only(rb"^typedef struct uv_loop_s uv_loop_t;"),
                request_type=only(rb"^typedef struct uv_work_s uv_work_t;"),
                worker=only(rb"^typedef void \(\*uv_work_cb\)[^;]*;"),
                after=only(rb"^typedef void \(\*uv_after_work_cb\)[^;]*;"),
                record=definition(rb"^struct uv_work_s \{", rb"};"),
                job=definition(rb"^struct uv__work \{", rb"};"),
                active=only(rb"\bunion\s*\{[^{}]*\}\s*active_reqs\s*;"),
                done=definition(rb"^static void uv__queue_done\("),
                submit=definition(rb"^int uv_queue_work\("))


def collect(clients, out, *, select_spans=select, keys=KEYS, probe_for=None):
    shots = {}
    for b in json.loads((clients / "receipt.json").read_bytes())["builds"]:
        key = b["platform"] + "_" + b["compiler"]
        probe = PROBE if probe_for is None else probe_for(b["platform"])
        unit = b["units"]["pool"]
        report = {}
        src = clients / b["platform"] / b["compiler"] / "pool"
        for version, record in (("original", unit), ("changed", unit["edit"])):
            data = (src / (version + ".i")).read_bytes()
            require(sha256(data) == record["input_sha256"] and digest(Path(record["object"])) == record["object_sha256"],
                    "changed translation unit")
            spans = select_spans(data)
            chunks = {k: data[slice(*span)] for k, span in spans.items()}
            dest = out / key / version
            dest.mkdir(parents=True)
            table = observations(dest, dict(unit, build=dict(directory=str(ROOT))), data, probe, len(keys))
            values = dict(zip(keys, table["values"], strict=True))
            raw = (dest / "measured.bin").read_bytes()
            require(raw.startswith(struct.pack(f"<{len(keys)}Q", *values.values()))
                    and digest(dest / "measured.i") == sha256(data + probe) == table["input_sha256"]
                    and digest(dest / "measured.o") == table["object_sha256"], "changed probe")
            if version == "original":
                parts, layout = chunks, values
            else:
                require(chunks == parts and values == layout, "replacement changed request handling")
            report[version] = dict(source=sha256(data), object=record["object_sha256"], spans=spans,
                                   measured=table["input_sha256"], probe=table["object_sha256"])
        report.update(fields={k: sha256(v) for k, v in parts.items()}, layout=layout)
        print(key, layout, flush=True)
        shots[key] = dict(report=report, parts=parts)
    return shots
