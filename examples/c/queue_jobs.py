"""Recover the rest of a checked callback and its job layout from the same C translation unit."""

import json
import re
import struct

from accessors import observations
from flags import unique
from k1 import ROOT, require
from lift_libuv import digest
import queue_evidence
from read import sha256


KEYS = "size align work done loop node work_size done_size int_size cancelled".split()
PROBE = b"""
_Static_assert(__builtin_types_compatible_p(__typeof__(&uv__cancelled),
               void (*)(struct uv__work *)), "cancelled function type");
_Static_assert(__builtin_types_compatible_p(__typeof__(((struct uv__work *)0)->work),
               __typeof__(&uv__cancelled)), "work field");
_Static_assert(__builtin_types_compatible_p(__typeof__(((struct uv__work *)0)->done),
               void (*)(struct uv__work *, int)), "done field");
_Static_assert(__builtin_types_compatible_p(__typeof__(&((struct uv__work *)0)->wq),
               struct uv__queue *), "work queue field");
_Static_assert(UV_ECANCELED < 0 && ((unsigned char)-1) == 255, "negative int error and byte size");
__attribute__((used, aligned(8), section(".hprobe")))
const unsigned long long heather_job[] = {
    sizeof(struct uv__work), _Alignof(struct uv__work),
    __builtin_offsetof(struct uv__work, work), __builtin_offsetof(struct uv__work, done),
    __builtin_offsetof(struct uv__work, loop), __builtin_offsetof(struct uv__work, wq),
    sizeof(((struct uv__work *)0)->work), sizeof(((struct uv__work *)0)->done),
    sizeof(int), (unsigned int)UV_ECANCELED
};
"""


def selection(data, prefix):
    def only(pattern):
        return list(unique(re.finditer(pattern, data, re.M), str(pattern)).span())

    job = only(rb"^struct uv__work\s*\{[^{}]*\}\s*;")
    error = only(rb"\bUV_ECANCELED\s*=[^,]*,")
    # Stop at the first closing brace in this block. The independent
    # reader checks all statements up to it, including the opening brace.
    rest = [prefix[1], data.index(b"}", prefix[1]) + 1]
    return dict(job=job, error=error, rest=rest)


def measure(folder, unit, data):
    folder.mkdir()
    table = observations(folder, dict(unit, build=dict(directory=str(ROOT))), data, PROBE, len(KEYS))
    raw = (folder / "measured.bin").read_bytes()
    encoded = struct.pack(f"<{len(KEYS)}Q", *table["values"])
    require(table["input_sha256"] == digest(folder / "measured.i") == sha256(data + PROBE)
            and table["object_sha256"] == digest(folder / "measured.o")
            and raw.startswith(encoded) and len(raw) < len(encoded) + 32 and not any(raw[len(encoded):]),
            "changed job layout probe")
    return dict(zip(KEYS, table["values"], strict=True)), table


def extract(clients, results, out):
    builds = json.loads((clients / "receipt.json").read_bytes())["builds"]
    fragments = {}
    for build in builds:
        key = build["platform"] + "_" + build["compiler"]
        unit = build["units"]["pool"]
        folder = clients / build["platform"] / build["compiler"] / "pool"
        src = (folder / "original.i").read_bytes()
        edit = (folder / "changed.i").read_bytes()
        require(sha256(src) == unit["input_sha256"] == results[key]["group"]["input"]
                and sha256(edit) == unit["edit"]["input_sha256"], "changed callback")
        before = selection(src, unit["spans"]["prefix"])
        after = selection(edit, unit["edit"]["span"])
        parts = {n: src[slice(*span)] for n, span in before.items()}
        require(parts == {n: edit[slice(*span)] for n, span in after.items()}, "owner edit changed the loop")
        parts["member"] = results[key]["text"]["member"]
        offsets, table = measure(out / key, unit, src)
        print(key, offsets, flush=True)
        objects = [unit["object_sha256"], unit["edit"]["object_sha256"]]
        fragments[key] = dict(parts=parts, offsets=offsets, table=table, before=before, after=after, objects=objects,
                              prefix=src[slice(*unit["spans"]["prefix"])], replacement=edit[slice(*unit["edit"]["span"])])
    require(fragments.keys() == results.keys(), "different targets")
    return fragments


def values(result, fragment):
    return ([result["layout"][k] for k in queue_evidence.KEYS] +
            [fragment["offsets"][k] for k in KEYS])
