"""Select and rebuild the libuv work-queue registration, two stores and callback prefix."""

from pathlib import Path
import re

from accessors import observations
from due_select import compile_expanded, declaration
from flags import direct_members, unique
from k1 import require
from lift_libuv import digest, inputs
from move_clients import text
from read import invoke, sha256


PROBE = b"""
_Static_assert((unsigned char)-1 == 255 && sizeof(void *) == 8, "x86-64");
_Static_assert(__builtin_types_compatible_p(__typeof__(&uv_loop_init), int (*)(uv_loop_t *)), "loop");
_Static_assert(__builtin_types_compatible_p(__typeof__(&uv_async_init),
                int (*)(uv_loop_t *, uv_async_t *, uv_async_cb)), "init");
_Static_assert(__builtin_types_compatible_p(__typeof__(&uv__work_done), uv_async_cb), "done");
_Static_assert(__builtin_types_compatible_p(uv_async_cb, void (*)(uv_async_t *)), "callback");
_Static_assert(__builtin_types_compatible_p(__typeof__(&uv_mutex_lock), void (*)(uv_mutex_t *)), "lock");
_Static_assert(__builtin_types_compatible_p(__typeof__(&((uv_loop_t*)0)->wq_mutex), uv_mutex_t *), "mutex");
_Static_assert(__builtin_types_compatible_p(__typeof__(&((uv_loop_t*)0)->wq_async), uv_async_t *), "async");
_Static_assert(__builtin_types_compatible_p(__typeof__(&((uv_handle_t*)0)->loop), uv_loop_t **), "handle");
_Static_assert(__builtin_types_compatible_p(__typeof__(&((uv_async_t*)0)->loop), uv_loop_t **), "back");
_Static_assert(__builtin_types_compatible_p(__typeof__(&((uv_async_t*)0)->async_cb), uv_async_cb *), "field");
__attribute__((used, aligned(8), section(".hprobe")))
const unsigned long long heather_owner[] = {
    sizeof(uv_loop_t), _Alignof(uv_loop_t),
    sizeof(uv_async_t), _Alignof(uv_async_t),
    sizeof(uv_mutex_t), _Alignof(uv_mutex_t),
    sizeof(uv_handle_t), _Alignof(uv_handle_t),
    sizeof(uv_loop_t *), _Alignof(uv_loop_t *),
    sizeof(uv_async_cb), _Alignof(uv_async_cb),
    __builtin_offsetof(uv_loop_t, wq_mutex), __builtin_offsetof(uv_loop_t, wq_async),
    __builtin_offsetof(uv_handle_t, loop), __builtin_offsetof(uv_async_t, loop),
    __builtin_offsetof(uv_async_t, async_cb)
};
"""
KEYS = ("loopSize loopAlign asyncSize asyncAlign mutexSize mutexAlign handleSize handleAlign "
        "pointerSize pointerAlign codeSize codeAlign mutex member alias back callback").split()
PREFIX = re.compile(rb"\bvoid\s+uv__work_done\(uv_async_t\*\s*handle\)\s*\{[^{}]*?"
                    rb"\b(loop\s*=\s*\(\(uv_loop_t\s*\*\)\s*\(\(char\s*\*\)\s*\(handle\)\s*-[^;]+;)"
                    rb"\s*uv_mutex_lock\(&loop->wq_mutex\);")


def locate(data, key):
    """Select whole statements. The independent grammar checks their tokens."""
    def one(pattern, desc):
        return unique(re.finditer(pattern, data), desc).span()

    if key == "loop":
        return {"register": one(rb"\berr\s*=\s*uv_async_init\(loop,\s*&loop->wq_async,\s*uv__work_done\);",
                                "registration")}
    if key == "async":
        signature = one(rb"\bint uv_async_init\(uv_loop_t\* loop, uv_async_t\* handle, uv_async_cb async_cb\) \{",
                        "async initializer")
        store = one(rb"\(\(uv_handle_t\*\)\s*handle\)->loop\s*=\s*\(loop\);", "back pointer store")
        save = one(rb"\bhandle->async_cb\s*=\s*async_cb;", "callback store")
        require(signature[1] <= store[0] < store[1] <= save[0], "unexpected store order")
        return dict(signature=signature, store=store, save=save)
    m = unique(PREFIX.finditer(data), "entry through the mutex call")
    return {"prefix": m.span(), "assignment": m.span(1)}


def fields(data):
    result = {}
    for ty, spec in [
        (b"uv_loop_t", [("member", b"wq_async", b"uv_async_t"), ("mutex", b"wq_mutex", b"uv_mutex_t")]),
        (b"uv_async_t", [("back", b"loop", rb"uv_loop_t\s*\*"), ("callback", b"async_cb", b"uv_async_cb")]),
        (b"uv_handle_t", [("alias", b"loop", rb"uv_loop_t\s*\*")]),
    ]:
        alias, start = declaration(data, ty)
        result[ty.decode()] = alias
        for name, member, spelling in spec:
            result[name] = unique(direct_members(data, start, member, spelling), name).span()
    result["uv_async_cb"] = unique(re.finditer(rb"typedef void\s+\(\*uv_async_cb\)[^;]+;", data), "type").span()
    return result


def change(data, spans):
    """Preserve every byte outside the owner assignment and the line count."""
    lo, hi = spans["assignment"]
    start, end = spans["prefix"]
    edit = b"loop = handle->loop;" + b"\n" * data[lo:hi].count(b"\n")
    changed = data[:lo] + edit + data[hi:]
    return changed, (start, end + len(changed) - len(data))


def sources(folder, unit, key):
    expansion = invoke(unit["preprocess"], cwd=unit["build"]["directory"])
    require(sha256(expansion) == unit["input_sha256"], f"changed preprocessor output for {key}")
    spans = {**fields(expansion), **locate(expansion, key)}
    folder.mkdir()
    probe = observations(folder, unit, expansion, PROBE, len(KEYS))
    layout = dict(zip(KEYS, probe["values"]))
    obj = Path(unit["object"])
    path = folder / "original.i"
    path.write_bytes(expansion)
    rebuilt, cmd = compile_expanded(unit, path)
    section = text(obj, folder)
    require(text(rebuilt, folder) == section, f"original .text differs in {key}")
    result = dict(source=unit["source"], source_sha256=unit["source_sha256"], std=unit["std"],
                  input_sha256=unit["input_sha256"], preprocess=unit["preprocess"], compile=cmd,
                  object=str(obj), object_sha256=unit["object_sha256"], text_sha256=section,
                  rebuilt_sha256=digest(rebuilt), spans=spans, probe=probe)
    selected = {k: expansion[slice(*span)] for k, span in spans.items()}
    if key == "pool":
        edited, interval = change(expansion, spans)
        alt = folder / "changed.i"
        alt.write_bytes(edited)
        replacement, command = compile_expanded(unit, alt)
        selected["replacement"] = edited[slice(*interval)]
        result["edit"] = dict(span=interval, input_sha256=sha256(edited), compile=command,
                              object=str(replacement), object_sha256=digest(replacement),
                              text_sha256=text(replacement, folder))
    result["slices"] = {k: sha256(v) for k, v in selected.items()}
    return layout, selected, result


def collect(cc, inventory):
    saved = digest(inventory)
    profile, group, units = inputs(cc.source, inventory)
    win = profile == "mingw"
    require(win == bool(cc.suffix) and group == "1 " + cc.name, "different libuv profile")
    objects = dict(units)
    cc.dest.mkdir(parents=True)
    record = dict(compiler=cc.name, profile=profile, inventory_sha256=saved, units={})
    slices = {}
    for key, name in [("loop", "win/core.c" if win else "unix/loop.c"),
                      ("async", "win/async.c" if win else "unix/async.c"), ("pool", "threadpool.c")]:
        layout, snippets, entry = sources(cc.dest / key, objects[name][1], key)
        require(layout == record.setdefault("layout", layout), "inconsistent measured layouts")
        for k, v in snippets.items():
            require(v == slices.setdefault(k, v), f"inconsistent spelling of {k}")
        record["units"][key] = entry
    require(saved == digest(inventory), "changed audit")
    return record, slices, objects
