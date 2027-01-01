#!/usr/bin/env python3
"""Check a two-store edit in libuv's preprocessed headers and actual objects."""

import argparse
import json
from pathlib import Path
import re
import subprocess
from types import SimpleNamespace

from k1 import ROOT, require
from lift_libuv import digest, save
from queue_evidence import definitions
from read import invoke, sha256
import record_build
import record_edits
import queue_return

# Retain the inline body without modifying the installed headers.
CLIENT = b"""#include "uv.h"
#include "queue.h"
_Static_assert(sizeof(struct uv__queue) == 16, "size");
_Static_assert(_Alignof(struct uv__queue) == 8, "alignment");
_Static_assert(__builtin_offsetof(struct uv__queue, next) == 0, "next");
_Static_assert(__builtin_offsetof(struct uv__queue, prev) == 8, "prev");
void (*const retain_queue_init)(struct uv__queue *) = uv__queue_init;
"""


def extract(data):
    positions = definitions(data, ["init"])
    node = data[slice(*positions["node"])]
    function = data[slice(*positions["init"])]
    return node + b"\n\n" + function + b"\n", positions


def swap(data):
    """Exchange the only two statements. Preserve every other byte."""
    _, bounds = extract(data)
    start, end = bounds["init"]
    lines = list(re.compile(rb"(?m)^[ \t]+[^\n{};]+;[ \t]*$").finditer(data, start, end))
    require(len(lines) == 2, "expected two lines with one statement each")
    a, b = lines
    return data[:a.start()] + b[0] + data[a.end():b.start()] + a[0] + data[b.end():]


def build(args, key, sources):
    root = args.libuv.resolve()
    cc = record_build.command(key)
    version = invoke([cc[0], "--version"]).decode().splitlines()[0]
    if key == "mingw-clang" and args.sysroot:
        cc.append("--sysroot=" + str(args.sysroot.resolve()))
    flags = [*cc, "-O2", "-std=gnu11"]
    pp = [*flags, "-E", "-P", "-x", "c", "-I", str(root / "include"), "-I", str(root / "src"), "-"]
    original = invoke(pp, CLIENT)
    changed = swap(original)
    require(changed != original and swap(changed) == original, "exchange did not invert")
    units = {}
    for side, data in [("before", original), ("after", changed)]:
        text, spans = extract(data)
        require(sources.setdefault(side, text) == text, f"different expanded {side} definitions for {key}")
        path = args.out / f"{key}-{side}.i"
        path.write_bytes(data)
        obj = path.with_suffix(".o")
        command = [*flags, "-c", "-x", "cpp-output", "-", "-o", str(obj)]
        invoke(command, data)
        units[side] = dict(compile=command, input=path.name, input_sha256=sha256(data), spans=spans,
                           source_sha256=sha256(text), object=obj.name, object_sha256=digest(obj))
    return dict(preprocess=pp, version=version, units=units)


def verify(out, builds):
    """Check that the published inputs still describe the same experiment."""
    checked = json.loads((out / "proof/report.json").read_bytes())
    objects = {Path(x["path"]).name: x["symbol"]["object_sha256"] for x in checked["objects"]}
    for build in builds.values():
        expanded = {}
        for side, unit in build["units"].items():
            data = (out / unit["input"]).read_bytes()
            expanded[side] = data
            text, spans = extract(data)
            require(unit["input_sha256"] == sha256(data) and unit["spans"] == spans, "different expansion or spans")
            require(unit["source_sha256"] == checked["inputs"][side] == sha256(text)
                    and text == (out / f"{side}.c").read_bytes(), "different source")
            obj = unit["object"]
            require(unit["object_sha256"] == digest(out / obj) == objects[obj], "different object")
        require(swap(expanded["before"]) == expanded["after"], "a second change in the compiler input")
    require((out / "client.c").read_bytes() == CLIENT, "different client")
    return dict(checked=digest(out / "proof/report.json"), objects=len(objects), rejected=len(checked["rejected"]))


def run(args):
    out = args.out
    require(Path.cwd() == ROOT and out.resolve().is_relative_to(ROOT) and not out.exists(),
            "run at the checkout root with a fresh output directory")
    headers = [args.libuv / name for name in ["include/uv.h", "src/queue.h"]]
    stamps = {str(p): digest(p) for p in headers}
    out.mkdir()
    (out / "client.c").write_bytes(CLIENT)
    models = ["lp64", "llp64"] if args.model == "both" else [args.model]
    sources = {}
    # Without the Windows SDK, the MSVC triple only compiles the extracted files.
    builds = {key: build(args, key, sources) for key in record_build.selected(["all"], models) if key != "clang-msvc"}
    for side, text in sources.items():
        (out / f"{side}.c").write_bytes(text)
    objects = [out / item["object"] for b in builds.values() for item in b["units"].values()]
    extra = ["clang-msvc"] if "llp64" in models else []
    record_edits.run(SimpleNamespace(before=out / "before.c", after=out / "after.c", out=out / "proof",
                                    model=args.model, compile=extra, opt="O2", object=objects, require_both=True,
                                    controls=args.controls),
                     application=queue_return)
    results = verify(out, builds)
    require(stamps == {str(p): digest(p) for p in headers}, "libuv changed during compilation")
    save(out / "report.json", dict(headers=stamps, client=sha256(CLIENT), builds=builds,
                                   extracted_only=extra, **results))
    print(f"Checked {len(objects)} full-header builds and {results['objects'] - len(objects)} excerpt builds.")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("libuv", type=Path, help="libuv source checkout")
    cli.add_argument("--out", required=True, type=Path)
    cli.add_argument("--model", choices=["both", "lp64", "llp64"], default="both")
    cli.add_argument("--sysroot", type=Path, help="optional MinGW sysroot for Clang")
    cli.add_argument("--controls", action="store_true")
    try:
        run(cli.parse_args())
    except (OSError, RuntimeError, KeyError, ValueError, IndexError, subprocess.SubprocessError) as exc:
        cli.exit(1, f"{exc}\n")


if __name__ == "__main__":
    main()
