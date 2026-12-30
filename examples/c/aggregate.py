#!/usr/bin/env python3
"""Check the same by-value return across libuv's GCC and Clang builds.

Use trusted libuv.py outputs, the original source tree and the same
drivers. The Windows comparison executes its clients under Wine.
"""

import argparse
import json
from pathlib import Path
import re
import subprocess

from accessors import observations
from audit import symbols
from footprint import hints
from k1 import HERE, ROOT, require
from leaves import definition, offsets
from libuv import Build
import object_tables
from read import invoke, sha256
from resize_build import common_unit

FILES = HERE / "aggregate"
NAME = "uv_buf_init"
BODY = re.compile(rb"uv_buf_t\s+(?P<name>uv_buf_init)\s*\([^;{}()]*\)\s*\{[^{}]*\}")
RECORD = rb"\btypedef\s+struct\s+uv_buf_t\s*\{[^{}]*\}\s*uv_buf_t\s*;"


def select(unit, expanded, gcc):
    alias = b"size_t" if unit["profile"] == "linux" else b"ULONG"
    declaration = rb"\btypedef\s+[^;\n{}]*?\b" + alias + rb"\s*;"
    fn, = [f for f in unit["definitions"] if f["function"] == NAME]
    span = definition(fn, offsets(unit, expanded, (BODY,)) if gcc else {})
    require(span, f"no unambiguous definition of {NAME}")
    terms = {}
    for kind, pattern in [("alias", declaration), ("record", RECORD)]:
        match, = re.finditer(pattern, expanded)
        terms[kind] = match.span()
    require(terms["alias"][1] <= terms["record"][0] and terms["record"][1] <= span[0],
            "expected typedefs in source order before the definition")
    return {**terms, "definition": span}


def code(unit, windows):
    path = Path(unit["object"])
    obj = path.read_bytes()
    table = symbols(path)
    sym = table[NAME]
    require(sym["binding"] == "T", "expected a global function")
    at = sym["offset"]
    start, size = (object_tables.coff(obj) if windows else object_tables.elf(obj))[2:4]
    limit = (min([size, *(s["offset"] for s in table.values() if s["offset"] > at)]) if windows
             else at + sym["size"])
    dis = hints(path)
    lines = []
    pos = at
    while pos < limit and len(lines) < 16:
        raw, desc = dis[pos]
        lines.append(raw)
        pos += len(raw)
        if desc == "ret":
            break
    require(lines and desc == "ret" and pos <= limit and (windows or pos == limit), "unexpected return boundary")
    require(b"".join(lines) == obj[start + at:start + pos], "different .text bytes")
    order = None
    if windows:
        # A hint only. The proof runs the instructions and checks both
        # stores, the return register, the stack and untouched bytes.
        order = "length_first" if "%r8d," in dis[at + len(lines[0])][1] else "base_first"
    return {"start": at, "file_offset": start + at, "lines": [x.hex() for x in lines], "order": order}


def collect(b, out, windows):
    profile = "mingw" if windows else "linux"
    directory = out / (profile + "_" + b.name)
    directory.mkdir()
    unit, expanded = common_unit(b, directory, profile)
    selected = select(unit, expanded, not b.clang)
    parts = {}
    for key, span in selected.items():
        data = expanded[slice(*span)]
        (directory / (key + ".i")).write_bytes(data)
        parts[key] = {"span": list(span), "sha256": sha256(data)}
    measured = observations(directory, unit, expanded, (FILES / "probe.inc").read_bytes(), 7)
    return {"tag": directory.name, "driver": b.name, "profile": profile, "proof_inputs": parts,
            **{k: unit[k] for k in ("build", "std", "source", "source_sha256", "preprocess", "input_sha256",
                                    "object", "object_sha256")},
            "archive": str(b.library), "archive_sha256": sha256(b.library.read_bytes()),
            "code": code(unit, windows), "probe": measured}


def clients(out, builds, rows):
    results = []
    source = FILES / "caller.c"
    for caller in builds:
        for b, row in zip(builds, rows, strict=True):
            dest = out / row["tag"]
            exe = dest / ("from-" + caller.name + caller.suffix)
            require(sha256(b.library.read_bytes()) == row["archive_sha256"], "changed library")
            args = list(map(str, [caller.cc, *caller.flags, "-std=gnu11", "-O2", "-fno-strict-aliasing",
                                  "-I", caller.source / "include", source, b.library, *caller.link,
                                  *caller.libraries, "-o", exe]))
            invoke(args)
            run = [*caller.runner, str(exe)]
            count = int(invoke(run).strip())
            require(count == 34 * (2 * 65536 + 4), "unexpected number of calls")
            results.append({"caller": caller.name, "library": row["tag"], "client_sha256": sha256(source.read_bytes()),
                            "link": args, "image_sha256": sha256(exe.read_bytes()), "run": run, "calls": count})
            print(row["tag"], "from", caller.name, count, "field pairs agree", flush=True)
    return results


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("libuv", type=Path, help="original libuv 1.52.1 tree")
    cli.add_argument("--linux", type=Path, help="trusted libuv.py Linux output")
    cli.add_argument("--windows", type=Path, help="trusted libuv.py Windows output, runs Wine")
    cli.add_argument("--sysroot", type=Path, help="x86_64-w64-mingw32 sysroot for Windows Clang")
    cli.add_argument("--out", type=Path, required=True, help="new output directory")
    cli.add_argument("--prove", action="store_true", help="check actual source and objects, replay each proof")
    cli.add_argument("--controls", action="store_true", help="also check that incorrect claims fail")
    opt = cli.parse_args()
    if Path.cwd() != ROOT:
        cli.error("run from the Heather root")
    if not (opt.linux or opt.windows) or bool(opt.windows) != bool(opt.sysroot):
        cli.error("provide --linux DIR and/or --windows DIR --sysroot DIR")
    if opt.controls and not opt.prove:
        cli.error("use --controls with --prove")
    try:
        out = opt.out
        out.mkdir(parents=True)
        rows, tests = [], []
        for windows, root in [(False, opt.linux), (True, opt.windows)]:
            if root:
                setup = argparse.Namespace(libuv=opt.libuv, out=root, windows=windows, sysroot=opt.sysroot)
                builds = [Build(setup, clang) for clang in (False, True)]
                group = [collect(b, out, windows) for b in builds]
                tests.extend(clients(out, builds, group))
                rows.extend(group)
        require(len({r["proof_inputs"]["definition"]["sha256"] for r in rows}) == 1, "different C definitions")
        report = {"rows": rows, "tests": tests}
        receipt = out / "receipt.json"
        receipt.write_text(json.dumps(report, indent=2) + "\n")
        if opt.prove:
            from aggregate_proof import prove
            report["proofs"] = prove(out, rows, opt.controls)
            receipt.write_text(json.dumps(report, indent=2) + "\n")
    except (OSError, ValueError, RuntimeError, KeyError, subprocess.SubprocessError) as error:
        cli.error(str(error))


if __name__ == "__main__":
    main()
