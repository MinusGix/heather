#!/usr/bin/env python3
"""Recompile private copies of uv-common.i with one getter declaration change.

Accept only trusted, local resize.py builds. Reuse their recorded compiler,
linker and runner commands. The experimental Windows declaration promises
more than the original header. Do not use that declaration in production.
"""

import argparse
import json
from pathlib import Path
import shutil
import subprocess

from errno_proof import lookup, measure
from k1 import ROOT, require
from linked_image import Image, listing
from read import invoke, sha256
from resize import source, tag
from resize_build import SOURCE, symbols

ATTRIBUTE = b" __attribute__ ((__const__))"


def change(data, row):
    decl = row["free"]["declaration"].encode("ascii")
    require(data.count(decl) == 1 and decl.endswith(b";"), "expected the recorded getter declaration once")
    windows = row["profile"] == "mingw"
    require(decl.count(ATTRIBUTE) == int(not windows), "unexpected getter attributes")
    edited = decl[:-1] + ATTRIBUTE + b";" if windows else decl.replace(ATTRIBUTE, b"")
    return data.replace(decl, edited), edited.decode("ascii")


def linked(path, profile, driver, changed):
    win = profile == "mingw"
    gcc = driver == "gcc"
    image = Image(path, profile)
    address, _ = symbols(image)
    entry = image.address("uv__free")
    getter = lookup(image, win)
    if win:
        size, release = (40 if changed else 42), 30
        references = [16] if changed else [14 if gcc else 17]
    elif changed:
        size, release = (39, 25) if gcc else (36, 22)
        references = [release - 11, release + 5]
    else:
        size, release = (35, 27) if gcc else (34, 26)
        references = [12]
    offset, raw = image.block(entry, size, b"CODE")

    def delta(i):
        return int.from_bytes(raw[i - 4:i], "little", signed=True)

    require(raw[-1] == 0xc3 and raw[release - 6:release - 4] == b"\xff\x15"
            and entry + release + delta(release) == address + 24, "unexpected callback or return")
    for end in references:
        require(entry + end + delta(end) == getter, "unexpected getter reference")
    steps = listing(path, entry, raw)
    calls = [line["offset"] for line in steps if line["instruction"].startswith("call")]
    if win and not changed:
        expected = [17, 24, 30]
        reg = b"\xff\xd6" if gcc else b"\xff\xd7"
        require(raw[17:19] == reg == raw[30:32], "expected the two calls through the import register")
    elif win:
        expected = [10, 24]
        require(raw[10:12] == b"\xff\x15", "expected the call through the import cell")
    else:
        expected = sorted([end - 5 for end in references] + [release - 6])
        require(all(raw[end - 5] == 0xe8 for end in references), "expected a direct call to the PLT")
    require(calls == expected, "different call boundaries")
    return {"binary": image.identity(), "entry": entry, "offset": offset, "bytes": raw.hex(),
            "address": address, "getter": getter, "references": references, "release": release, "calls": calls}


def trial(row, dest, data, archive, changed):
    dest.mkdir()
    copied = dest / archive.name
    unit = dest / "uv-common.i"
    unit.write_bytes(data)
    obj = dest / Path(row["object"]).name
    args = row["build"]["arguments"]
    require(args[-4] == "-o" and args[-2:] == ["-c", row["unit"]], "unexpected compile command")
    # The expansion contains all headers, command-line macro results
    # and line markers. Keep the target, optimization and language flags.
    flags = [x for x in args[:-4] if not x.startswith(("-D", "-I", "@"))]
    compile_unit = [*flags, "-o", str(obj), "-c", str(unit)]
    invoke(compile_unit)
    shutil.copyfile(archive, copied)
    invoke(["ar", "rcs", copied, obj])
    require(invoke(["ar", "t", copied]).splitlines().count(obj.name.encode()) == 1
            and invoke(["ar", "p", copied, obj.name]) == obj.read_bytes(), "archive member mismatch")
    exe = dest / Path(row["binary"]["image"]).name
    command = row["command"]
    require(command[-2] == "-o" and command.count(str(archive)) == 1, "unexpected link command")
    link = [str(copied) if a == str(archive) else a for a in command[:-1]] + [str(exe)]
    execute = [*row["execute"][:-1], str(exe)]
    invoke(link)
    transcript = invoke(execute)
    require(sha256(transcript) == row["trials_sha256"], "different runtime results")
    (dest / "trials.txt").write_bytes(transcript)
    result = linked(exe, row["profile"], row["driver"], changed)
    result.update(input_sha256=sha256(data), compile=compile_unit, link=link, execute=execute,
                  trials_sha256=sha256(transcript), object_sha256=sha256(obj.read_bytes()),
                  archive_sha256=sha256(copied.read_bytes()))
    return result


def build(folder, row, out):
    name = tag(row)
    dest = out / name
    dest.mkdir()
    windows = row["profile"] == "mingw"
    old = folder / row["driver"]
    image = Image(old / ("client.exe" if windows else "client"), row["profile"])
    require(row["source_sha256"] == SOURCE and measure(old, row, image) == row["free"], "changed original")
    archive, = [Path(arg) for arg in row["command"] if Path(arg).name == "libuv.a"]
    require(sha256(archive.read_bytes()) == row["archive_sha256"], "changed original library")
    require(sha256((old / "client.i").read_bytes()) == row["zeroed"]["expansion_sha256"], "changed client")
    data = (old / "unit.i").read_bytes()
    fn = source(folder, row, "uv__free")
    edited, declaration = change(data, row)
    require(data.count(fn) == edited.count(fn) == 1, "expected the same free definition")
    first = trial(row, dest / "same", data, archive, False)
    for field in ("entry", "bytes", "getter"):
        require(first[field] == row["free"][field], f"control failed to reproduce {field}")
    require(first["address"] == row["address"], "control moved the allocator table")
    second = trial(row, dest / "changed", edited, archive, True)
    print(name, "getter calls", len(first["calls"]) - 1, "to", len(second["calls"]) - 1,
          "with identical trials", flush=True)
    return {"source_sha256": sha256(fn), "original": row["binary"], "declaration": row["free"]["declaration"],
            "edited": declaration, "same": first, "changed": second}


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("linux", type=Path)
    cli.add_argument("windows", type=Path)
    cli.add_argument("--out", type=Path, required=True)
    opt = cli.parse_args()
    if Path.cwd() != ROOT:
        cli.error("run from the Heather repository root")
    try:
        out = opt.out
        out.mkdir(parents=True)
        cases = {}
        for folder, target in ((opt.linux, "linux"), (opt.windows, "mingw")):
            rows = json.loads((folder / "receipt.json").read_bytes())["rows"]
            require([(r["profile"], r["driver"]) for r in rows] == [(target, "gcc"), (target, "clang")],
                    "expected both drivers for this platform")
            for row in rows:
                cases[tag(row)] = build(folder, row, out)
        (out / "receipt.json").write_text(json.dumps(cases, indent=2) + "\n")
    except (OSError, ValueError, KeyError, RuntimeError, subprocess.SubprocessError) as error:
        cli.error(str(error))


if __name__ == "__main__":
    main()
