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

from errno_proof import certificate, lookup, measure
from k1 import ROOT, require
from linked_image import Image, listing
from read import invoke, sha256
from resize import proof, prove, restore, source, tag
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
            "address": address, "getter": getter, "references": references, "release": release, "calls": calls,
            "delta": delta(references[0]), "relative": delta(release), "handler": image.address("release")}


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
    check_original(row, first)
    second = trial(row, dest / "changed", edited, archive, True)
    print(name, "getter calls", len(first["calls"]) - 1, "to", len(second["calls"]) - 1,
          "with identical trials", flush=True)
    return {"source_sha256": sha256(fn), "original": row["binary"], "declaration": row["free"]["declaration"],
            "edited": declaration, "same": first, "changed": second}


def module(folder, rows, cases):
    body = ["import examples::c::errno::choice;", restore(rows, folder), "namespace C::Errno::Observed {"]
    for row in rows:
        key = tag(row)
        changed = cases[key]["changed"]
        body += certificate(key, {**row, "address": changed["address"], "free": changed}, edited=True)
        for mode, suffix in [("same", ""), ("changed", "_edited")]:
            twice = len(cases[key][mode]["calls"]) == 3
            form = key + suffix + "_form"
            args = f"{form}, {str(twice).lower()}"
            body.append(f"    theorem {key}{suffix}_choice: Choice({args}) {{ choice({args}, Refl()) }}")
    return "\n\n".join(body) + "\n}\n"


def check_original(row, first):
    for field in ("entry", "bytes", "getter", "handler", "delta", "relative"):
        require(first[field] == row["free"][field], f"control failed to reproduce {field}")
    require(first["address"] == row["address"], "control moved the allocator table")


def verify(folder, rows, out):
    """Re-read the evidence, without executing any build commands from the manifest."""
    result = json.loads((out / "receipt.json").read_bytes())
    cases = result["cases"]
    for row in rows:
        key = tag(row)
        case = cases[key]
        old = folder / row["driver"]
        data = (old / "unit.i").read_bytes()
        require(sha256(data) == row["expansion_sha256"], "different original expansion")
        exe = "client.exe" if row["profile"] == "mingw" else "client"
        image = Image(old / exe, row["profile"])
        require(row["source_sha256"] == SOURCE and measure(old, row, image) == row["free"]
                and case["original"] == image.identity(), "different original client")
        edited, decl = change(data, row)
        fn = source(folder, row, "uv__free")
        require(case["declaration"] == row["free"]["declaration"] and case["edited"] == decl
                and edited.count(fn) == data.count(fn) == 1 and case["source_sha256"] == sha256(fn),
                "changed getter declaration or function text")
        for mode, unit in [("same", data), ("changed", edited)]:
            dest = out / key / mode
            trial = case[mode]
            require((dest / "uv-common.i").read_bytes() == unit and sha256(unit) == trial["input_sha256"],
                    "changed controlled expansion")
            require(sha256((dest / "trials.txt").read_bytes()) == trial["trials_sha256"] == row["trials_sha256"],
                    "changed control transcript")
            require(sha256((dest / "libuv.a").read_bytes()) == trial["archive_sha256"]
                    and sha256((dest / Path(row["object"]).name).read_bytes()) == trial["object_sha256"],
                    "changed controlled archive or object")
            reading = linked(dest / exe, row["profile"], row["driver"], mode == "changed")
            require(all(trial[k] == v for k, v in reading.items()), "changed controlled measurement")
        check_original(row, case["same"])
    name = rows[0]["profile"]
    count = proof(out, name, module(folder, rows, cases), result["proofs"][name])
    return cases, count


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("linux", type=Path)
    cli.add_argument("windows", type=Path)
    cli.add_argument("--out", type=Path, required=True)
    cli.add_argument("--prove", action="store_true", help="check and replay both choices for every build")
    opt = cli.parse_args()
    if Path.cwd() != ROOT:
        cli.error("run from the Heather repository root")
    try:
        out = opt.out
        out.mkdir(parents=True)
        cases, proofs = {}, {}
        for folder, target in ((opt.linux, "linux"), (opt.windows, "mingw")):
            rows = json.loads((folder / "receipt.json").read_bytes())["rows"]
            require([(r["profile"], r["driver"]) for r in rows] == [(target, "gcc"), (target, "clang")],
                    "expected both drivers for this platform")
            for row in rows:
                cases[tag(row)] = build(folder, row, out)
            if opt.prove:
                proofs[target] = prove(out, target, module(folder, rows, cases))
        (out / "receipt.json").write_text(json.dumps(dict(cases=cases, proofs=proofs), indent=2) + "\n")
    except (OSError, ValueError, KeyError, RuntimeError, subprocess.SubprocessError) as error:
        cli.error(str(error))


if __name__ == "__main__":
    main()
