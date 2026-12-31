#!/usr/bin/env python3
"""Keep the exact expanded pointer-byte probes, object files and optional Cerberus outcomes."""

import argparse
from collections import Counter
import os
from pathlib import Path
import subprocess

from k1 import HERE, ROOT, require
from lift_input import ordinary
from lift_libuv import digest, save
from read import invoke, sha256


SOURCE = HERE / "representation/byte.c"
CASES = ("copy", "xor", "unsigned-add", "signed-add", "signed-sub", "select")
MODES = {"default": [], "PNVI": ["--switches=PNVI"], "PNVI_ae": ["--switches=PNVI_ae"],
         "PNVI_ae_udi": ["--switches=PNVI_ae_udi"], "iso": ["--iso"]}


def profiles(windows):
    clang = os.environ.get("CLANG", "clang")
    yield "gcc", "linux", [os.environ.get("GCC", "gcc")]
    yield "clang", "linux", [clang]
    if windows:
        yield "mingw", "windows", [os.environ.get("MINGW_CC", "x86_64-w64-mingw32-gcc")]
        yield "clang-gnu", "windows", [clang, "--target=x86_64-w64-windows-gnu"]
        yield "clang-ms", "windows", [clang, "--target=x86_64-pc-windows-msvc"]


def variants():
    for k, case in enumerate(CASES):
        for i in range(8):
            yield f"{case}-{i}", [f"-DCASE={k}", f"-DINDEX={i}"]


def build(folder, target, cc):
    rows = {}
    for key, args in variants():
        d = folder / key
        d.mkdir(parents=True)
        row = rows[key] = {}
        for opt in ("-O0", "-O2", "-O3"):
            # Preprocess under this optimization setting too. Compile that same file.
            dest = d / opt[1:]
            dest.mkdir()
            src, obj = dest / "byte.i", dest / "byte.o"
            flags = [*cc, "-std=c11", opt]
            src.write_bytes(invoke([*flags, "-E", "-P", *args, SOURCE]))
            first = digest(src)
            invoke([*flags, "-c", "byte.i", "-o", "byte.o"], cwd=dest)
            require(digest(src) == first, "source changed while compiling")
            data = obj.read_bytes()
            tables, start, length, local = ordinary(data, "probe", target)
            require(not local, "expected an external function")
            at = tables[2] + start
            text = data[at:at + length]
            require(len(text) == length, "truncated text interval")
            row[opt] = dict(input=first, object=sha256(data), start=start, interval=text.hex())
    return dict(target=target, compiler=cc, version=invoke([*cc, "--version"]).decode().splitlines()[0], rows=rows)


def interpret(folder):
    folder.mkdir()
    cerb = os.environ.get("CERBERUS", "cerberus")
    results = {}
    for key, args in variants():
        row = results[key] = {}
        for mode, switches in MODES.items():
            cmd = [cerb, "--std=c11", "--batch", "--exec", "--mode=exhaustive", *switches,
                   "-DCLIENT", *args, SOURCE]
            result = subprocess.run(cmd, capture_output=True, text=True, timeout=90)
            out = result.stdout + result.stderr
            (folder / f"{key}-{mode}.txt").write_text(out)
            lines = [s for s in out.splitlines() if s.startswith(("Defined ", "Undefined "))]
            require(len(lines) == 1, out)
            line, = lines
            if line == 'Defined {value: "Specified(11)", stdout: "", stderr: "", blocked: "false"}':
                require(result.returncode == 0, out)
                row[mode] = "11"
            elif result.returncode == 1 and line.startswith('Undefined {ub: "UB043_indirection_invalid_value"'):
                row[mode] = "UB043"
            else:
                raise ValueError(f"{key} {mode} gave {out}")
        if key.endswith("-7"):
            core = invoke([cerb, "--std=c11", "--batch", "--pp=core", "-DCLIENT", *args, SOURCE])
            (folder / f"{key}.core").write_bytes(core)
            print(key, Counter(r["default"] for k, r in results.items() if k[:-1] == key[:-1]), flush=True)
    return results


def run(args):
    args.out.mkdir(parents=True)
    original = digest(SOURCE)
    path = args.out / "study.json"
    info = dict(status="collecting", source=original, objects={})
    for name, target, cc in profiles(args.windows):
        build_info = build(args.out / name, target, cc)
        info["objects"][name] = build_info
        for opt in ("-O0", "-O2", "-O3"):
            unique = {r[opt]["interval"] for r in build_info["rows"].values()}
            print(name, opt, len(unique), "distinct symbol intervals", flush=True)
        save(path, info)
    if args.cerberus:
        info["cerberus"] = interpret(args.out / "cerberus")
    require(digest(SOURCE) == original, "probe changed")
    info["status"] = "collected"
    save(path, info)
    print("Recorded compiler observations in", path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--windows", action="store_true", help="also check MinGW GCC and Clang's GNU and MS targets")
    parser.add_argument("--cerberus", action="store_true", help="also execute all eight positions under five settings")
    args = parser.parse_args()
    args.out = args.out.resolve()
    if Path.cwd() != ROOT or args.out.exists() or not args.out.is_relative_to(ROOT):
        parser.error("run from the project root with a new output directory")
    try:
        run(args)
    except (ValueError, RuntimeError, OSError, subprocess.SubprocessError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
