#!/usr/bin/env python3
"""Run against a trusted zlib 1.3.2 source tree, CMake and glibc on Linux x86-64."""

import argparse
import json
import os
from pathlib import Path
import random
import shutil
import subprocess
import tempfile

from check import (HERE, ROOT, CACHE, ZLIB_SOURCE, check, compilers, drivers, heather, require, run_windows,
                   zlib_bodies, zlib_fixture)
from compile_commands import Compilation, profile
from read import invoke, parse, sha256


def cases(long_bits=64):
    """The public wrapper takes and returns uLong. The other call uses size_t."""
    limit = (1 << 64) - 1
    cap = (1 << long_bits) - 1

    def answer(n, bound):
        return min(bound, n + n // 4096 + n // 16384 + n // 33554432 + 13)

    points = {0, limit, *(1 << i for i in range(64))}
    for bound in sorted({cap, limit}):
        lo, hi = 0, bound
        while lo < hi:
            m = (lo + hi) // 2
            if answer(m, bound) < bound:
                lo = m + 1
            else:
                hi = m
        require(answer(lo - 1, bound) < bound == answer(lo, bound), "bad saturation threshold")
        print("First input saturating at", bound, "is", lo, flush=True)
        points.add(lo)
    values = {p + d for p in points for d in range(-16, 17) if 0 <= p + d <= limit}
    rng = random.Random(123)
    values.update(rng.getrandbits(64) for _ in range(32768))
    return "".join(f"{n} {answer(n, limit)} {answer(n & cap, cap)}\n" for n in sorted(values))


def audit(tmp, source, build, expected, callee):
    """Check every build entry for compress.c, including the static and shared variants."""
    db = build / "compile_commands.json"
    path = source / "compress.c"
    rows = json.loads(db.read_bytes())
    count = 0
    for i, row in enumerate(rows):
        if (Path(row["directory"]) / row["file"]).resolve() != path:
            continue
        job = Compilation.select(db, path, i)
        target, std = profile(invoke(job.probe, b"", job.directory))
        require(expected == target, (target, expected))
        info = {}
        tree = parse(path, target, std, receipt=info, build=job)
        functions = zlib_bodies(tree, target)
        require(functions["compressBound_z"] == callee, "different callee")
        zlib_fixture(tmp, functions, target)
        print(build.name, i, target, std, info["input_sha256"], flush=True)
        count += 1
    require(count == 2, "expected both static and shared builds")


def link(tmp, source, build, cc, data):
    """Observe the actual binding in glibc. Equal return values would not establish it."""
    exe = tmp / "z_caller"
    so = build / "libz.so"
    for replace in [False, True]:
        extra = [tmp / "bound.o", "-Wl,--export-dynamic-symbol=compressBound_z"] if replace else []
        subprocess.run([cc, "-std=c17", "-O2", "-Wall", "-Wextra", "-Werror", "-I", tmp,
                        "-I", build, "-I", source, HERE / "zlib_caller.c", *extra, so, "-o", exe],
                       check=True)
        env = {**os.environ, "LD_LIBRARY_PATH": str(build), "LD_DEBUG": "bindings", "LC_ALL": "C"}
        env.pop("LD_DEBUG_OUTPUT", None)
        run = subprocess.run([exe], env=env, capture_output=True, input=data, text=True, timeout=60)
        require(run.returncode == 0, run.stderr[-2000:])
        require(run.stdout.strip() == f"{len(data.splitlines())} pairs passed", run.stdout[-300:])
        bindings = [line for line in run.stderr.splitlines() if "binding file " in line]
        library = str(so) + ".1"
        require(any(f"binding file {exe} " in row and f"to {library} " in row
                    and "symbol `compressBound'" in row for row in bindings),
                f"could not identify {build.name}'s compressBound in glibc bindings")
        called = any(f"binding file {library} " in row and f"to {exe} " in row
                     and "symbol `compressBound_z'" in row for row in bindings)
        print(build.name, "replacement" if replace else "original", run.stdout.strip(),
              "library bound to replacement" if called else "no binding to replacement", flush=True)
    return called


def build_library(source, dest, cc, flags, windows, both=False):
    cmake = os.environ.get("CMAKE", "cmake")
    extra = ["-DCMAKE_SYSTEM_NAME=Windows"] if windows else []
    configure = [cmake, "-G", "Unix Makefiles", "-S", source, "-B", dest,
                 "-DCMAKE_C_COMPILER=" + cc, "-DCMAKE_C_FLAGS=" + flags,
                 "-DCMAKE_EXPORT_COMPILE_COMMANDS=ON", "-DCMAKE_BUILD_TYPE=Release",
                 "-DZLIB_BUILD_TESTING=OFF", *extra]
    targets = ["zlib", "zlibstatic"] if both else ["zlibstatic" if windows else "zlib"]
    for cmd in (configure, [cmake, "--build", dest, "--target", *targets, "-j2"]):
        log = subprocess.run(cmd, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        require(log.returncode == 0, log.stdout[-3000:])


def windows_library(tmp, source, build, cc):
    data = cases(32)
    # Put the exact library from this build next to the PE caller.
    dll = build / "libz.dll"
    shutil.copyfile(dll, tmp / dll.name)
    for name, lib, flags in [("static", "libzs.a", []), ("shared", "libz.dll.a", ["-DZLIB_DLL"])]:
        exe = tmp / f"zlib_{name}.exe"
        subprocess.run([cc, "-std=c17", "-O2", "-Wall", "-Wextra", "-Werror", *flags,
                        "-I", build, "-I", source, HERE / "zlib_caller.c", build / lib,
                        "-o", exe], check=True)
        imports = invoke(["objdump", "-p", str(exe)]).decode().split("DLL Name: ")[1:]
        using = [part for part in imports if part.splitlines()[0] == dll.name]
        require(len(using) == int(name == "shared"), f"{name} has unexpected DLL imports")
        if using:
            symbols = using[0].split()
            require(all(f in symbols for f in ("compressBound", "compressBound_z")), "missing DLL calls")
        run_windows(exe, data)


def experiment(tmp, path, cross, wine):
    source = tmp / "src"
    # CMake can rename zconf.h during configuration. Use a private copy.
    shutil.copytree(path, source, ignore=shutil.ignore_patterns(".git", "build"))
    require(sha256((source / "compress.c").read_bytes()) == ZLIB_SOURCE, "expected zlib 1.3.2")
    callee = zlib_bodies(parse(source / "compress.c"), "linux")["compressBound_z"]
    proof = tmp / "proof.hthr"
    heather("build", HERE / "size.hthr", "--export", "compressBound_z", "--cache", CACHE,
            "--obj", tmp / "bound.o", "--header", tmp / "bound.h", "--proof", proof, seconds=1200)
    check(proof, root=HERE, seconds=1200)
    check(HERE / "replacement.hthr", seconds=600)
    data = cases()
    for name, cc in compilers():
        for flags in ["", "-fsemantic-interposition"]:
            build = tmp / (name + flags)
            build_library(source, build, cc, flags, False)
            audit(tmp, source, build, "linux", callee)
            if link(tmp, source, build, cc, data):
                break
        else:
            raise RuntimeError(f"{cc}: the library did not bind to the replacement even with interposition")
    if cross or wine:
        build = tmp / "mingw"
        cc = drivers()[1][0]
        build_library(source, build, cc, "", True, both=wine)
        audit(tmp, source, build, "mingw", callee)
        if wine:
            windows_library(tmp, source, build, cc)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("source", type=Path)
    cli.add_argument("--mingw", action="store_true", help="also re-import the two cross-build commands")
    cli.add_argument("--wine", action="store_true", help="also call the MinGW static and DLL builds under Wine")
    args = cli.parse_args()
    require(Path.cwd() == ROOT, "run from the repository root")
    (ROOT / "target").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=ROOT / "target") as scratch:
        experiment(Path(scratch), args.source, args.mingw, args.wine)
