#!/usr/bin/env python3
"""Observe the caller's enum conversion with a real libuv getter on x86-64.

Use trusted source and build directories. Never mix different enum widths.
The mixed-toolchain calls exercise a binary interface, not a claim of
type compatibility across C implementations.
"""

import argparse
import csv
import json
from pathlib import Path
import subprocess

from enum_interface import isolate
from k1 import HERE, ROOT
from libuv import Build
from read import sha256


CLIENT = HERE / "enums"
GETTERS = "uv-data-getter-setters.c"


def compile_c(run, compiler, opts, src, obj):
    if compiler == "clang_cl":
        # The CL driver treats an absolute POSIX path as a switch. Both files are in cwd.
        run(*opts, "/c", src.name, "/Fo" + obj.name)
    else:
        run(*opts, "-c", src, "-o", obj)


def measure(directory, run, compiler, opts, short, src):
    """Require the caller's C type independently of both outputs and instruction selection."""
    kind, expected = (("signed_int", "int") if compiler in ("ccomp", "clang_msvc", "clang_cl") else
                      ("unsigned_char", "unsigned char") if short else ("unsigned_int", "unsigned int"))
    probe = directory / f"{compiler}-types.i"
    obj = directory / f"{compiler}-types.o"
    probe.write_bytes(src.read_bytes() + f"""
_Static_assert((unsigned char)-1 == 255 && sizeof(int) == 4, "int");
_Static_assert(_Generic(UV_TIMER, int: 1, default: 0), "enumerator type");
_Static_assert(UV_TIMER == 13 && UV_TIMER > -1, "enumerator comparison");
_Static_assert(sizeof(uv_handle_type) == {1 if short else 4}, "enum width");
_Static_assert(_Generic((uv_handle_type)0, {expected}: 1, default: 0) == 1, "enum type");
_Static_assert(_Generic(uv_handle_get_type((const uv_handle_t *)0), {expected}: 1, default: 0) == 1, "getter");
""".encode())
    compile_c(run, compiler, opts, probe, obj)
    return {"profile": kind, "source": str(src), "source_sha256": sha256(src.read_bytes()),
            "probe_sha256": sha256(probe.read_bytes()), "object_sha256": sha256(obj.read_bytes())}


def getter(source, build):
    path = build.report / "inventory.json"
    unit, = [u for u in json.loads(path.read_bytes()) if u["source"] == str(source)]
    member = Path(unit["object"])
    if (sha256(source.read_bytes()) != unit["source_sha256"] or sha256(member.read_bytes()) != unit["object_sha256"]
            or unit["preprocess"][0] != build.cc or unit["profile"] != ("mingw" if build.runner else "linux")):
        raise ValueError(f"stale libuv build or wrong compiler in {path}")
    return member


def compcert_getter(directory, run, opts, source):
    """Use the exact ccomp input for both code and layout/type assertions."""
    expanded = directory / "ccomp-getters.i"
    probe = directory / "ccomp-layout.i"
    obj = directory / "ccomp-layout.o"
    run(*opts, "-E", source, "-o", expanded)
    run(*opts, "-c", expanded, "-o", "ccomp-getters.o")
    probe.write_bytes(expanded.read_bytes() + b"""
_Static_assert(sizeof(uv_handle_t) == 96 && _Alignof(uv_handle_t) == 8, "record");
_Static_assert(__builtin_offsetof(uv_handle_t, type) == 16, "offset");
_Static_assert(_Alignof(uv_handle_type) == 4 && sizeof(uv_handle_type) == 4, "enum");
_Static_assert(_Generic(&((uv_handle_t *)0)->type, int *: 1, default: 0), "member");
_Static_assert(_Generic(&uv_handle_get_type, int (*)(const uv_handle_t *): 1, default: 0), "function");
""")
    run(*opts, "-c", probe, "-o", obj)
    return {"expanded": str(expanded), "input_sha256": sha256(expanded.read_bytes()),
            "probe_sha256": sha256(probe.read_bytes()), "measurement_sha256": sha256(obj.read_bytes()),
            "values": [96, 8, 16, 4, 4, 1, 4]}


def targets(directory, run, cc, mode, callers, profiles):
    """Keep the input and options identical across the two triples. Also try the CL driver."""
    data, selected = isolate(directory / "clang.i")
    common = directory / "selection.i"
    common.write_bytes(data)
    builds = {
        "clang_gnu": [cc, "--target=x86_64-w64-windows-gnu", *mode],
        "clang_msvc": [cc, "--target=x86_64-pc-windows-msvc", *mode],
        "clang_cl": [cc, "--driver-mode=cl", "--target=x86_64-pc-windows-msvc", "/nologo", "/std:c17", "/O2", "/Zl"],
    }
    for name, flags in builds.items():
        obj = directory / f"{name}-caller.obj"
        compile_c(run, name, flags, common, obj)
        callers[name] = obj
        profiles[name] = {**measure(directory, run, name, flags, False, common), "selected": selected}


def test(opt, short):
    directory = opt.out.resolve() / ("short" if short else "default")
    directory.mkdir()
    invocations = []

    def run(*args, capture=False):
        cmd = list(map(str, args))
        invocations.append(cmd)
        (directory / "commands.json").write_text(json.dumps(invocations, indent=2) + "\n")
        return subprocess.run(cmd, cwd=directory, text=True, stdout=subprocess.PIPE if capture else None,
                              check=True).stdout

    gcc, clang = Build(opt, False), Build(opt, True)
    source = gcc.source / "src" / GETTERS
    mode = ["-std=gnu11", "-O3", "-fno-strict-aliasing"] + (["-fshort-enums"] if short else [])
    include = ["-I", gcc.source / "include"]
    callers, getters, profiles, requests = {}, {}, {}, {}
    for build in (gcc, clang):
        opts = [build.cc, *build.flags, *mode]
        expanded = directory / (build.name + ".i")
        obj = directory / (build.name + "-caller" + build.object)
        run(*opts, *include, "-E", CLIENT / "compare.c", "-o", expanded)
        run(*opts, "-x", "cpp-output", "-c", expanded, "-o", obj)
        callers[build.name] = obj
        profiles[build.name] = measure(directory, run, build.name, opts, short, expanded)
        if opt.build and not short:
            build.report = opt.build.resolve() / build.name / "audit"
            getters[build.name] = getter(source, build)
            requests[build.name] = {"inventory": str(build.report / "inventory.json")}
        else:
            member = directory / (build.name + "-getters" + build.object)
            run(*opts, *include, "-c", source, "-o", member)
            getters[build.name] = member
            commands = directory / (build.name + "-commands.json")
            commands.write_text(json.dumps([{"directory": str(directory), "arguments": invocations[-1],
                                            "file": str(source), "output": str(member)}], indent=2) + "\n")
            requests[build.name] = {"database": str(commands)}
    if opt.compcert and not short:
        cc = opt.compcert.resolve()
        opts = [cc / "ccomp", "-std=c18", "-O2", "-D_FILE_OFFSET_BITS=64", "-D_GNU_SOURCE",
                "-D_LARGEFILE_SOURCE", "-D_POSIX_C_SOURCE=200112",
                "-I" + str(cc / "runtime/include"), "-I" + str(gcc.source / "include")]
        run(*opts, "-E", CLIENT / "compare.c", "-o", "ccomp.i")
        run(*opts, "-c", "ccomp.i", "-o", "ccomp-caller.o")
        requests["ccomp"] = compcert_getter(directory, run, opts, source)
        callers["ccomp"] = directory / "ccomp-caller.o"
        getters["ccomp"] = directory / "ccomp-getters.o"
        profiles["ccomp"] = measure(directory, run, "ccomp", [cc / "ccomp", "-std=c18", "-O2"],
                                    False, directory / "ccomp.i")
    if opt.target_pair and not short:
        targets(directory, run, clang.cc, mode, callers, profiles)

    # The driver always uses GCC. Only the two selected objects vary.
    driver = directory / ("driver" + gcc.object)
    run(gcc.cc, *gcc.flags, *mode, *include, "-Wall", "-Wextra", "-Werror", "-c", CLIENT / "caller.c", "-o", driver)
    inventory = {}
    for path in [*callers.values(), *getters.values()]:
        inventory[str(path)] = sha256(path.read_bytes())
    for caller, obj in callers.items():
        for tag, member in getters.items():
            exe = directory / (caller + "-" + tag + gcc.suffix)
            run(gcc.cc, *gcc.flags, *mode, driver, obj, member, "-o", exe)
            result = run(*gcc.runner, exe, capture=True)
            v, implicit, explicit, width, offset, n, signed, unsigned, diff = map(int, result.split())
            if v != 13 or explicit != 1 or width != (1 if short else 4) or offset != 16:
                raise ValueError(f"unexpected test ABI or timer in {exe}: {result}")
            if (signed == n) == (unsigned == n) or implicit != int(signed == n) or diff != n - signed:
                raise ValueError(f"could not identify one comparison rule for {exe}: {result}")
            profile = "signed" if signed == n else "unsigned"
            if (n, profile, diff) != (73854, "signed", 0) and (n, profile, diff) != (73854, "unsigned", 36901):
                raise ValueError(f"unexpected test population for {exe}: {result}")
            if (profile == "unsigned") != (profiles[caller]["profile"] == "unsigned_int"):
                raise ValueError(f"comparison disagrees with caller's measured enum type in {exe}")
            inventory[str(exe)] = sha256(exe.read_bytes())
            print(directory.name, caller, tag, profile, n, "comparisons,", diff, "differ from the cast", flush=True)
            yield [directory.name, caller, tag, width, offset, v, implicit, explicit, profile, n, diff]
    (directory / "hashes.json").write_text(json.dumps(inventory, indent=2) + "\n")
    manifest = {"target": "mingw" if opt.windows else "linux", "callers": profiles,
                "getters": {key: {**info, "object": str(getters[key])} for key, info in requests.items()}}
    (directory / "inputs.json").write_text(json.dumps(manifest, indent=2) + "\n")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("libuv", type=Path)
    cli.add_argument("--out", type=Path, required=True, help="new directory")
    cli.add_argument("--build", type=Path, help="reuse default getter objects from a completed libuv.py build")
    cli.add_argument("--windows", action="store_true")
    cli.add_argument("--target-pair", action="store_true",
                     help="also use identical selected declarations under Windows GNU and MSVC Clang targets")
    cli.add_argument("--sysroot", type=Path, help="x86_64-w64-mingw32 root for Windows Clang")
    cli.add_argument("--compcert", type=Path, help="include a Linux CompCert build containing ccomp")
    cli.add_argument("--prove", action="store_true", help="check the two linked calls in every executable")
    opt = cli.parse_args()
    if opt.windows and (opt.compcert or not opt.sysroot):
        cli.error("the Windows run requires --sysroot and has no CompCert build")
    if opt.target_pair and not opt.windows:
        cli.error("--target-pair requires --windows")
    if opt.prove and Path.cwd() != ROOT:
        cli.error("run from the Heather repository root")
    try:
        opt.out.mkdir(parents=True)
        with (opt.out / "comparisons.csv").open("w", newline="") as fp:
            table = csv.writer(fp, lineterminator="\n")
            table.writerow(["mode", "caller", "getter", "bytes", "offset", "timer", "above_minus_one",
                            "cast_above_minus_one", "profile", "cases", "different"])
            for short in (False, True):
                table.writerows(test(opt, short))
        if opt.prove:
            from enum_proofs import verify
            verify(opt.out.resolve(), opt.out.resolve() / "proofs")
    except (OSError, ValueError, RuntimeError, subprocess.CalledProcessError) as exc:
        cli.error(str(exc))


if __name__ == "__main__":
    main()
