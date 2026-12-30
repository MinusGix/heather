#!/usr/bin/env python3
"""Reproduce the two-compiler libuv experiment on Linux or Windows x64.

Use a trusted checkout. The build and all four native callers run before
the optional proofs. Keep the compilation databases and caller inputs.
"""

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

from k1 import HERE, ROOT


def program(key, default):
    value = os.environ.get(key, default)
    path = shutil.which(value)
    if not path:
        raise ValueError(f"set {key} to an installed {default}")
    return os.path.abspath(path)


class Build:
    def __init__(self, opt, clang):
        self.source = opt.libuv.resolve()
        self.name = "clang" if clang else "gcc"
        self.dest = opt.out.resolve() / self.name
        self.clang = clang
        self.cc = (program("CLANG", "clang") if clang else
                   program("MINGW_CC", "x86_64-w64-mingw32-gcc") if opt.windows else program("GCC", "gcc"))
        self.flags = []
        self.link = []
        self.project = []
        self.runner = []
        self.suffix, self.object = "", ".o"
        self.libraries = ["-lpthread", "-ldl", "-lrt"]
        self.inventory = ["--gcc-info", "--check-clang"] if not clang else []
        if opt.windows:
            self.runner = [program("WINE", "wine")]
            self.suffix, self.object = ".exe", ".obj"
            self.project = ["-DCMAKE_SYSTEM_NAME=Windows", "-DCMAKE_C_FLAGS=-Wno-error=incompatible-pointer-types"]
            self.flags = ["-D_WIN32_WINNT=0x0A00"]
            self.libraries = ["-l" + k for k in "psapi user32 advapi32 iphlpapi userenv ws2_32 dbghelp ole32 shell32".split()]
            if clang:
                target = "x86_64-w64-windows-gnu"
                gcc = program("MINGW_CC", "x86_64-w64-mingw32-gcc")
                lib = subprocess.check_output([gcc, "-print-libgcc-file-name"], text=True).strip()
                if not Path(lib).is_file():
                    raise ValueError("cannot find libgcc for the Windows build")
                self.flags += [f"--target={target}", f"--sysroot={opt.sysroot.resolve()}"]
                self.link = [f"-L{Path(lib).parent}"]
                self.project += [f"-DCMAKE_C_COMPILER_TARGET={target}", f"-DCMAKE_SYSROOT={opt.sysroot.resolve()}",
                                 "-DCMAKE_AR=" + program("MINGW_AR", "x86_64-w64-mingw32-ar"),
                                 "-DCMAKE_RANLIB=" + program("MINGW_RANLIB", "x86_64-w64-mingw32-ranlib"),
                                 "-DCMAKE_EXE_LINKER_FLAGS=" + self.link[0]]
                self.inventory = ["--build-warnings"]
        self.report = self.dest / "audit"
        self.extended = self.dest / "extended"
        self.library = self.dest / "libuv.a"
        self.commands = []

    def run(self, *command):
        args = list(map(str, command))
        self.commands.append(args)
        (self.dest / "commands.json").write_text(json.dumps(self.commands, indent=2) + "\n")
        subprocess.run(args, check=True)

    def path(self, name):
        return self.dest / (name + self.suffix)

    def build(self):
        self.dest.mkdir()
        cmake = program("CMAKE", "cmake")
        self.run(cmake, "-G", "Unix Makefiles", "-S", self.source, "-B", self.dest, "-DCMAKE_BUILD_TYPE=Release",
                 f"-DCMAKE_C_COMPILER={self.cc}", "-DCMAKE_EXPORT_COMPILE_COMMANDS=ON", "-DBUILD_TESTING=OFF",
                 "-DLIBUV_BUILD_SHARED=OFF", "-DENABLE_CLANG_TIDY=OFF", *self.project)
        self.run(cmake, "--build", self.dest, "--target", "uv_a")

    def clients(self, other):
        base = [self.cc, *self.flags, "-std=gnu11", "-O3", "-fno-strict-aliasing"]
        headers = ["-I", self.source / "include"]
        for kind in ("literal", "pointer"):
            exe = self.path(kind)
            self.run(*base, *headers, "-DUSE_LIBUV", HERE / kind / "caller.c", self.library, *self.link, "-o", exe)
            self.run(*self.runner, exe)
        self.convert_client()

        # Feed this very expansion to both the compiler and the proof.
        expansion, obj = self.dest / "handle.i", self.dest / ("handle" + self.object)
        self.run(*base, *headers, "-E", HERE / "relay/handle.c", "-o", expansion)
        self.run(*base, "-x", "cpp-output", "-c", expansion, "-o", obj)
        for first in (self, other):
            print(f"{self.name} caller and library with {first.name} first getter", flush=True)
            member = first.dest / "CMakeFiles/uv_a.dir/src" / ("uv-data-getter-setters.c" + self.object)
            exe = self.path("read-" + first.name)
            self.run(*base, *headers, "-Wall", "-Wextra", "-Werror", "-DCHECK_CALLER", HERE / "field/caller.c",
                     obj, member, self.library, *self.link, *self.libraries, "-o", exe)
            self.run(*self.runner, exe)

    def convert_client(self):
        exe = self.path("conversion")
        self.run(self.cc, *self.flags, "-std=gnu11", "-O3", "-fno-strict-aliasing",
                 "-I", self.source / "include", "-Wall", "-Wextra", "-Werror", HERE / "convert/caller.c",
                 self.library, *self.link, *self.libraries, "-o", exe)
        self.run(*self.runner, exe)

    def audit(self, prove):
        proofs = (["--prove-constants", "--prove-strings", self.path("literal"), "--prove-pointers", "--prove-fields"]
                  if prove else [])
        self.run(sys.executable, HERE / "audit.py", self.dest / "compile_commands.json",
                 *self.inventory, *proofs, "--out", self.report)
        if prove:
            self.run(sys.executable, HERE / "conversions.py", self.report / "inventory.json",
                     "uv_fs_get_system_error", "--out", self.extended)
        return (self.extended if prove else self.report) / "inventory.json"

    def follow(self, first):
        self.run(sys.executable, HERE / "follow.py", first.report / "inventory.json",
                 "uv_handle_get_loop", "uv_now", "--second-from", self.report / "inventory.json",
                 "--caller", self.dest / "handle.i", "--function", "handle_time",
                 "--image", self.path("read-" + first.name), "--out", self.dest / ("path-" + first.name))


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("libuv", type=Path, help="trusted checkout of version 1.52.1")
    cli.add_argument("--out", type=Path, required=True, help="new output directory")
    cli.add_argument("--windows", action="store_true", help="target MinGW-w64 and run under Wine")
    cli.add_argument("--sysroot", type=Path, help="x86_64-w64-mingw32 sysroot for Windows Clang")
    cli.add_argument("--prove", action="store_true", help="check the objects, all four linked callers and their agreement")
    opt = cli.parse_args()
    if Path.cwd() != ROOT:
        cli.error("run from the Heather repository root")
    if opt.windows and (not opt.sysroot or not opt.sysroot.is_dir()):
        cli.error("--windows needs --sysroot DIR")
    if opt.sysroot and not opt.windows:
        cli.error("--sysroot is only used with --windows")
    if not (opt.libuv / "include/uv.h").is_file():
        cli.error("missing include/uv.h")
    try:
        gcc, clang = Build(opt, False), Build(opt, True)
        opt.out.mkdir(parents=True)
        for b in (gcc, clang):
            b.build()
        gcc.clients(clang)
        clang.clients(gcc)
        reports = [b.audit(opt.prove) for b in (gcc, clang)]
        subprocess.run([sys.executable, HERE / "matrix.py", *reports, "--out", opt.out / "comparison.csv"], check=True)
        if opt.prove:
            subprocess.run([sys.executable, HERE / "conversions.py", reports[0], "uv_fs_get_system_error",
                            "--against", reports[1], "--out", opt.out / "integer"], check=True)
            receipts = []
            for b in (gcc, clang):
                for first in (gcc, clang):
                    b.follow(first)
                    receipts.append(b.dest / ("path-" + first.name) / "receipt.json")
            subprocess.run([sys.executable, HERE / "compare_calls.py", *receipts,
                            "--out", opt.out / "joint"], check=True)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        cli.error(str(error))


if __name__ == "__main__":
    main()
