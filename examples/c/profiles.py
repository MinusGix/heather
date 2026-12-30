#!/usr/bin/env python3
"""Compare acceptance of the same translation units. No generated object is executed."""

import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile
import tomllib

from read import Reader, Unsupported, memory_candidate, sha256, translation_unit

ROOT = Path(__file__).resolve().parents[2]
BENCH = ROOT / "bench"
PROGRAMS = tomllib.loads((BENCH / "programs.toml").read_text())
ZLIB = ("adler32 crc32 deflate infback inffast inflate inftrees trees zutil "
        "compress uncompr gzclose gzlib gzread gzwrite").split()
PROBES = {
    "statement expression": "int f(void) { return ({ int x = 1; x + 2; }); }",
    "range designator": "int a[4] = { [0 ... 2] = 1 };",
    "popcount": "int f(unsigned long long x) { return __builtin_popcountll(x); }",
    "128-bit integer": "unsigned __int128 n;",
    "MS alignment": "__declspec(align(32)) int n;",
    "MS exception handling": "int f(void) { __try { return 1; } __except(1) { return 2; } }",
    "variable length array": "int f(int n) { int a[n]; return sizeof a; }",
    "atomic": "_Atomic(unsigned int) n;",
    "bit precise integer": "unsigned _BitInt(17) n;",
    "C23 constexpr": "constexpr int n = 5;",
    "C23 typeof": "int x; typeof(x) y;",
}
LAYOUT = """
#include <stddef.h>
struct record { unsigned char tag; unsigned long count; void *next; };
struct fields { unsigned int a:1; unsigned short b:1; unsigned int c:1; };
unsigned char layout[] = {
    sizeof(int), sizeof(long), sizeof(void *), sizeof(size_t), sizeof(wchar_t),
    (char)-1 < 0, offsetof(struct record, next), sizeof(struct record), sizeof(struct fields),
    sizeof(long double), _Alignof(struct record)
};
"""
FIELDS = ("int", "long", "pointer", "size_t", "wchar_t", "plain char signed",
          "record.next", "record", "fields", "long double", "record alignment")


def corpus():
    for name in PROGRAMS:
        yield name, BENCH / "programs" / name / (name + ".c")


def invoke(cmd):
    return subprocess.run(cmd, capture_output=True, text=True, errors="replace", timeout=90)


def run_compiler(tool, args, mode, src, dst):
    if mode == "cl":
        cmd = [tool, *args, "/nologo", "/TC", "/O2", "/c", os.path.relpath(src), "/Fo" + str(dst)]
    elif mode == "cerberus":
        cmd = [tool, *args, str(src)]
    elif mode == "clightgen":
        cmd = [tool, *args, "-o", str(dst), str(src)]
    else:
        cmd = [tool, *args, "-O2", "-c", str(src), "-o", str(dst)]
    p = invoke(cmd)
    if p.returncode < 0:
        raise RuntimeError(f"{tool} died from signal {-p.returncode} on {src}")
    if p.returncode == 0 and mode != "cerberus" and not dst.is_file():
        raise RuntimeError(f"{tool} did not write {dst}")
    return {"ok": p.returncode == 0, "diagnostic": (p.stderr or p.stdout).strip()[:1024]}


def profiles(tools, compcert):
    gcc = os.environ.get("GCC", "gcc")
    clang = os.environ.get("CLANG", "clang")
    for tool in tools:
        if tool in ("gcc", "clang"):
            for std in ("gnu11", "c17", "gnu23"):
                flags = ["-std=" + std] + (["-pedantic-errors"] if std == "c17" else [])
                yield tool + "-" + std, gcc if tool == "gcc" else clang, flags, "cc"
            if tool == "clang":
                yield "clang-cl", clang, ["--driver-mode=cl", "--target=x86_64-pc-windows-msvc",
                                         "/std:c17", "/clang:-ffreestanding"], "cl"
        elif tool == "mingw":
            yield "mingw", os.environ.get("MINGW_CC", "x86_64-w64-mingw32-gcc"), ["-std=gnu11"], "cc"
        elif tool == "cl":
            yield "msvc", "cl", ["/std:c17", "/Zc:preprocessor"], "cl"
        elif tool == "clightgen":
            path = compcert / "clightgen" if compcert else os.environ.get("CLIGHTGEN", tool)
            headers = compcert / "runtime/include" if compcert else os.environ.get("CCOMP_INC")
            for form in ("-normalize", "-csyntax"):
                flags = ["-std=c18", form]
                if headers:
                    flags.append("-I" + str(headers))
                yield tool + form, str(path), flags, tool
        elif tool == "cerberus":
            for std in ("c11", "gnu11", "gnu23"):
                yield tool + "-" + std, os.environ.get("CERBERUS", tool), ["--std=" + std], tool


def measure(label, tool, args, mode, directory, zlib, compcert):
    flag = ["-version"] if mode == "clightgen" else ["--version"]
    if label == "clang-cl":
        flag = [*args[:2], *flag]
    version = invoke([tool, *([] if label == "msvc" else flag)])
    row = {"compiler": tool, "version": (version.stdout or version.stderr).strip().splitlines()[:2],
           "flags": args, "programs": {}, "probes": {}}
    directory.mkdir()
    suffix = ".v" if mode == "clightgen" else ".o"

    def compile_file(path):
        return run_compiler(tool, args, mode, path, directory / (path.stem + suffix))

    def probe(name, contents):
        path = directory / (name + ".c")
        path.write_text(contents + "\n")
        return compile_file(path)

    sanity = probe("sanity", "int f(void) { return 0; }")
    if not sanity["ok"]:
        raise RuntimeError(f"{label} cannot compile a trivial function: {sanity['diagnostic']}")
    for name, path in corpus():
        row["programs"][name] = compile_file(path)
    if zlib:
        flags = [] if mode == "cl" or label == "mingw" else ["-DHAVE_UNISTD_H=1"]
        row["zlib_flags"] = flags
        row["zlib"] = {name: run_compiler(tool, [*args, *flags], mode, zlib / (name + ".c"),
                                          directory / ("z_" + name + suffix)) for name in ZLIB}
    if mode == "clightgen" and compcert:
        from rocq.check import mappings
        # Check only successfully exported corpus files. A failed exporter
        # can still leave a partial .v file behind.
        load = mappings(compcert)
        for group, prefix in (("programs", ""), ("zlib", "z_")):
            for name, result in row.get(group, {}).items():
                if result["ok"]:
                    path = directory / (prefix + name + suffix)
                    subprocess.run(["coqc", *load, path.name], check=True, cwd=directory)
                    result["coqc"] = True
        total = sum(result.get("coqc", False) for group in ("programs", "zlib")
                    for result in row.get(group, {}).values())
        print(label, "coqc checked", total, "exports", flush=True)
    for i, (feature, text) in enumerate(PROBES.items()):
        row["probes"][feature] = probe(f"probe{i}", text)
    if mode in ("cc", "cl"):
        # One initialized, non-const object, no relocations. Read the bytes
        # in the object, including for cross builds, without running it.
        test = probe("layout", LAYOUT)
        if not test["ok"]:
            raise RuntimeError(test["diagnostic"])
        data = directory / "layout.bin"
        subprocess.run([os.environ.get("OBJCOPY", "objcopy"), "-j", ".data", "-O", "binary",
                        directory / "layout.o", data], check=True)
        row["layout"] = dict(zip(FIELDS, data.read_bytes()[:len(FIELDS)], strict=True))
    return row


def imports():
    rows = {}
    for name, path in corpus():
        fn = "matmul_32" if name == "matmul" else name
        variants = {}
        row = {}
        for target in ("linux", "windows"):
            try:
                tree, expanded = translation_unit(path, target)
            except Unsupported as e:
                row[target] = {"frontend": str(e)[:512]}
                continue
            try:
                variants[target] = Reader(tree, target).program(fn)
                row[target] = {"ok": True}
            except Unsupported as e:
                row[target] = {"outside": str(e)}
                try:
                    text, detail = memory_candidate(tree, target, fn, expanded)
                    row[target].update({"mode": detail["mode"], "module_sha256": sha256(text.encode())})
                except Unsupported as other:
                    row[target]["memory_obstacles"] = str(other)
        row["same_graph"] = len(variants) == 2 and variants["linux"] == variants["windows"]
        rows[name] = row
    return rows


def library_imports(directory):
    """Count main-file definitions separately from translation units."""
    rows = {}
    for name in ZLIB:
        path = directory / (name + ".c")
        try:
            tree, expanded = translation_unit(path, flags=["-DHAVE_UNISTD_H=1"])
        except Unsupported as e:
            rows[name] = {"frontend": str(e)[:512]}
            continue
        rows[name] = {"functions": Reader(tree, "linux").inventory(expanded)}
    return rows


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("tools", nargs="+", choices=("gcc", "clang", "mingw", "cl", "clightgen", "cerberus", "reader"))
    cli.add_argument("-o", "--output", type=Path, required=True)
    cli.add_argument("--zlib", type=Path, help="also measure the 15 zlib 1.3.2 library files")
    cli.add_argument("--compcert", type=Path,
                     help="use clightgen from this CompCert source build and coqc-check its corpus exports")
    options = cli.parse_args()
    if options.compcert:
        if "clightgen" not in options.tools:
            cli.error("--compcert requires the clightgen profile")
        options.compcert = options.compcert.resolve()
    data = {"sources": {name: sha256(p.read_bytes()) for name, p in corpus()},
            "profiles": {}}
    if options.zlib:
        data["zlib_sources"] = {name: sha256((options.zlib / (name + ".c")).read_bytes()) for name in ZLIB}
    (ROOT / "target").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=ROOT / "target") as scratch:
        for label, tool, args, mode in profiles(options.tools, options.compcert):
            row = measure(label, tool, args, mode, Path(scratch) / label, options.zlib, options.compcert)
            data["profiles"][label] = row
            missed = [name for name, v in row["programs"].items() if not v["ok"]]
            print(label, len(PROGRAMS) - len(missed), "/", len(PROGRAMS), "outside:", *missed, flush=True)
            if options.zlib:
                accepted = [k for k, v in row["zlib"].items() if v["ok"]]
                print("  zlib", len(accepted), "/", len(ZLIB), *accepted, flush=True)
    if "reader" in options.tools:
        data["reader"] = imports()
        print("Same imported graph on both targets:",
              *(name for name, v in data["reader"].items() if v["same_graph"]))
        for target in ("linux", "windows"):
            print(target, "memory candidates", *(name for name, v in data["reader"].items() if "mode" in v[target]))
        if options.zlib:
            rows = library_imports(options.zlib)
            data["zlib_reader"] = rows
            functions = [f for row in rows.values() for f in row.get("functions", [])]
            names = [f["function"] for f in functions if "outside" not in f]
            print("Linux zlib reader", len(names), "/", len(functions), "definitions in",
                  sum("functions" in row for row in rows.values()), "files", *names)
            print("Linux zlib memory candidates", *(f["function"] for f in functions if "mode" in f))
    options.output.write_text(json.dumps(data, indent=2) + "\n")


if __name__ == "__main__":
    main()
