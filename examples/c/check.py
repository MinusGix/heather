#!/usr/bin/env python3
"""Regenerate and check the C examples. Run from the repository root after building Heather."""

import argparse
from contextlib import nullcontext
import difflib
import io
import json
import os
from pathlib import Path
import re
import shlex
import struct
import subprocess
import sys
import tempfile

from read import (Reader, Unsupported, driver_module, module, parse, procedure_module, program_proofs, sha256,
                  source_match, source_proof, source_text, translation_unit)
from k1 import CACHE, HEATHER, HERE, ROOT, check, heather, require
from clang_index import Index

BENCH = ROOT / "bench/programs"
NAMES = ("find_byte", "checksum", "sum", "dot", "lower_bound", "fnv1a", "count_bits")
ALIASES = {"find_in_lanes": "find_byte", "checksum_by_hand": "checksum",
           "sum_in_lanes": "sum", "dot_in_lanes": "dot"}
ZLIB_SOURCE = "41f1c7ad886012571cd481a2b1b6a83812e5125e90d995e298fde34d6c015614"
GZLIB_SOURCE = "c899344d02b22fd0bcb78392cdd2d175a801b3ceb5d3fbfde5ec420591537269"


def source(name):
    return BENCH / name / (name + ".c")


def graph(path, name, target="linux", flags=()):
    return Reader(parse(path, target, flags=flags), target).function(name)


def fixture(scratch, name, expected, update):
    generated = scratch / name
    generated.parent.mkdir(parents=True, exist_ok=True)
    generated.write_text(expected)
    heather("fmt", "--write", "--quiet", generated)
    path = HERE / name
    if update:
        path.write_bytes(generated.read_bytes())
    elif path.read_bytes() != generated.read_bytes():
        diff = difflib.unified_diff(path.read_text().splitlines(), generated.read_text().splitlines(),
                                    fromfile=str(path), tofile="new import", lineterm="")
        raise RuntimeError("import changed\n" + "\n".join(diff))


def preprocess(cc, path, tmp, target, name):
    expanded = tmp / "from_driver.i"
    subprocess.run([cc, "-std=c17", "-E", path, "-o", expanded], check=True)
    return graph(expanded, name, target)


def zlib_bodies(tree, target):
    model = "LP64" if target == "linux" else "LLP64"
    return Reader(tree, target).program("compressBound", aliases={"compressBound": model + "::compressBound"})


def zlib_fixture(tmp, bodies, target, update=False):
    info = ("// Derived representation of zlib 1.3.2 compress.c (see ZLIB-LICENSE).\n"
            f"// SHA-256 {ZLIB_SOURCE}\n")
    if target == "linux":
        fixture(tmp, "zlib_graph.hthr", info + module(bodies.values()), update)
    else:
        header = info + "import examples::c::zlib_graph;\n\n"
        fixture(tmp, "zlib_llp64.hthr", header + module([bodies["compressBound"]]), update)


def limit_fixture(tmp, tree, update=False, target="linux"):
    info = ("// Derived representation of zlib 1.3.2 gzlib.c (see ../ZLIB-LICENSE).\n"
            f"// SHA-256 {GZLIB_SOURCE}\n")
    body = module(Reader(tree, target).program("gz_intmax").values())
    fixture(tmp, "zobject/limit.hthr", info + body, update)


def wrapper_fixture(tmp, data, update=False):
    terms = [source_text("compressBound", data)]
    for model, width in [("LP64", 64), ("LLP64", 32)]:
        terms.append(source_match("compressBound", ["compressBound_z"], [("uLong", width)],
                                  model + "::compressBound"))
    header = ("// Preprocessed from zlib 1.3.2 compress.c (see ../ZLIB-LICENSE).\n"
              "import examples::c::zlib_llp64;\n\n")
    fixture(tmp, "source/caller.hthr", header + module([], terms, "zlib_graph"), update)


def zlib_fixtures(tmp, path, update, with_drivers):
    require(sha256(path.read_bytes()) == ZLIB_SOURCE, "expected zlib 1.3.2 compress.c")
    tree, expanded = translation_unit(path)
    wide = zlib_bodies(tree, "linux")
    zlib_fixture(tmp, wide, "linux", update)
    receipt = {}
    Reader(tree, "linux").function("compressBound_z", receipt)
    text = expanded[slice(*receipt["definition"])]
    proof = source_proof("compressBound_z", text)
    Reader(tree, "linux").program("compressBound", receipt)
    wrapper_fixture(tmp, expanded[slice(*receipt["definition"])], update)
    fixture(tmp, "source/zlib.hthr",
            "// Preprocessed from zlib 1.3.2 compress.c (see ../ZLIB-LICENSE).\n"
            + module([], [proof], "zlib_graph"), update)
    # A different translation unit. In this configuration INT_MAX comes
    # from a system header and the do-while fallback is never parsed.
    gzlib = path.with_name("gzlib.c")
    require(sha256(gzlib.read_bytes()) == GZLIB_SOURCE, "expected zlib 1.3.2 gzlib.c")
    tree = parse(gzlib, flags=["-DHAVE_UNISTD_H=1"])
    limit_fixture(tmp, tree, update)
    limits = tmp / "limits.hthr"
    limits.write_text("""import examples::c::zobject::limit;
import examples::c::statements;

namespace C {
    theorem int_limit: Imported::gz_intmax.Ends((), Ok(2147483647)) {
        Imported::gz_intmax.by_execution((), 1)
    }
}
""")
    check(limits)
    if not with_drivers:
        print("Using the committed LLP64 wrapper. Add --drivers to re-import it.")
        return
    for cc, target in drivers():
        expanded = tmp / "compress.i"
        subprocess.run([cc, "-std=c17", "-E", path, "-o", expanded], check=True)
        bodies = zlib_bodies(parse(expanded, target), target)
        if target == "linux":
            require(wide == bodies, "different GCC and Clang imports of compressBound")
        else:
            require(wide["compressBound_z"] == bodies["compressBound_z"], "the callee differs on LLP64")
            zlib_fixture(tmp, bodies, target, update)


def memory_fixture(tmp, opt, name, path, render, dest):
    def load(unit, target):
        tree, expanded = translation_unit(unit, target)
        detail = {}
        generated = render(Reader(tree, target), name, expanded, detail)
        data = expanded[slice(*detail.get("with_prototypes", detail["definition"]))]
        require(data in path.read_bytes(), f"{name} changed in preprocessing")
        return generated

    expected = load(path, "linux")
    require(load(path, "windows") == expected, f"{name} differs on the MSVC target")
    if opt.drivers:
        for cc, target in drivers():
            expanded = tmp / "copy.i"
            subprocess.run([cc, "-std=c17", "-E", path, "-o", expanded], check=True)
            require(load(expanded, target) == expected, f"{cc} -E changed {name}")
    fixture(tmp, dest, expected, opt.write)


def fixtures(tmp, opt):
    graphs = {}
    hashes = []
    proofs = []
    for name in (*NAMES, *ALIASES):
        path = source(name)
        tree, expanded = translation_unit(path)
        receipt = {}
        body = Reader(tree, "linux").function(name, receipt)
        data = expanded[slice(*receipt["definition"])]
        require(data in path.read_bytes(), f"{name} changed in preprocessing")
        require(graph(path, name, "windows") == body, f"{name} differs on the MSVC target")
        if opt.drivers:
            for cc, target in drivers():
                require(preprocess(cc, path, tmp, target, name) == body, f"{cc} -E changed {name}")
        if name in ALIASES:
            original = ALIASES[name]
            require(body.replace("::" + name + " ", "::" + original + " ") == graphs[original],
                    f"{name} no longer has the same body as {original}")
        else:
            graphs[name] = body
            hashes.append(f"// {name}.c  {sha256(path.read_bytes())}")
            proofs.append(source_proof(name, data))
    info = "// C17 source SHA-256 in bench/programs. Checked on x86-64 Linux and Windows.\n"
    fixture(tmp, "loaded.hthr", info + "\n".join(hashes) + "\n" + module(graphs.values()), opt.write)
    fixture(tmp, "source/bench.hthr", module([], proofs, "loaded"), opt.write)
    memory_fixture(tmp, opt, "copy_bytes", source("copy_bytes"), procedure_module, "store/loaded.hthr")
    memory_fixture(tmp, opt, "copy_find", HERE / "copy_find.c", driver_module, "store/caller.hthr")
    if opt.zlib:
        zlib_fixtures(tmp, opt.zlib / "compress.c", opt.write, opt.drivers)
    else:
        print("Using the committed zlib graph. Pass --zlib DIR to re-import it.")
    print("Reproduced", len(graphs), "graphs,", len(ALIASES), "equivalent bodies, one procedure and its caller",
          flush=True)


def drivers():
    return [(os.environ.get("GCC", "gcc"), "linux"),
            (os.environ.get("MINGW_CC", "x86_64-w64-mingw32-gcc"), "mingw")]


def database(tmp):
    """Two different programs from the same source. Keep the working directory and argument order."""
    header = tmp / "generated headers"
    header.mkdir()
    (header / "config.h").write_text("#define BIAS VALUE\n")
    (tmp / "includes.rsp").write_text('-I"generated headers"\n')
    path = tmp / "test file.c"
    path.write_text('#include "config.h"\nunsigned f(unsigned x) { unsigned y = BIAS; return x + y; }\n')
    db = tmp / "compile_commands.json"
    receipt = tmp / "receipt.json"
    saved = tmp / "command.i"
    clang = os.environ.get("CLANG", "clang")
    common = [clang, "-std=c11", "-DVALUE=10", "-UVALUE", "@includes.rsp",
              "-Wstrict-prototypes", "-Wno-unused-parameter", "-fvisibility=hidden", "-fno-strict-aliasing"]
    args = [*common, "-DVALUE=5", "-c", path.name, "-o", "a.o", "-MMD", "-MF", "a.d"]
    base = {"directory": str(tmp), "file": path.name}
    db.write_text(json.dumps([{**base, "arguments": args},
                              {**base, "command": shlex.join([*common, "-DVALUE=6", "-c", path.name])}]))
    cmd = [sys.executable, HERE / "read.py", path, "f", "--database", db, "--receipt", receipt,
           "--save-input", saved]

    def reject(reason):
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=30)
        require(p.returncode and reason in p.stderr, (reason, p.stderr))

    reject("--entry")
    for i in range(2):
        data = subprocess.check_output([*cmd, "--entry", str(i)], timeout=60)
        report = json.loads(receipt.read_text())
        require(report["std"] == "c11" and report["build"]["entry"] == i, report)
        for flag in ("-fvisibility=hidden", "-fno-strict-aliasing"):
            require(flag in report["preprocess"] and flag in report["parse"], report)
        require(report["graph_sha256"] == sha256(data), report)
        expanded = saved.read_bytes()
        require(report["input_sha256"] == sha256(expanded), report)
        require(expanded[slice(*report["definition"])].startswith(b"unsigned f("), report)
        require([(v["index"], v["name"]) for v in report["slots"]] == [(0, "x"), (0, "y")], report)
        expected = module([graph(path, "f", flags=["-I" + str(header), "-DVALUE=" + str(5 + i)])])
        require(data == expected.encode(), "a different build configuration was selected")
    require(not any((tmp / x).exists() for x in ("a.d", "a.o")), "unexpected build outputs")
    inventory = subprocess.check_output([sys.executable, HERE / "read.py", path, "--list",
                                         "--database", db, "--entry", "0", "--receipt", receipt], text=True)
    first = json.loads(receipt.read_text())["functions"][0]
    require(first["function"] == "f" and "outside" not in first and "candidate" in inventory, first)
    # An object with a matching text symbol, a missing object and an
    # unparsed command are three different outcomes. None is a proof.
    import audit
    import matrix
    subprocess.run(args, cwd=tmp, check=True)
    db.write_text(json.dumps([{**base, "arguments": args},
                              {**base, "arguments": [("b.o" if a == "a.o" else a) for a in args]},
                              {**base, "arguments": [clang, "-m32", "-c", path.name]}]))
    units = list(audit.inventory(db, "controls"))
    present, absent, refused = units
    require(present["definitions"][0].get("symbol", {}).get("size"), present)
    require("unavailable" in absent and "unparsed" in refused, units)
    require(audit.status(present["definitions"][0]) == "graph only", present)
    selected, *_ = audit.inventory(db, "selected", driver=clang)
    matrix.measure(selected)
    symbol = selected["definitions"][0]["symbol"]
    start = symbol["file_offset"]
    raw = (tmp / "a.o").read_bytes()[start:start + symbol["size"]]
    require(raw and sha256(raw) == symbol["raw_sha256"], symbol)
    wrong = next(audit.inventory(db, "different", driver=sys.executable))
    require("expected the configured driver" in wrong["unparsed"], wrong)
    # An explicit cross target changes the driver's data model. A host
    # probe would quietly select the wrong width of long here.
    cross = [clang, "--target=x86_64-w64-windows-gnu", "-std=c17", "-c", path.name, "-o", "cross.obj"]
    path.write_text("unsigned long f(unsigned long x) { return x; }\n")
    subprocess.run(cross, cwd=tmp, check=True)
    db.write_text(json.dumps([{**base, "arguments": cross}]))
    windows, = audit.inventory(db, "cross")
    require(windows.get("profile") == "mingw" and "unparsed" not in windows and "unavailable" not in windows, windows)
    require(windows["definitions"][0].get("graph_sha256"), windows)
    # Two same-named symbols need not have two measurable ranges. At -O2
    # a leaf can omit its unwind table. A non-tail call still needs one.
    import coff_ranges
    path.write_text("extern unsigned run(unsigned);\n"
                    "unsigned leaf(unsigned x) { return x; }\n"
                    "unsigned call(unsigned x) { return run(x) + 1; }\n")
    build = [*cross, "-O2"]
    db.write_text(json.dumps([{**base, "arguments": build}]))
    subprocess.run(build, cwd=tmp, check=True)
    measured, = audit.inventory(db, "unwind")
    (_, functions), = matrix.indexed([measured]).values()
    leaf, call = (functions[key]["symbol"] for key in ("leaf", "call"))
    require(call["basis"] == ".pdata" and call["size"] > 0, call)
    obj = (tmp / "cross.obj").read_bytes()
    start = call["file_offset"]
    require(call["raw_sha256"] == sha256(obj[start:start + call["size"]]), call)
    missing = {"binding": "T", "offset": leaf["offset"], "size": None}
    require(matrix.classify(call, missing) == "no_right_range", missing)
    require(matrix.classify(missing, missing) == "neither_range", missing)
    sections, _, _ = coff_ranges.records(obj)
    try:
        coff_ranges.unwind(obj, sections, {})
    except ValueError as error:
        require("relocation targets" in str(error), error)
    else:
        raise AssertionError("measured .pdata without checking relocation targets")
    # The inventory can mirror warnings allowed by the build. This must
    # leave the default importer's diagnostics unchanged.
    path.write_text("extern void put(void *);\nvoid f(const char *s) { put(s); }\n"
                    "unsigned g(unsigned n) { return n; }\n")
    try:
        matrix.indexed([measured])
    except ValueError as error:
        require("source changed since inventory" in str(error), error)
    else:
        raise AssertionError("accepted an edit to the main file since the recorded build")
    subprocess.run(build, cwd=tmp, check=True, capture_output=True)
    warnings, = audit.inventory(db, "warnings", build_warnings=True)
    strict, = audit.inventory(db, "strict")
    require("warning:" in warnings.get("parse_diagnostics", "") and "unparsed" not in warnings, warnings)
    require("error:" in strict.get("unparsed", ""), strict)
    select = [sys.executable, HERE / "read.py", path, "g", "--database", db]
    for flags, message in [([], "error:"), (["--build-warnings"], "--receipt or --load")]:
        run = subprocess.run([*select, *flags], capture_output=True, text=True, timeout=30)
        require(run.returncode and message in run.stderr, run.stderr)
    run = subprocess.run([*select, "--build-warnings", "--receipt", receipt], capture_output=True,
                         text=True, timeout=30, check=True)
    detail = json.loads(receipt.read_text())
    require("warning:" in detail["parse_diagnostics"] and detail["parse_diagnostics"] in run.stderr, detail)
    require(sha256(run.stdout.encode()) == detail["graph_sha256"], detail)
    try:
        matrix.indexed([measured])
    except ValueError as error:
        require("object changed since inventory" in str(error), error)
    else:
        raise AssertionError("measured a stale object")
    for bad, reason in [(["-m32"], "unknown build argument"), (["-fvisibility=other"], "unknown build argument"),
                        (["--target=aarch64-linux-gnu"], "unknown build argument"),
                        (["-c"], "exactly once"),
                        (["-include"], "plain argument"), (["@missing.rsp"], "response file")]:
        db.write_text(json.dumps([{**base, "arguments": [clang, *bad]}]))
        reject(reason)
    print("Selected two builds, checked their receipts and refused ambiguous or unsupported commands", flush=True)


def gcc_inventory(tmp):
    """Collect definitions from GCC even if there is no Clang AST. Header bodies and prototypes don't count."""
    from audit import inventory, status
    from gcc_info import definitions

    path = tmp / "unit with spaces.c"
    path.write_text('#include "helper.h"\nunsigned f(unsigned);\n'
                    'static unsigned g(unsigned n) { return bump(n); }\n'
                    'unsigned f(unsigned n) { return g(n); }\n'
                    'int (*choose(int (*op)(int)))(int) { return op; }\n')
    (tmp / "helper.h").write_text("static inline unsigned bump(unsigned n) { return n + 1; }\n")
    db = tmp / "gcc_commands.json"
    for compiler, target in drivers():
        flags = [compiler, "-O2", "-std=gnu11", "-fvisibility=hidden", "-Wstrict-prototypes",
                 "-Wno-unused-parameter", "-fno-strict-aliasing"]
        cmd = [*flags, "-o", target + ".o", "-c", path.name]
        subprocess.run(cmd, cwd=tmp, check=True)
        db.write_text(json.dumps([{"directory": str(tmp), "file": path.name, "arguments": cmd}]))
        unit, = inventory(db, target, gcc_info=True, check_clang=True)
        require("unparsed" not in unit and "unavailable" not in unit, unit)
        require(unit["profile"] == target and unit["clang_check"]["accepted"], unit)
        rows = unit["definitions"]
        require([(row["function"], row["gcc"]["line"]) for row in rows] == [("g", 3), ("f", 4), ("choose", 5)], rows)
        require(all(status(r) == "GCC declaration only" for r in rows) and rows[-1]["symbol"], rows)
    for bad in (b"unexpected", b"/* unit with spaces.c:4:NF */ extern int (*f) (int);",
                b"/* unit with spaces.c:4:NF */ extern int (*f (void) (int);",
                b"/* unit with spaces.c:4:NF */ extern int (*f (void)) (int) trailing;"):
        try:
            list(definitions(bad, path, tmp))
        except Unsupported:
            continue
        raise RuntimeError(f"unrecognized GCC entry accepted: {bad!r}")
    print("GCC and MinGW kept the function pointer return and excluded the included body and prototype", flush=True)


REFUSALS = {
    "signed overflow": "int f(int n) { return n + 1; }",
    "signed promotion": "unsigned f(unsigned char n) { return n + n; }",
    "signed compound": "unsigned f(unsigned char n) { unsigned char x=0; x+=n; return x; }",
    "negative subscript": "unsigned f(const unsigned *p) { return p[-1]; }",
    "volatile": "unsigned f(const volatile unsigned *p) { return p[0]; }",
    "restrict": "unsigned f(const unsigned *restrict p) { return p[0]; }",
    "pointer write": "unsigned f(unsigned *p) { p[0]=1; return 0; }",
    "static bound": "unsigned f(const unsigned p[static 8]) { return p[0]; }",
    "VLA effect": "unsigned f(unsigned n, const unsigned p[n++]) { return n; }",
    "function attribute": "__attribute__((noinline)) unsigned f(unsigned n) { return n; }",
    "static local": "unsigned f(void) { static unsigned x=0; return x; }",
    "uninitialized": "unsigned f(void) { unsigned x; return x; }",
    "hidden effect": "unsigned f(void) { unsigned x=0; return x++; }",
    "builtin effect": "unsigned f(unsigned x) { return __builtin_popcountll(x++); }",
    "different builtin": "unsigned f(unsigned x) { return __builtin_clzll(x); }",
    "signed builtin arithmetic": "unsigned f(unsigned x) { return __builtin_popcountll(x) - 1; }",
    "ordinary prototype": ("int popcountll(unsigned long long); "
                           "unsigned f(unsigned x) { return popcountll(x); }"),
    "unmodeled call": "unsigned g(void); unsigned f(void) { return g(); }",
    "missing definition": "unsigned g(void); unsigned f(void) { unsigned x=g(); return x; }",
    "recursive call": "unsigned f(unsigned n) { unsigned x=f(n); return x; }",
    "argument effect": ("unsigned g(unsigned i) { return i; } "
                        "unsigned f(unsigned n) { unsigned x=g(n++); return x; }"),
    "global": "unsigned n; unsigned f(void) { return n; }",
    "empty loop": "unsigned f(unsigned n) { while (n < 1) {} return 0; }",
    "missing return": "unsigned f(unsigned n) { if (n < 1) return 0; }",
    "invalid C": "unsigned f(void) { return ;",
}


def interpret(test, outcome, flags=(), location=None):
    # Only interpret cases with undefined behavior in the formal model.
    run = subprocess.run([os.environ.get("CERBERUS", "cerberus"), "--std=c11", "--batch",
                          "--exec", "--mode=exhaustive", *flags, test],
                         text=True, capture_output=True, timeout=60)
    result = run.stdout + run.stderr
    require(run.returncode == int(outcome.startswith("Undefined")) and outcome in result, result)
    require(location is None or location in result, result)
    print("Cerberus", test.name, outcome, flush=True)


def owners_in_cerberus():
    """A detached handle and a stale back pointer fail in different versions."""
    same = 'Defined {value: "Specified(11)"'
    for windows in (0, 1):
        for case, outcomes in enumerate([
            (same, same),
            (same, 'Defined {value: "Specified(22)"'),
            (same, 'Undefined {ub: "UB_CERB004_unspecified__memberofptr"'),
            ('Undefined {ub: "UB_CERB002a_out_of_bound_load"', same),
            (same, 'Undefined {ub: "UB010_pointer_to_dead_object"'),
        ]):
            for stored, expected in enumerate(outcomes):
                interpret(HERE / "owner/subobject.c", expected,
                          [f"-DCASE={case}", f"-DSTORED={stored}", f"-DWINDOWS_OFFSETS={windows}"])


def offsets_in_cerberus(tmp, zlib):
    """Execute the real gzlib.c in the model. Construct the state, bypassing zlib's stream API."""
    require(sha256((zlib / "gzlib.c").read_bytes()) == GZLIB_SOURCE, "expected zlib 1.3.2 gzlib.c")
    for past, skip, outcome in [
        (0, 0, 'Defined {value: "Specified(1)"'),
        (0, 1, 'Undefined {ub: "UB036_exceptional_condition"'),
        (1, 1, 'Defined {value: "Specified(1)"'),
    ]:
        test = tmp / f"position_{past}_{skip}.c"
        test.write_text(f"""#include "gzlib.c"
int main(void) {{
    gz_state s;
    s.mode = GZ_READ;
    s.x.pos = 9223372036854775807LL;
    s.past = {past};
    s.skip = {skip};
    return gztell64(&s.x) == 9223372036854775807LL;
}}
""")
        interpret(test, outcome, ["-DHAVE_UNISTD_H=1", "-I" + str(zlib.resolve())],
                  "<457:12--457:58>" if outcome.startswith("Undefined") else None)


def selection_controls():
    """Index byte ranges, including multibyte text and a cycle crossing a chunk boundary."""
    def fn(name, callee):
        ref = {"kind": "FunctionDecl", "name": callee}
        return {"kind": "FunctionDecl", "name": name, "inner": [{"kind": "DeclRefExpr", "referencedDecl": ref}]}

    entries = [{"kind": "TypedefDecl", "name": "octet"}, fn("a", "b"), fn("b", "a"), fn("other", "other")]
    tree = {"kind": "TranslationUnitDecl", "label": 'λ"{]', "inner": entries, "n": 1.27e-120}
    for indent in (None, 2):
        raw = json.dumps(tree, ensure_ascii=False, indent=indent).replace("\n", "\r\n").encode()
        for chunk in (1, 7, 31, 65536):
            decls = Index(io.BytesIO(raw), chunk=chunk)
            require(list(decls) == entries and list(decls) == entries, "wrong declaration range")
            require(decls[2] == entries[2] and decls[0] == entries[0], "lost original declaration")
    for bad in (raw[:-1], raw + b"{}", raw.replace(b'"inner": [', b'"inner": [}', 1),
                raw.replace(b"TranslationUnitDecl", b"FunctionDecl"), b'{"inner": []}'):
        try:
            list(Index(io.BytesIO(bad), chunk=11))
        except ValueError:
            continue
        raise RuntimeError("accepted malformed or incomplete Clang dump")


def import_obstacles(tmp):
    """Distinguish an unsupported body in a header from a missing callee."""
    from obstacles import excerpt

    include = tmp / "clip limit.h"
    header = "#define LIMIT 3\nstatic inline unsigned clip(unsigned x) {\n    return x > LIMIT ? LIMIT : x;\n}\n"
    include.write_text(header.replace("x > LIMIT ? LIMIT : x", "x % LIMIT"))
    unit = tmp / "blocked.c"
    unit.write_text('#include "clip limit.h"\n'
                    'unsigned step(unsigned w) { unsigned t=clip(w); return t; }\n'
                    'unsigned job(unsigned k) { unsigned t=step(k); return t; }\n'
                    'extern unsigned absent(unsigned);\n'
                    'unsigned blocked(unsigned i) { unsigned t=absent(i); return t; }\n'
                    'unsigned cycle(unsigned w) { unsigned x=cycle(w); return x; }\n')

    def message(name):
        dest = tmp / ("failed_" + name)
        run = subprocess.run([sys.executable, HERE / "read.py", unit, name, "--load", dest],
                             text=True, capture_output=True, timeout=60)
        require(run.returncode == 1 and not dest.exists(), run.stderr)
        return run.stderr

    nested = message("job")
    require("call path job -> step -> clip" in nested and "clip limit.h', line 3)" in nested and
            "return x % 3;" in nested and "byte column 12" in nested and
            "procedure:" in nested and "driver:" in nested, nested)
    missing = message("blocked")
    require("call path blocked -> absent" in missing and "found 0" in missing and
            "blocked.c', line 5)" in missing, missing)
    cycle = message("cycle")
    require("call path cycle -> cycle" in cycle and "recursive call to cycle" in cycle, cycle)

    include.write_text(header)
    tree, expanded = translation_unit(unit)
    import read
    graph, detail = read.load(tree, "linux", "job", expanded, "function")
    helper = detail["dependencies"]["clip"]
    require(helper["storage"] == "static" and helper["inline"] and "Source::read_internal(" in graph,
            "lost the header's internal definition")
    source = tmp / "header.hthr"
    source.write_text(graph)
    check(source, wire=tmp / "header.k1", seconds=600)

    unit.write_text("double real_result(void) { return 1.0; }\n"
                    "int real_arg(double x) { return x > 0; }\n")
    same = message("real_result")
    require(same.count("expanded line") == 1 and "function:" in same and "driver:" in same, same)
    require("expanded line" in message("real_arg"), "lost the unsupported parameter diagnostic")
    import scalar_source
    data = unit.read_bytes() + b"typedef int count;\ncount step(int delta, count n) { return n + delta; }\n"
    rows = scalar_source.candidates({"preprocess": None}, data, listing=True)
    require([(row["function"], "outside" in row) for row in rows] ==
            [("real_result", True), ("real_arg", True), ("step", False)], rows)

    data = '# 41 "unit.c" 1 3\r\nα\r\nλx'.encode()
    require(excerpt(data, data.index(b"x")) ==
            "expanded line 3, byte column 3 (line marker 'unit.c', line 42)\n    'λx'", data)
    data = b"A" * 1000 + b"x" + b"B" * 2000
    sample = excerpt(data, 1000)
    require("byte column 1001" in sample and "AxB" in sample and len(sample) < 200, sample)


def shared_declarations(tmp):
    """One index, separate bindings and calls per definition and import attempt."""
    path = tmp / "redeclared.c"
    path.write_text("""
unsigned bump(unsigned);
unsigned a(unsigned x) { unsigned y = bump(x); return y; }
unsigned wrong(unsigned x) { unsigned k = bump(x); return k % 7; }
unsigned bump(unsigned n);
unsigned b(unsigned x) { unsigned k = bump(x); return k + x; }
unsigned bump(unsigned x) { return x + 1; }
unsigned bump(unsigned x);
unsigned late(unsigned x) { unsigned y = bump(x); return y; }
""")
    tree, expanded = translation_unit(path)
    reader = Reader(tree, "linux")
    first = reader.program("a")
    rows = reader.inventory(expanded)
    require([row["function"] for row in rows] == ["a", "wrong", "b", "bump", "late"], rows)
    require(rows[0]["dependencies"] == rows[2]["dependencies"] == ["bump"], rows)
    require("outside" in rows[1] and "unresolved declaration" in rows[4]["outside"], rows)
    require(first == reader.program("a") and rows == reader.inventory(expanded), rows)
    index = Index(io.BytesIO(json.dumps(tree).encode()))
    indexed = Reader(index, "linux")
    require(index.reads == 0, "loaded a body before selection")
    require(indexed.program("a") == first and indexed.program("b") == reader.program("b"), "different call graph")
    require(indexed.inventory(expanded) == rows, "different inventory")


def controls(tmp, cerberus):
    selection_controls()
    import_obstacles(tmp)
    shared_declarations(tmp)
    test = tmp / "input.c"
    for what, code in REFUSALS.items():
        test.write_text(code + "\n")
        try:
            Reader(parse(test), "linux").program("f")
        except Unsupported:
            continue
        raise RuntimeError(f"reader silently accepted {what}")
    print("Refused", len(REFUSALS), "unsupported or invalid inputs", flush=True)

    # Same spelling, observably different result on LP64 and LLP64.
    test.write_text("unsigned long width(unsigned long x) { return x + 1; }\n")
    wide = graph(test, "width")
    narrow = graph(test, "width", "windows").replace("::width ", "::narrow ")
    require("Param::word(64)" in wide and "Param::word(32)" in narrow, "lost target width")
    test.write_text("""
unsigned divide(unsigned a, unsigned b) { return a / b; }
unsigned shift(unsigned x, unsigned n) { return x >> n; }
unsigned trim(unsigned n) { return (unsigned char)n; }
unsigned either(unsigned n) { if (n == 0 || 2u / n < 3u) return 4; return 5; }
unsigned shadow(unsigned v) { unsigned x=v; { unsigned x=0; x++; } return x; }
unsigned choose(unsigned v) { return v == 0 ? 7u : 1u / v; }
unsigned pop(unsigned char x) { return __builtin_popcountll(x); }
unsigned many(void) { return __builtin_popcountll(0xffffffffffffffff); }
""")
    reader = Reader(parse(test), "linux")
    graphs = [wide, narrow, *(reader.function(name) for name in
              ("divide", "shift", "trim", "either", "shadow", "choose", "pop", "many"))]
    test.write_text("""
typedef unsigned char uint8_t;
unsigned int fields(void) { return 1 << 16 | 52 << 8 | 1; }
unsigned bits(unsigned n) { return ((unsigned int)-1 << n) | 2; }
unsigned sign_bit(unsigned n) { return 1 << n; }
unsigned promoted(uint8_t x, unsigned n) { return x << n; }
unsigned priority(unsigned x) { return x | x ^ x; }
unsigned remaining(unsigned deadline, unsigned now) {
    if (now >= deadline) return 0;
    return deadline - now;
}
unsigned boundary(unsigned x, unsigned n) {
    if (x > n) return 2;
    return n <= x ? (unsigned)1 : 0;
}
unsigned fault_order(unsigned x, const unsigned *p) { return 1 / x > p[0] ? (unsigned)1 : 0; }
""")
    tree, expanded = translation_unit(test)
    proofs = []
    for name in ("fields", "bits", "sign_bit", "promoted", "priority", "remaining", "boundary", "fault_order"):
        detail = {}
        graphs.append(Reader(tree, "linux").function(name, detail))
        proofs.append(source_proof(name, expanded[slice(*detail["definition"])]))
    original = source("find_byte").read_text()
    swapped = original.replace("i < n && xs[i] != c", "xs[i] != c && i < n")
    inverted = original.replace("!= c", "== c")
    require(original != swapped and original != inverted, "the mutation sites changed")
    for name, code in [("swapped", swapped), ("inverted", inverted)]:
        test.write_text(code.replace("find_byte", name))
        tree, expanded = translation_unit(test)
        detail = {}
        graphs.append(Reader(tree, "linux").function(name, detail))
        proofs.append(source_proof(name, expanded[slice(*detail["definition"])]))
    test.write_text("""
unsigned load_at(const unsigned *p, unsigned i) { return p[i]; }
unsigned plus_one(unsigned i) { return i + 1; }
unsigned forward(const unsigned *p) {
    unsigned v = load_at(p, 0);
    v = plus_one(v);
    return v;
}
""")
    tree, expanded = translation_unit(test)
    reader = Reader(tree, "linux")
    receipt = {}
    bodies = reader.program("forward", receipt)
    graphs.extend(bodies.values())
    proofs.extend(program_proofs(bodies, receipt, expanded, reader.widths))
    tests = [
        ("width", "(4294967295, ())", "Ok(4294967296)", 1),
        ("narrow", "(4294967295, ())", "Ok(0)", 1),
        ("divide", "(9, 0, ())", "Err(Fault::division_by_zero)", 1),
        ("shift", "(1, 32, ())", "Err(Fault::bad_shift(32, 32))", 1),
        ("fields", "()", "Ok(78849)", 1),
        ("bits", "(31, ())", "Ok(2147483650)", 1),
        ("sign_bit", "(31, ())", "Err(Fault::signed_shift(32, 1, 31))", 1),
        ("promoted", "(255, 24, ())", "Err(Fault::signed_shift(32, 255, 24))", 1),
        ("priority", "(83, ())", "Ok(83)", 1),
        ("remaining", "(4294967295, 0, ())", "Ok(4294967295)", 2),
        ("boundary", "(4294967295, 0, ())", "Ok(2)", 2),
        ("fault_order", "(0, [], ())", "Err(Fault::division_by_zero)", 1),
        ("trim", "(511, ())", "Ok(255)", 1),
        ("either", "(0, ())", "Ok(4)", 2),
        ("shadow", "(9, ())", "Ok(9)", 4),
        ("choose", "(0, ())", "Ok(7)", 2),
        ("pop", "(0, ())", "Ok(0)", 1),
        ("many", "()", "Ok(64)", 1),
        ("swapped", "([], 0, 255, ())", "Err(Fault::outside(0, 0))", 2),
        ("inverted", "([255], 1, 255, ())", "Ok(1)", 5),
    ]
    text = module(graphs, proofs) + "\nnamespace C::Control {\n"
    for name, args, result, steps in tests:
        text += (f"    theorem {name}: Imported::{name}.Ends({args}, {result}) {{\n"
                 f"        Imported::{name}.by_execution({args}, {steps})\n    }}\n")
    text += """
    theorem reached: Imported::remaining.Ends((9, 9, ()), Ok(0)) {
        Imported::remaining.by_execution((9, 9, ()), 2)
    }

    theorem tied: Imported::boundary.Ends((7, 7, ()), Ok(1)) {
        Imported::boundary.by_execution((7, 7, ()), 3)
    }

    theorem smaller: Imported::boundary.Ends((7, 8, ()), Ok(0)) {
        Imported::boundary.by_execution((7, 8, ()), 3)
    }

    theorem bad_count: Imported::bits.Ends((32, ()), Err(Fault::bad_shift(32, 32))) {
        Imported::bits.by_execution((32, ()), 1)
    }

    theorem fault_through_call: Exported::forward.returns(([], ()), Err(Fault::outside(0, 0))) {
        let f := Imported::forward;
        let args: Args(f.sig) := ([], ());
        let failure: Result<u32, Fault> := Err(Fault::outside(0, 0));
        have raised: Imported::load_at.Ends(([], 0, ()), failure) := Imported::load_at.by_execution(([], 0, ()), 1);
        ⟨2, f.run(args, 1), Refl(), State::stopped(failure), ⟨failure, raised, Refl()⟩, Refl()⟩
    }
}
"""
    path = tmp / "controls.hthr"
    path.write_text(text)
    check(path, wire=tmp / "controls.k1")
    if cerberus:
        for code, args, outcome in [
            (original, "NULL, 0, 255", 'Defined {value: "Specified(0)"'),
            (original, "xs, 3, 255", 'Defined {value: "Specified(1)"'),
            (swapped, "NULL, 0, 255", 'Undefined {ub: "UB046_array_pointer_outside"'),
        ]:
            test.write_text(code + "int main(void) { uint8_t xs[3]={1,255,255}; "
                            + "return (int)find_byte(" + args + "); }\n")
            interpret(test, outcome)


def check_headers(receipt, expanded):
    """Every quoted typedef must precede its use in this exact expansion."""
    for entry in [receipt, *receipt.get("dependencies", {}).values()]:
        limit = entry.get("with_prototypes", entry["definition"])[0]
        info = entry["type_source"]
        expected = "lp64" if receipt["target"].endswith("-linux-gnu") else "llp64"
        require(info["model"] == expected, info)
        last = 0
        for d in info["declarations"]:
            start, end = d["span"]
            text = expanded[start:end]
            require(last <= start < end <= limit, d)
            require(text == d["text"].encode("ascii") and sha256(text) == d["sha256"], d)
            last = end


def loaded(tmp, unit, name, mode, generated, expanded):
    """Automatic mode selection must reproduce both the explicit import and its input."""
    out = tmp / ("load_" + name)
    cmd = [sys.executable, HERE / "read.py", unit, name, "--load", out]
    subprocess.run(cmd, check=True)
    metadata = (out / "receipt.json").read_bytes()
    receipt = json.loads(metadata)
    require(receipt["selection"]["function"] == name and receipt["dump_bytes"] > 0, receipt)
    require(receipt["mode"] == mode and receipt["status"] == "import checked", receipt)
    require(receipt["checked"]["arena"]["entries"] > 0, receipt)
    require((out / "expanded.i").read_bytes() == expanded, "different preprocessed input")
    check_headers(receipt, expanded)
    require((out / "loaded.hthr").read_bytes() == generated, "different import")
    require(sha256((out / "loaded.k1").read_bytes()) == receipt["wire_sha256"], receipt)
    again = subprocess.run(cmd, capture_output=True, text=True, timeout=30)
    require(again.returncode != 0 and "new output directory" in again.stderr, again)
    require(metadata == (out / "receipt.json").read_bytes(), "overwrote a previous import")


def prove(tmp, unit, name, contract, *flags):
    """Check the concrete claim on disk as well as the CLI's exit status."""
    out = tmp / ("proof_" + name)
    subprocess.run([sys.executable, HERE / "read.py", unit, name, *flags,
                    "--prove-as", contract, "--load", out], check=True)
    data = json.loads((out / "receipt.json").read_text())
    check_headers(data, (out / "expanded.i").read_bytes())
    require(data["function"] == name and data["status"] == "contract checked", data)
    require(data["contract"]["name"] == contract and data["checked"]["arena"]["entries"] > 0, data)
    require(data["wire_sha256"] == sha256((out / "loaded.k1").read_bytes()), data)
    module = (out / "loaded.hthr").read_text()
    require(data["graph_sha256"] == sha256(module.encode()), data)
    require(f'theorem verified: {data["contract"]["statement"]}' in module, data)
    return data


def proof_controls(tmp):
    """A spelling change can keep a proof. A same-named function can lose it."""
    path = tmp / "renamed.c"
    text = """typedef unsigned char octet;
typedef __SIZE_TYPE__ length;
#define NOT_THE_KEY(x,y) ((x) != (y))
length locate(const octet *start, length end, octet key) {
    length position = 0;
    while (position < end && NOT_THE_KEY(start[position], key))
        position++;
    return position;
}
"""
    path.write_text(text)
    data = prove(tmp, path, "locate", "find_byte", "--target", "windows")
    require(data["typedefs"] == {"length": 64, "octet": 8}, data)
    types = {d["name"]: d["type"] for d in data["type_source"]["declarations"]}
    require(types == {"length": "unsigned long long", "octet": "unsigned char"}, types)
    opposite = tmp / "opposite.c"
    opposite.write_text(text.replace("locate", "find_byte").replace("!=", "=="))
    cmd = [sys.executable, HERE / "read.py", opposite, "find_byte", "--load"]
    imported, refused = tmp / "opposite", tmp / "opposite_proof"
    subprocess.run([*cmd, imported], check=True)
    run = subprocess.run([*cmd, refused, "--prove-as", "find_byte"], text=True, capture_output=True)
    require(run.returncode == 1 and "Contract::search(" in run.stderr and "Could not prove find_byte" in run.stderr, run.stderr)
    good, bad = [json.loads((folder / "receipt.json").read_text()) for folder in (imported, refused)]
    require(good["definition_sha256"] == bad["definition_sha256"], bad)
    require(good["status"] == "import checked" and bad["status"] == "unchecked" and "checked" not in bad, bad)
    print("Renamed search proved. Opposite comparison imported but failed the behavior check.", flush=True)

    # The early return has a different graph. Both returns must agree
    # with the value returned by the original loop.
    early = HERE / "early.c"
    # contracts() also proves a function named find_byte. Keep its
    # unedited loop available to compare_imports().
    variant = tmp / "early_return"
    variant.mkdir()
    changed = prove(variant, early, "find_byte", "find_byte")
    require(changed["contract"]["rule"].endswith("/early.hthr"), changed["contract"])
    missed = tmp / "missed.c"
    missed.write_bytes(early.read_bytes().replace(b"return i;", b"return n;", 1))
    attempt = tmp / "missed"
    run = subprocess.run([sys.executable, HERE / "read.py", missed, "find_byte", "--load", attempt,
                          "--prove-as", "find_byte"], text=True, capture_output=True)
    require(run.returncode == 1 and "Contract::early(" in run.stderr
            and json.loads((attempt / "receipt.json").read_bytes())["status"] == "unchecked", run.stderr)
    print("Early return proved. Returning n on the first match failed.", flush=True)

    # Check a real source load and prove the imported body, independently
    # of our SQLite checkout. Both last-store choices are well typed.
    emit = tmp / "packet.c"
    packet = """typedef unsigned char octet;
typedef unsigned int word;
static void encode(unsigned char *out, word number) {
    out[0] = (octet)(number >> 24);
    out[1] = (octet)(number >> 16);
    out[2] = (octet)(number >> 8);
    out[3] = (octet)number;
}
"""
    emit.write_text(packet)
    data = prove(tmp, emit, "encode", "write_be32")
    require(data["typedefs"] == {"word": 32, "octet": 8}, data)
    emit.write_text(packet.replace("out[3]", "out[2]"))
    cmd = [sys.executable, HERE / "read.py", emit, "encode", "--load"]
    imported, refused = tmp / "repeat", tmp / "repeat_proof"
    subprocess.run([*cmd, imported], check=True)
    run = subprocess.run([*cmd, refused, "--prove-as", "write_be32"], text=True, capture_output=True)
    require(run.returncode == 1 and "Contract::put32(" in run.stderr and
            "Could not prove write_be32" in run.stderr, run.stderr)
    good, bad = [json.loads((folder / "receipt.json").read_text()) for folder in (imported, refused)]
    require(good["definition_sha256"] == bad["definition_sha256"], bad)
    require(good["status"] == "import checked" and bad["status"] == "unchecked" and "checked" not in bad, bad)
    print("Renamed word writer proved. Repeated index imported but failed the behavior check.", flush=True)


def gcc_contracts(tmp, zlib):
    """Check a real loop, both store forms and a valid C change with different semantics."""
    from gcc_load import declarations, extent

    def database_here(folder, cc, path, flags=()):
        db = folder / (path.stem + ".json")
        cmd = [cc, "-std=gnu17", "-O2", *flags, "-c", str(path), "-o", path.stem + ".o"]
        subprocess.run(cmd, cwd=folder, check=True)
        db.write_text(json.dumps([{"directory": str(folder), "file": str(path), "arguments": cmd}]))
        return ["--database", db, "--gcc-info"]

    duplicate = b"typedef unsigned long Size;\ntypedef unsigned long Size;\n"
    partial = b"__attribute__((noinline))\n"
    scoped = (b'# 1 "types.h"\nconst char *x = "{";\nvoid g(void) {\n'
              b"typedef unsigned long Size;\n}\ntypedef unsigned int Size;\n")
    aliases = declarations(scoped, len(scoped), b"Size f(void)")
    require([d["text"] for d in aliases] == ["typedef unsigned int Size;"], aliases)
    for action in (lambda: declarations(duplicate, len(duplicate), b"Size f(void)"),
                   lambda: declarations(partial, len(partial), b"Size f(void)"),
                   lambda: extent(b"if (x) { y++; }", 0),
                   lambda: extent(b'const char *p = "}"; }', 0)):
        try:
            action()
        except Unsupported:
            continue
        raise RuntimeError("ambiguous or incomplete GCC selection accepted")
    for cc, target in drivers():
        folder = tmp / ("gcc_" + target)
        folder.mkdir()
        path = source("find_byte")
        data = prove(folder, path, "find_byte", "find_byte", *database_here(folder, cc, path))
        require(data["gcc"]["line"] == 4 and data["selection"]["main_definitions"] == 1, data)
        require("parse" not in data and "clang_version" not in data, data)
        local = folder / "local.c"
        local.write_text("static inline unsigned clip(unsigned x) { if (x >= 3) return 3; return x; }\n")
        dest = folder / "local"
        subprocess.run([sys.executable, HERE / "read.py", local, "clip", *database_here(folder, cc, local),
                        "--load", dest], check=True)
        meta = json.loads((dest / "receipt.json").read_bytes())
        require(meta["storage"] == "static" and meta["inline"] and meta["checked"]["arena"]["entries"] > 0,
                "the GCC reader lost the local definition")
        if zlib:
            path = (zlib / "compress.c").resolve()
            data = prove(folder, path, "compressBound", "compressBound", *database_here(folder, cc, path))
            require(data["imports"] == ["compressBound_z"], data)
            rule = "LP64" if target == "linux" else "LLP64"
            require(data["contract"]["statement"].startswith("Contract::" + rule + "("), data)
    path = tmp / "stores.c"
    path.write_text("""#include <string.h>
typedef unsigned int Word;
typedef Word Field;
void pack(unsigned char *dst, Field data) {
    Word tmp = __builtin_bswap32(data);
    memcpy(dst, &tmp, COUNT);
}
void direct(unsigned char *p, Word v) {
    p[0] = (unsigned char)(v >> 24);
    p[1] = (unsigned char)(v >> 16);
    p[2] = (unsigned char)(v >> 8);
    p[3] = (unsigned char)v;
}
""")
    cc, _ = drivers()[0]
    flags = database_here(tmp, cc, path, ["-DCOUNT=4"])
    for name, claim in [("direct", "Put32"), ("pack", "ViaCopy")]:
        data = prove(tmp, path, name, "write_be32", *flags)
        require(data["contract"]["statement"].startswith("Contract::" + claim + "("), data)
    changed = tmp / "shorter"
    changed.mkdir()
    cmd = [sys.executable, HERE / "read.py", path, "pack",
           *database_here(changed, cc, path, ["-DCOUNT=3"]), "--load"]
    subprocess.run([*cmd, changed / "read"], check=True)
    run = subprocess.run([*cmd, changed / "proof", "--prove-as", "write_be32"], capture_output=True, text=True)
    require(run.returncode == 1 and "Contract::via_copy(" in run.stderr and "Could not prove write_be32" in run.stderr
            and f"{path}:4 pack uses expanded.i bytes" in run.stderr,
            run.stderr)
    good, bad = [json.loads((changed / key / "receipt.json").read_text()) for key in ("read", "proof")]
    require(good["definition_sha256"] == bad["definition_sha256"] != data["definition_sha256"], bad)
    require(good["status"] == "import checked" and bad["status"] == "unchecked" and "checked" not in bad, bad)
    print("GCC selected the loop and both writers. A three-byte copy imported but lost its four-byte proof.",
          flush=True)


def execute_edits(tmp, wrong, windows):
    """One caller object per target, three separately compiled providers."""
    caller = tmp / "ask.c"
    caller.write_text("""#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
size_t find_byte(const uint8_t *, size_t, uint8_t);
int main(void) {
    uint8_t byte = 65;
    printf("%zu\\n", find_byte(&byte, 1, 65));
    return 0;
}
""")
    for name, abi, cc, flags in targets(windows):
        linker = drivers()[1][0] if abi == "windows" else cc
        prefix = name + "_" + abi
        main = tmp / (prefix + "_main.o")
        base = ["-O2", "-std=c17", "-Wall", "-Wextra", "-Werror"]
        subprocess.run([linker, *base, "-c", caller, "-o", main], check=True)
        results = []
        for tag, unit in [("original", source("find_byte")), ("early", HERE / "early.c"), ("changed", wrong)]:
            stem = tmp / (prefix + "_" + tag)
            obj = stem.with_suffix(".o")
            exe = stem.with_suffix(".exe" if abi == "windows" else ".out")
            subprocess.run([cc, *flags, *base, "-c", unit, "-o", obj], check=True)
            subprocess.run([linker, main, obj, "-o", exe], check=True)
            driver = [os.environ.get("WINE", "wine")] if abi == "windows" else []
            results.append(subprocess.check_output([*driver, exe], text=True, timeout=120).strip())
        require(results == ["0", "0", "1"], (name, abi, results))
        print(name, abi, "original, early return, changed return", *results, flush=True)


def compare_imports(tmp, opt):
    """A changed graph may be equivalent, inconclusive, or demonstrably different."""
    read = [sys.executable, HERE / "read.py"]
    load = tmp / "early"
    subprocess.run([*read, HERE / "early.c", "find_byte", "--load", load], check=True)
    # Changing only the return at a match leaves all reads in bounds.
    wrong = tmp / "changed.c"
    wrong.write_text((HERE / "early.c").read_text().replace("return i;", "return n;", 1))
    changed = tmp / "changed"
    subprocess.run([*read, wrong, "find_byte", "--load", changed], check=True)
    old = tmp / "proof_find_byte"

    def trial(tag, left, right, *option, failure=None):
        folder = tmp / ("compare_" + tag)
        cmd = [sys.executable, HERE / "compare.py", left, right, *option, "--out", folder]
        run = subprocess.run(cmd, capture_output=True, text=True)
        if failure:
            require(run.returncode == 1 and failure in run.stderr, (run.stdout, run.stderr))
        else:
            require(run.returncode == 0, (run.stdout, run.stderr))
            print(run.stdout.strip(), flush=True)
        record = json.loads((folder / "receipt.json").read_text())
        require(record["proof_sha256"] == sha256((folder / "comparison.hthr").read_bytes()), record)
        if failure:
            require(record["status"] == "unchecked" and "checked" not in record, record)
        else:
            require(record["status"] == "checked" and record["checked"]["arena"]["entries"] > 0, record)
            require(record["wire_sha256"] == sha256((folder / "comparison.k1").read_bytes()), record)

    trial("renamed", old, tmp / "proof_find_in_lanes")
    trial("different_graph", old, load, failure="Could not establish same-graph")
    trial("early", old, load, "--rule", "split-guard", "--prove-as", "find_byte")
    trial("changed", old, changed, "--rule", "split-guard", failure="theorem right:")
    trial("witness", old, changed, "--witness", "[[65],1,65]", "0", "1")
    trial("wrong_answer", old, changed, "--witness", "[[65],1,65]", "0", "2", failure="Could not establish witness")
    # A move from 65 to 321 would disappear if a byte silently wrapped.
    trial("truncated", old, changed, "--witness", "[[65],1,321]", "0", "1", failure="Could not establish witness")
    broken = tmp / "altered"
    broken.mkdir()
    (broken / "receipt.json").write_bytes((old / "receipt.json").read_bytes())
    (broken / "expanded.i").write_bytes((old / "expanded.i").read_bytes() + b"\n")
    fresh = tmp / "stale"
    refused = subprocess.run([sys.executable, HERE / "compare.py", broken, load, "--out", fresh],
                             capture_output=True, text=True)
    require(refused.returncode == 1 and "differs from the recorded input" in refused.stderr
            and not fresh.exists(), refused)
    if opt.drivers:
        trial("gcc", tmp / "gcc_linux/proof_find_byte", load, "--rule", "split-guard", "--prove-as", "find_byte")
        bytewise = tmp / "bytewise.c"
        body = (tmp / "stores.c").read_text().split("void direct", 1)[1]
        bytewise.write_text("typedef unsigned int Word;\nvoid pack" + body)
        subprocess.run([*read, bytewise, "pack", "--load", tmp / "bytewise"], check=True)
        trial("stores", tmp / "bytewise", tmp / "proof_pack", "--rule", "write-be32")
        trial("short_copy", tmp / "bytewise", tmp / "shorter/read", "--rule", "write-be32",
              failure="Could not establish write-be32")
    if opt.native:
        execute_edits(tmp, wrong, opt.wine)


def contracts(tmp, opt):
    from scalar_checks import source_checks

    source_checks(tmp / "scalar")
    for name in (*NAMES, *ALIASES, "copy_bytes"):
        prove(tmp, source(name), name, ALIASES.get(name, name))
    prove(tmp, HERE / "copy_find.c", "copy_find", "copy_find")
    if opt.zlib:
        for name in ("compressBound_z", "compressBound"):
            prove(tmp, opt.zlib / "compress.c", name, name)
        prove(tmp, opt.zlib / "gzlib.c", "gz_intmax", "gz_intmax", "-D", "HAVE_UNISTD_H=1")
        if opt.drivers:
            narrow = tmp / "llp64"
            narrow.mkdir()
            cc = next(driver for driver, target in drivers() if target == "mingw")
            preprocessed = narrow / "compress.i"
            subprocess.run([cc, "-std=c17", "-E", opt.zlib / "compress.c", "-o", preprocessed], check=True)
            data = prove(narrow, preprocessed, "compressBound", "compressBound", "--target", "mingw")
            require("Contract::LLP64(" in data["contract"]["statement"], data)


def independent(tmp):
    """The CLI must check the exact definition even if the rest of the input is unchanged."""
    saved, report = tmp / "search.i", tmp / "search.json"
    cmd = [sys.executable, HERE / "read.py", source("find_byte"), "find_byte", "--source-proof",
           "--save-input", saved, "--receipt", report]
    generated = subprocess.check_output(cmd, timeout=60)
    receipt = json.loads(report.read_text())
    data = saved.read_bytes()[slice(*receipt["definition"])]
    require(sha256(data) == receipt["definition_sha256"] and sha256(generated) == receipt["graph_sha256"], receipt)
    path = tmp / "exact.hthr"
    loaded(tmp, source("find_byte"), "find_byte", "function", generated, saved.read_bytes())
    # The AST chooses an operator, one of two same-width bindings and a
    # conversion before multiplication. Keep the graphs, but change the text.
    changes = {
        "find_byte": (b"xs[i] != c", b"xs[i] == c"),
        "lower_bound": (b"return lo;", b"return hi;"),
        "dot": (b"(uint64_t)xs[i]", b"xs[i]"),
    }
    graphs, proofs = [], []
    for name, (old, new) in changes.items():
        tree, expanded = translation_unit(source(name))
        detail = {}
        graphs.append(Reader(tree, "linux").function(name, detail))
        data = expanded[slice(*detail["definition"])]
        require(data.count(old) == 1, f"expected one mutation site in {name}")
        proofs.append(source_proof(name, data.replace(old, new)))
    # The function's text itself does not reveal this incompatible environment.
    other = tmp / "other.c"
    other.write_text("typedef unsigned int size_t;\nsize_t identity(size_t n) { return n; }\n")
    dest = tmp / "bad_typedef"
    run = subprocess.run([sys.executable, HERE / "read.py", other, "identity", "--load", dest],
                         text=True, capture_output=True)
    require(run.returncode != 0 and "Header::identity" in run.stderr and "Typedef::resolve" in run.stderr, run.stderr)
    require(json.loads((dest / "receipt.json").read_text())["status"] == "unchecked", run.stderr)
    tree, expanded = translation_unit(other)
    detail = {}
    graphs.append(Reader(tree, "linux").function("identity", detail))
    proofs.append(source_proof("identity", expanded[slice(*detail["definition"])]))
    path.write_text(module(graphs, proofs))
    failed = subprocess.run(["scripts/capped", HEATHER, "check", "--root", ".", "--cache", CACHE, path],
                            capture_output=True, text=True, timeout=180)
    require(failed.returncode == 1 and all("Parsed::" + name in failed.stderr
                                          for name in (*changes, "identity")), failed.stderr)
    print("Refused a changed operator, binding, cast and typedef", flush=True)

    # Both base types have 64 bits on LP64. A saved certificate for the
    # former typedef must fail even though the arithmetic graph still fits.
    other.write_text("typedef unsigned long base;\ntypedef base count;\ncount echo(count x) { return x; }\n")
    generated = subprocess.check_output([sys.executable, HERE / "read.py", other, "echo", "--source-proof"])
    old = b"typedef unsigned long base;"
    require(generated.count(old) == 1, "missing base typedef")
    before, after = tmp / "chain.hthr", tmp / "changed_type.hthr"
    before.write_bytes(generated)
    check(before)
    after.write_bytes(generated.replace(old, b"typedef unsigned long long base;"))
    failed = subprocess.run(["scripts/capped", HEATHER, "check", "--root", ".", "--cache", CACHE, after],
                            capture_output=True, text=True, timeout=180)
    require(failed.returncode == 1 and "Typedef::resolve" in failed.stderr, failed.stderr)
    print("Refused a changed typedef of the same width", flush=True)


def memory_controls(tmp):
    """The two pointer inputs have the same width. Check their identities too."""
    copy = ("--procedure", source("copy_bytes"), "copy_bytes",
            [(b"to[i] = from[i]", b"to[i] = to[i]"), (b"*restrict from", b"*from")])
    driver = ("--driver", HERE / "copy_find.c", "copy_find",
              [(b"find_byte(to, n, c)", b"find_byte(from, n, c)")])
    for mode, unit, name, changes in [copy, driver]:
        saved, report = tmp / (name + ".i"), tmp / (name + ".json")
        cmd = [sys.executable, HERE / "read.py", mode, unit, name, "--save-input", saved, "--receipt", report]
        generated = subprocess.check_output(cmd, timeout=60)
        receipt = json.loads(report.read_text())
        data = saved.read_bytes()
        require(sha256(data) == receipt["input_sha256"] and sha256(generated) == receipt["graph_sha256"], receipt)
        for key in ["definition"] + (["with_prototypes"] if mode == "--driver" else []):
            require(sha256(data[slice(*receipt[key])]) == receipt[key + "_sha256"], receipt)
        path = tmp / (name + ".hthr")
        loaded(tmp, unit, name, mode[2:], generated, data)
        for old, new in changes:
            require(generated.count(old) == 1, (old, unit))
            path.write_bytes(generated.replace(old, new))
            failed = subprocess.run(["scripts/capped", HEATHER, "check", "--root", ".", "--cache", CACHE, path],
                                    capture_output=True, text=True, timeout=180)
            require(failed.returncode == 1 and "Parsed::" + name in failed.stderr, failed.stderr)
    print("Refused a changed load, restrict qualifier and forwarded pointer", flush=True)


def compilers():
    return [("gcc", os.environ.get("GCC", "gcc")), ("clang", os.environ.get("CLANG", "clang"))]


def literal(data):
    return 'b"' + ''.join(f'\\x{byte:02x}' for byte in data) + '"'


def bytes_term(key, data, *, element="Byte"):
    # Limit the nesting depth of individual list literals on large objects.
    value = " ++\n        ".join(literal(data[i:i + 512]) for i in range(0, len(data), 512))
    return f"    fn {key} → List<{element}> {{\n        {value}\n    }}"


def targets(windows):
    builds = [(name, "sysv", cc, []) for name, cc in compilers()]
    if windows:
        builds.extend([
            ("gcc", "windows", drivers()[1][0], []),
            ("clang", "windows", os.environ.get("CLANG", "clang"),
             ["--target=x86_64-pc-windows-msvc", "-ffreestanding"]),
        ])
    return builds


def constant_rule(tmp):
    """Even when the graph and source agree, the old object may belong to a different build."""
    from audit import inventory
    from leaves import offsets, prove

    folder = tmp / "constants"
    folder.mkdir()
    src, obj, db = folder / "fields.c", folder / "fields.o", folder / "compile_commands.json"
    src.write_text("unsigned int packed(void) { return 6 << 8 | 9; }\n")
    args = [os.environ.get("CLANG", "clang"), "-std=c17", "-O3", "-c", src.name, "-o", obj.name]
    subprocess.run(args, cwd=folder, check=True)
    db.write_text(json.dumps([{"directory": str(folder), "file": src.name, "arguments": args}]))
    unit, = inventory(db, "example", lambda u, tree, data: prove(folder, u, data))
    fn, = unit["definitions"]
    require(fn.get("certificate", {}).get("value") == 1545, fn)
    dest = Path(fn["attempt"]["path"])
    data = (dest / "definition.i").read_bytes()
    marker = b'# 1 "fields.c"\n'
    one = marker + data + b"\n"
    key = ("packed", 1)
    require(offsets(unit, one)[key] == [(len(marker), len(marker) + len(data))], one)
    require(len(offsets(unit, one + one)[key]) == 2, "duplicate source lines must remain ambiguous")
    require(not offsets(unit, one.replace(b"fields.c", b"header.h")), "header definition selected")

    constant_mutations(folder, data, obj.read_bytes())


def constant_mutations(folder, data, file):
    from leaves import proposal

    code = b"\xb8\x09\x06\x00\x00\xc3"
    require(file.count(code) == 1, "expected a unique mutation site")
    for test, body, payload in [
        ("stale", data.replace(b"6 <<", b"7 <<"), file),
        ("wrong_byte", data, file.replace(code, b"\xb8\x0a" + code[2:])),
    ]:
        path = folder / (test + ".hthr")
        text = proposal("packed", body, "linux", "c17", payload, 1545, {})
        path.write_text(text)
        failed = subprocess.run(["scripts/capped", HEATHER, "check", "--root", ".", "--cache", CACHE, path],
                                env={**os.environ, "CPU_SECONDS": "600"}, capture_output=True, text=True)
        # The two reflexivity arguments certify execution and extraction,
        # respectively. A parser, import or syntax error would be a bad test.
        line, row = next((i, row) for i, row in enumerate(text.splitlines(), 1)
                         if "Imported::selected.code, parsed," in row)
        col = (row.index if test == "stale" else row.rindex)("Refl()") + 1
        require(failed.returncode == 1 and f"{path.name}:{line}:{col}: error:" in failed.stderr
                and failed.stderr.count(": error:") == 1, failed.stderr)
    print("The constant rule refused a stale object and a changed instruction", flush=True)


def pointer_rule(tmp):
    """Exercise the general rule without libuv and refuse a store from the wrong register."""
    import accessors
    import audit

    folder = tmp / "pointers"
    folder.mkdir()
    src, obj, db = folder / "user.c", folder / "user.o", folder / "compile_commands.json"
    src.write_text("typedef struct book Book;\n"
                   "struct book { void *author; unsigned year; };\n"
                   "void *lookup(const Book *b) { return b->author; }\n"
                   "void publish(Book *out, void *x) { out->author = x; }\n")
    args = [os.environ.get("CLANG", "clang"), "-std=c17", "-O3", "-c", src.name, "-o", obj.name]
    subprocess.run(args, cwd=folder, check=True)
    db.write_text(json.dumps([{"directory": str(folder), "file": src.name, "arguments": args}]))
    unit, = audit.inventory(db, "pointer", lambda u, tree, data: accessors.prove(folder, u, data))
    getter, setter = unit["definitions"]
    require([audit.status(getter), audit.status(setter)] == ["pointer get", "pointer set"], unit)
    require("just return a member" in getter["features"] and "just assign a member" in setter["features"], unit)
    path = Path(setter["attempt"]["accessors"]["path"]) / "proof.hthr"
    text = path.read_text()
    before, wrong = r"\x48\x89\x37\xc3", r"\x48\x89\x17\xc3"
    require(text.count(before) == 1, "expected mov %rsi,(%rdi) followed by ret")
    bad = folder / "wrong_register.hthr"
    bad.write_text(text.replace(before, wrong))
    line, row = next((i, s) for i, s in enumerate(text.splitlines(), 1) if "Accessor::Certificate::mk" in s)
    col = row.rindex("Refl()") + 1
    failed = subprocess.run(["scripts/capped", HEATHER, "check", "--root", ".", "--cache", CACHE, bad],
                            env={**os.environ, "CPU_SECONDS": "600"}, capture_output=True, text=True)
    require(failed.returncode == 1 and f"{bad.name}:{line}:{col}: error:" in failed.stderr
            and failed.stderr.count(": error:") == 1, failed.stderr)
    again = folder / "again.hthr"
    again.write_text("import examples::c::pointer::readback;\n")
    check(again, wire=folder / "again.k1", seconds=1200, arena_fuel=2_000_000_000)
    print("Pointer pair checked. A store from RDX instead of RSI failed at the setter symbol.", flush=True)


def literal_controls(tmp, windows):
    """Two identical ELF instruction streams with different string relocations."""
    import literals
    from read import invoke

    folder = tmp / "literal"
    folder.mkdir()
    src, main = folder / "two.c", folder / "test.c"
    src.write_text('const char *first(void) { return "ca" "t"; }\n'
                   'const char *second(void) { return "dog"; }\n')
    main.write_text('#include <stdio.h>\nextern const char *first(void);\nint main(void) { puts(first()); }\n')
    tests = [literals.IMPORTS, 'namespace C::Literal::Controls {']
    links = []
    for label, cc in compilers():
        obj = folder / (label + ".o")
        subprocess.run([cc, "-std=c17", "-O3", "-c", src, "-o", obj], check=True)
        file = obj.read_bytes()
        rows = re.findall(rb"^([0-9a-f]+)\s+([0-9a-f]+)\s+R_X86_64_PC32\s+.+ - 4$",
                          invoke(["readelf", "-Wr", obj]), re.M)
        require(len(rows) == 2, rows)
        (at, target), (_, other) = ((int(a, 16), int(t, 16)) for a, t in rows)
        record = struct.pack("<QQq", at, target, -4)
        require(file.count(record) == 1 and target != other, "expected two different PC32 targets")
        changed = file.replace(record, struct.pack("<QQq", at, other, -4))
        redirected = folder / (label + "_changed.o")
        redirected.write_bytes(changed)
        exe = folder / label
        for path, dest, expected in [(obj, exe, b"cat\n"), (redirected, folder / (label + "_changed"), b"dog\n")]:
            subprocess.run([cc, main, path, "-o", dest], check=True)
            require(invoke([dest]) == expected, path)
        expanded = invoke([cc, "-std=c17", "-O3", "-E", src])
        first = literals.FUNCTION.search(expanded)[0]
        body, _ = literals.terms(label, "first", first, "linux", file, exe, {})
        links.append(body)
        tests += [
            bytes_term(label + "_changed", changed),
            f'    theorem {label}_refused: Relocation::elf({label}_changed, b"first", b"cat" ++ [0]) = None {{ Refl() }}',
            f'    theorem {label}_redirected: Relocation::elf({label}_changed, b"first", b"dog" ++ [0]).is_some() = true {{ Refl() }}',
        ]
    if windows:
        obj = folder / "two.obj"
        subprocess.run([drivers()[1][0], "-std=c17", "-O3", "-c", src, "-o", obj], check=True)
        file = obj.read_bytes()
        index, = re.findall(rb"^\[\s*(\d+)\].* \.rdata$", invoke(["objdump", "-t", obj]), re.M)
        at = struct.pack("<IIH", 3, int(index), 4)
        require(file.count(at) == 1, "expected a unique .rdata relocation")
        aux = file.replace(at, struct.pack("<IIH", 3, int(index) + 1, 4))
        tests += [
            bytes_term("original", file), bytes_term("auxiliary", aux),
            '    theorem selected: Relocation::coff(original, b"first", b"cat" ++ [0]).is_some() = true { Refl() }',
            '    theorem refused: Relocation::coff(auxiliary, b"first", b"cat" ++ [0]) = None { Refl() }',
        ]
    path = folder / "tests.hthr"
    path.write_text("\n".join([*tests, "}", *links]))
    check(path, wire=folder / "tests.k1", seconds=1200, arena_fuel=2_000_000_000)
    print("Changing only the ELF relocation changed the checked and observed string", flush=True)


def objects(tmp, windows):
    """Pass the entire object to Heather, including symbols, not objdump output."""
    other = tmp / "relocation.c"
    other.write_text("extern unsigned other(void); unsigned find_byte(void) { return other(); }\n")
    claims = ["import examples::c::object::machine;", "namespace C::Object {"]
    native_objects = {}
    for name, target, cc, flags in targets(windows):
        trailing = 13 if (name, target) == ("gcc", "windows") else 0
        label = name + "_" + target
        path = tmp / (label + ".o")
        cmd = [cc, *flags, "-std=c17", "-Os", "-c"]
        subprocess.run([*cmd, source("find_byte"), "-o", path], check=True)
        if target == "sysv":
            native_objects[name] = path
        data = path.read_bytes()
        print(" ".join(cmd), path.name, len(data), "bytes", sha256(data), flush=True)
        pad = literal(bytes([0x90]) * trailing)
        claims.extend([
            f"    fn {label} → List<Byte> {{ {literal(data)} }}",
            f"    theorem {label}_recognized: Recognized(Build::{name}, Target::{target}, "
            f"{label}, {pad}) {{ Refl() }}",
        ])
        # The callee cannot be resolved from this file. The section has a
        # relocation, so even finding a function at offset zero must fail.
        rel = tmp / ("unresolved_" + label + ".o")
        subprocess.run([*cmd, other, "-o", rel], check=True)
        claims.append(f"    theorem {label}_relocation: Target::{target}.text("
                      f"{literal(rel.read_bytes())}) = None {{ Refl() }}")
    path = tmp / "objects.hthr"
    path.write_text("\n".join([*claims, "}", ""]))
    # Arena replay charges the whole file, including the x86 model, against one budget.
    check(path, wire=tmp / "objects.k1", seconds=1200, arena_fuel=1_000_000_000)
    return native_objects


def count_objects(tmp, windows, native, wine):
    """Prove exactly these POPCNT implementations and exercise the same files."""
    claims = ["import examples::c::count::machine;", "import std::data::list::equal;",
              "namespace C::Object::Count {"]
    run = []
    for name, target, cc, flags in targets(windows):
        label = "bits_" + name + "_" + target
        path = tmp / (label + ".o")
        cmd = [cc, *flags, "-std=c17", "-Os", "-mpopcnt", "-c"]
        subprocess.run([*cmd, source("count_bits"), "-o", path], check=True)
        data = path.read_bytes()
        print(" ".join(cmd), path.name, len(data), "bytes", sha256(data), flush=True)
        pad = literal(b"\x90" * (4 if (name, target) == ("gcc", "windows") else 0))
        claims.extend([
            bytes_term(label, data),
            f"    theorem {label}_checked: Certificate(Target::{target}, {label}) {{",
            f"        certify(Build::{name}, Target::{target}, {label}, {pad}, Refl())",
            "    }",
        ])
        if (name, target) == ("gcc", "sysv"):
            # Change the scale in the memory operand from eight to four.
            word = bytes.fromhex("f3 48 0f b8 0c c7")
            require(data.count(word) == 1, "no unique POPCNT")
            claims.extend([
                bytes_term("stride", data.replace(word, word[:-1] + b"\x87")),
                "    theorem readable: text(Target::sysv, stride).is_some() = true { Refl() }",
                "    fn same → Bool { text(Target::sysv, stride).unwrap_or([]) == gcc(Target::sysv).bytes() }",
                "    theorem different: same = false { Refl() }",
            ])
        if (target == "sysv" and native) or (target == "windows" and wine):
            run.append((path, target == "windows", cc))
    path = tmp / "counts.hthr"
    path.write_text("\n".join([*claims, "}", ""]))
    check(path, wire=tmp / "counts.k1", seconds=1200, arena_fuel=1_000_000_000)
    for obj, windows, cc in run:
        exe = obj.with_suffix(".exe" if windows else "")
        linker = drivers()[1][0] if windows else cc
        subprocess.run([linker, "-std=c17", "-Wall", "-Wextra", "-Werror", "-O2",
                        HERE / "count/caller.c", obj, "-o", exe], check=True)
        cmd = [os.environ.get("WINE", "wine"), exe] if windows else [exe]
        done = subprocess.run(cmd, text=True, stdout=subprocess.PIPE, timeout=120)
        if done.returncode == 77 and done.stdout.strip() == "POPCNT unavailable":
            print("Skipped execution of", obj.name, "on CPU without POPCNT", flush=True)
            continue
        done.check_returncode()
        require(done.stdout.strip() == "24770 population counts passed", (exe, done.stdout))
        print(exe.name, done.stdout.strip(), flush=True)


def copy_objects(tmp, windows):
    """Certify the loops. Check that the same procedure rejects unresolved calls to memcpy."""
    claims = ["import examples::c::transfer::machine;", "namespace C::Object::Transfer {"]
    paths = {}
    for name, target, cc, flags in targets(windows):
        label = "copy_" + name + "_" + target
        path = tmp / (label + ".o")
        if name == "clang" and target == "sysv":
            flags = ["-ffreestanding"]
        cmd = [cc, *flags, "-std=c17", "-Os", "-c"]
        subprocess.run([*cmd, source("copy_bytes"), "-o", path], check=True)
        data = path.read_bytes()
        print(" ".join(cmd), path.name, len(data), "bytes", sha256(data), flush=True)
        paths[name, target] = path
        pad = literal(b"\x90" * (11 if (name, target) == ("gcc", "windows") else 0))
        order = "before" if name == "gcc" else "after"
        claims.extend([
            f"    fn {label} → List<Byte> {{ {literal(data)} }}",
            f"    theorem {label}_checked: Certificate(Target::{target}, {label}) {{",
            f"        certify(Order::{order}, Target::{target}, {label}, {pad}, Refl())",
            "    }",
        ])
        if (name, target) != ("clang", "windows"):
            tail = tmp / (label + "_hosted.o")
            subprocess.run([cc, "-std=c17", "-O3", "-c", source("copy_bytes"), "-o", tail], check=True)
            claims.append(f"    theorem {label}_unresolved: text(Target::{target}, "
                          f"{literal(tail.read_bytes())}) = None {{ Refl() }}")
    path = tmp / "copies.hthr"
    path.write_text("\n".join([*claims, "}", ""]))
    check(path, wire=tmp / "copies.k1", seconds=1200, arena_fuel=1_000_000_000)
    return paths


def hosted_objects(tmp):
    """Check the actual ELF link, including the input relocation and the full output PT_LOAD."""
    cc = compilers()[0][1]
    callee = tmp / "memcpy.o"
    subprocess.run([cc, "-c", HERE / "transfer/memcpy.S", "-o", callee], check=True)
    claims = ["import examples::c::transfer::linked;", "import std::data::list::equal;",
              "import std::core::option;", "namespace C::Object::Transfer::Hosted {"]
    libraries = {}
    for name, _ in compilers():
        obj = tmp / f"copy_{name}_sysv_hosted.o"
        shared = tmp / f"libcopy_{name}.so"
        subprocess.run([cc, "-shared", "-nostdlib", "-Wl,--build-id=none", "-o", shared, obj, callee],
                       check=True)
        data = shared.read_bytes()
        print("linked", obj.name, shared.name, len(data), "bytes", sha256(data), flush=True)
        libraries[name] = shared
        claims.extend([
            bytes_term(name + "_obj", obj.read_bytes()), bytes_term(name + "_so", data),
            f"    theorem {name}_linked: Linked({name}_obj, {name}_so) {{",
            f"        link(Route::{name}, {name}_obj, {name}_so, Refl(), Refl())",
            "    }",
        ])
    # Exact-match controls. A changed callee return register is invisible to a void caller.
    # The file is still readable but cannot receive the original implementation's proof.
    data = libraries["gcc"].read_bytes()
    start = bytes.fromhex("48 89 f8 31 c9 48 39 d1")
    require(data.count(start) == 1, "no unique callee")
    changed = data.replace(start, bytes.fromhex("48 89 f0") + start[3:])
    obj = (tmp / "copy_clang_sysv_hosted.o").read_bytes()
    require(obj.count(b"memcpy\0") == 1, "no unique memcpy name")
    claims.extend([
        bytes_term("changed", changed), bytes_term("renamed", obj.replace(b"memcpy\0", b"other_\0")),
        "    theorem readable: library(changed, Route::gcc).is_some() = true { Refl() }",
        "    fn same_bytes → Bool { library(changed, Route::gcc).unwrap_or([]) == image(Route::gcc) }",
        "    theorem different: same_bytes = false { Refl() }",
        "    theorem unresolved: relocate(renamed, Route::clang) = None { Refl() }",
        "}", "",
    ])
    path = tmp / "hosted.hthr"
    path.write_text("\n".join(claims))
    check(path, wire=tmp / "hosted.k1", seconds=1200, arena_fuel=2_000_000_000)
    return libraries


def link_caller(tmp, name, copy, search, label):
    shared = tmp / f"readback_{name}_{label}.so"
    caller = tmp / f"caller_{name}.o"
    subprocess.run([compilers()[0][1], "-shared", "-nostdlib", "-Wl,-Bsymbolic,--build-id=none",
                    caller, copy, search, "-o", shared], check=True)
    print("linked", caller.name, copy.name, search.name, shared.name, sha256(shared.read_bytes()), flush=True)
    return shared


def linked_callers(tmp, searches, copies):
    """Reuse the exact checked inputs. Follow the caller's call, return, pops and jump in the linked file."""
    terms = ["import self::objects;", "import self::copies;", "import examples::c::caller::linked;",
             "namespace C::Object::Caller {"]
    for name, cc in compilers():
        caller = tmp / f"caller_{name}.o"
        subprocess.run([cc, "-std=c17", "-O2", "-c", HERE / "copy_find.c", "-o", caller], check=True)
        shared = link_caller(tmp, name, copies[name, "sysv"], searches[name], "original")
        args = (f"Build::{name}, {name}_caller, Transfer::copy_{name}_sysv, "
                f"Object::{name}_sysv, {name}_original")
        terms.extend([
            bytes_term(name + "_caller", caller.read_bytes()), bytes_term(name + "_original", shared.read_bytes()),
            f"    theorem {name}_checked: Original({args}) {{",
            f"        check({args}, Match::mk(Refl(), Refl(), Refl()), Refl())",
            "    }",
        ])
    path = tmp / "callers.hthr"
    path.write_text("\n".join([*terms, "}", ""]))
    check(path, wire=tmp / "callers.k1", seconds=1200, arena_fuel=2_000_000_000)


def exercise_link(tmp, name, cc, label):
    shared = tmp / f"readback_{name}_{label}.so"
    exe = shared.with_suffix("")
    subprocess.run([cc, "-std=c17", "-O2", "-Wall", "-Wextra", "-Werror", "-pedantic-errors",
                    HERE / "readback.c", shared, "-o", exe], check=True)
    out = subprocess.check_output([exe], text=True, timeout=30)
    require(out.strip() == "33666 copy and search calls passed", (exe, out))
    print(cc, shared.name, out.strip(), flush=True)


def replace_search(tmp, copies):
    """Relink just the search and check the same caller against the entire new image."""
    terms = [
        "import self::direct;", "import self::proof_find_byte;", "import self::callers;", "import self::copies;",
        "import examples::c::caller::machine;", "import native::native;", "import native::object::guarded;",
        "namespace C::Object::Caller {",
        "    fn spec → Elf::ExtendedSpec { Native::file_spec(Proof::all, Proof::exports) }",
        "    fn id → ℕ { Proof::find_byte::native.routine.name }",
        "    theorem lanes: Replacement(Proof::file, id, spec) {",
        "        Replacement::mk(Direct::Image::Closed::mk(Proof::written.written, Refl(), Refl(), Refl(),",
        "            Refl(), Refl()), le_of_leb(Refl()), λ a => Refl(), Direct::generated)",
        "    }",
    ]
    for name, _ in compilers():
        shared = link_caller(tmp, name, copies[name, "sysv"], tmp / "find_byte.o", "lanes")
        args = (f"Build::{name}, {name}_caller, Transfer::copy_{name}_sysv, "
                f"Proof::file, {name}_lanes, id, spec")
        terms.extend([
            bytes_term(name + "_lanes", shared.read_bytes()),
            f"    theorem {name}_changed: Changed({args}) {{",
            f"        replace({args}, Match::mk(Refl(), Refl(), Refl()), lanes)",
            "    }",
        ])
    path = tmp / "replaced.hthr"
    path.write_text("\n".join([*terms, "}", ""]))
    check(path, wire=tmp / "replaced.k1", seconds=1800, arena_fuel=3_000_000_000)


def run_windows(exe, data=None, expected=None, *, args=(), cwd=None):
    # Use a configured Wine installation on this Linux host. The executable
    # is a normal PE file, linked with MinGW's startup code and CRT.
    run = subprocess.run([os.environ.get("WINE", "wine"), exe, *args], cwd=cwd, input=data, text=True,
                         stdout=subprocess.PIPE, check=True, timeout=120)
    if expected is None:
        expected = "33669 calls passed" if data is None else f"{len(data.splitlines())} pairs passed"
    require(run.stdout.strip() == expected, (exe, run.stdout[-300:]))
    print(exe.name, run.stdout.strip(), flush=True)


def readback(tmp, cc, searches, windows=False, proved=None, extra=False, shared=None):
    """Exercise the same three translation units as the Clight linking proof."""
    expected = "33666 copy and search calls passed"
    common = [cc, "-std=c17", "-Wall", "-Wextra", "-Werror", "-pedantic-errors"]
    builds = []
    if proved:
        builds.append(("checked", proved))
    if shared:
        builds.append(("linked", shared))
    for opt in (["-Os", "-O3"] if extra or not proved else ["-O3"]):
        copy = tmp / ("copy_bytes" + opt + ".o")
        subprocess.run([*common, opt, "-c", source("copy_bytes"), "-o", copy], check=True)
        builds.append((opt, copy))
    for build, copy in builds:
        for search in searches:
            exe = tmp / ("readback.exe" if windows else "readback")
            subprocess.run([*common, "-O2", HERE / "readback.c", HERE / "copy_find.c",
                            copy, search, "-o", exe], check=True)
            if windows:
                print(cc, build, copy.name, Path(search).name, flush=True)
                run_windows(exe, expected=expected)
            else:
                out = subprocess.check_output([exe], text=True, timeout=30)
                require(out.strip() == expected, (exe, out))
                print(cc, build, Path(search).name, out.strip(), flush=True)


def windows_caller(tmp, copies):
    cc = drivers()[1][0]
    for name in ("gcc", "clang"):
        exe = tmp / (name + "_windows.exe")
        subprocess.run([cc, "-std=c17", "-O2", "-Wall", "-Wextra", "-Werror",
                        HERE / "caller.c", source("checksum"), tmp / (name + "_windows.o"),
                        "-o", exe], check=True)
        run_windows(exe)
        readback(tmp, cc, [tmp / (name + "_windows.o")], windows=True,
                 proved=copies[name, "windows"], extra=name == "clang")


def direct(tmp, originals):
    """Specialize the compiler proof to the three arguments of the existing C function."""
    heather("build", HERE / "direct/search.hthr", "--root", ".", "--export", "find_byte", "--cache", CACHE,
            "--obj", tmp / "find_byte.o", "--header", tmp / "find_byte.h", "--proof", tmp / "proof_find_byte.hthr",
            seconds=1200)
    # One local word holds the stack alignment. The compiler proof also
    # supplies five words below it. Check the exact files used by C.
    actual = literal((tmp / "find_byte.o").read_bytes())
    header = literal((tmp / "find_byte.h").read_bytes())
    imports = ["import self::proof_find_byte;", "import examples::c::direct::call;",
               "import native::native;", "import native::machine::handed;", "import native::object::exported;"]
    claims = [
        f"    theorem bytes: Proof::file = {actual} {{ Refl() }}",
        f"    theorem header: Proof::header = {header} {{ Refl() }}",
        "    theorem generated: Certified(Proof::file, Proof::find_byte::native.routine.name, 5) {",
        "        λ own address linked xs small c =>",
        "            Proof::find_byte::exported(own, address, linked).serves(xs, (small, ()), c, ((), ()))",
        "    }",
    ]
    if originals:
        imports.extend(["import self::objects;", "import examples::c::object::link;",
                        "import examples::c::direct::paired;"])
        for name in originals:
            claims.extend([
                f"    theorem {name}_same: Interchangeable(Object::{name}_sysv, Proof::file,",
                "        Proof::find_byte::native.routine.name, 5) {",
                f"        pair(Object::Build::{name}, _, _, _, _, Object::{name}_sysv_recognized, generated)",
                "    }",
            ])
    proof = tmp / "direct.hthr"
    proof.write_text("\n".join([*imports, "namespace C::Direct {", *claims, "}", ""]))
    check(proof, wire=tmp / "direct.k1", seconds=1800, arena_fuel=2_000_000_000)


def native(tmp, verified, copies, libraries):
    direct(tmp, verified)
    if verified:
        replace_search(tmp, copies)
    directory = BENCH / "checksum"
    proof = tmp / "proof_checksum.hthr"
    heather("build", directory / "checksum.hthr", "--export", "checksum", "--cache", CACHE,
            "--obj", tmp / "checksum.o", "--header", tmp / "checksum.h", "--proof", proof,
            seconds=1200)
    check(proof, root=directory, seconds=1200)
    for compiler, cc in compilers():
        for name, path in (("caller", HERE / "caller.c"), ("c_find", source("find_byte")),
                           ("c_sum", source("checksum"))):
            if name == "c_find" and compiler in verified:
                continue
            # Check both generated prototypes against the caller's existing declarations.
            headers = ["-include", tmp / "find_byte.h", "-include", tmp / "checksum.h"] if name == "caller" else []
            subprocess.run([cc, "-std=c17", "-O2", "-Wall", "-Wextra", "-Werror", "-pedantic-errors",
                            *headers, "-c", path, "-o", tmp / (name + ".o")], check=True)
        original = verified[compiler].name if compiler in verified else "c_find.o"
        if compiler in verified:
            exercise_link(tmp, compiler, cc, "original")
            exercise_link(tmp, compiler, cc, "lanes")
        readback(tmp, cc, [tmp / original, tmp / "find_byte.o"],
                 proved=copies.get((compiler, "sysv")), extra=compiler == "clang", shared=libraries.get(compiler))
        for search in (original, "find_byte.o"):
            for total in ("c_sum.o", "checksum.o"):
                objs = ["caller.o", search, total]
                exe = tmp / "test_caller"
                subprocess.run([cc, *(tmp / f for f in objs), "-o", exe], check=True)
                output = subprocess.check_output([exe], text=True, timeout=30)
                print(cc, *objs, output.strip(), flush=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--out", type=Path, help="new directory in which to keep the objects, proofs and replay files")
    cli.add_argument("--write", action="store_true", help="update committed graphs after review")
    cli.add_argument("--zlib", type=Path, help="also reproduce the zlib graph from a 1.3.2 source tree")
    cli.add_argument("--drivers", action="store_true", help="also read GCC and MinGW preprocessor output")
    cli.add_argument("--contracts", action="store_true", help="exercise every applicable --prove-as contract")
    cli.add_argument("--cerberus", action="store_true", help="interpret searches, owner recovery and, with --zlib, signed offsets")
    cli.add_argument("--objects", action="store_true", help="prove -Os loops and -O3 Linux copy links, COFF with --drivers")
    cli.add_argument("--native", action="store_true", help="build and link on Linux x86-64")
    cli.add_argument("--wine", action="store_true", help="run the checked COFF files under Wine (implies --drivers --objects)")
    opt = cli.parse_args()
    if opt.wine:
        opt.drivers = opt.objects = True
    require(Path.cwd() == ROOT, "run from the repository root")
    (ROOT / "target").mkdir(exist_ok=True)
    if opt.out:
        opt.out = opt.out.resolve()
        opt.out.mkdir(parents=True)
    with (nullcontext(opt.out) if opt.out else tempfile.TemporaryDirectory(dir=ROOT / "target")) as scratch:
        tmp = Path(scratch)
        fixtures(tmp, opt)
        database(tmp)
        if opt.drivers:
            gcc_inventory(tmp)
        independent(tmp)
        proof_controls(tmp)
        if opt.contracts:
            contracts(tmp, opt)
            if opt.drivers:
                gcc_contracts(tmp, opt.zlib)
            compare_imports(tmp, opt)
        memory_controls(tmp)
        import tactic_checks
        tactic_checks.exercise(tmp)
        controls(tmp, opt.cerberus)
        if opt.cerberus:
            owners_in_cerberus()
        if opt.cerberus and opt.zlib:
            offsets_in_cerberus(tmp, opt.zlib)
        claims = tmp / "claims.hthr"
        claims.write_text("".join(f"import examples::c::{unit.stem};\n"
                                  for unit in sorted(HERE.glob("*.hthr"))))
        check(claims, wire=tmp / "claims.k1", seconds=600)
        text = tmp / "definitions.hthr"
        text.write_text("import examples::c::source::relink;\nimport examples::c::source::rejections;\n"
                        "import examples::c::source::typedef_tests;\n")
        check(text, wire=tmp / "definitions.k1", seconds=600)
        store = tmp / "store.hthr"
        store.write_text("import examples::c::store::controls;\nimport examples::c::store::replace;\n")
        check(store, wire=tmp / "store.k1", seconds=600)
        record = tmp / "records.hthr"
        record.write_text("import examples::c::record::controls;\nimport examples::c::record::source;\n"
                          "import examples::c::store::word;\n")
        check(record, wire=tmp / "records.k1", seconds=600)
        offsets = tmp / "offsets.hthr"
        offsets.write_text("import examples::c::position::controls;\n")
        check(offsets, wire=tmp / "offsets.k1", seconds=600)
        setters = tmp / "setters.hthr"
        setters.write_text("import examples::c::buffer::controls;\nimport examples::c::buffer::result;\n"
                           "import examples::c::store::neighbors;\n")
        check(setters, wire=tmp / "setters.k1", seconds=600)
        pointers = tmp / "pointers.hthr"
        pointers.write_text("import examples::c::pointer::controls;\n")
        check(pointers, wire=tmp / "pointers.k1", seconds=600)
        members = tmp / "members.hthr"
        members.write_text("import examples::c::field::controls;\nimport examples::c::object::names;\n")
        check(members, wire=tmp / "members.k1", seconds=600)
        conversions = tmp / "conversions.hthr"
        conversions.write_text("import examples::c::convert::controls;\n")
        check(conversions, wire=tmp / "conversions.k1", seconds=600)
        enums = tmp / "enums.hthr"
        enums.write_text("import examples::c::enums::controls;\n")
        check(enums, wire=tmp / "enums.k1", seconds=600)
        if opt.objects:
            import field_checks
            constant_rule(tmp)
            literal_controls(tmp, opt.drivers)
            pointer_rule(tmp)
            field_checks.exercise(tmp)
            field_checks.conversions(tmp)
        verified = objects(tmp, opt.drivers) if opt.objects else {}
        copies = copy_objects(tmp, opt.drivers) if opt.objects else {}
        libraries = hosted_objects(tmp) if opt.objects else {}
        if opt.objects:
            count_objects(tmp, opt.drivers, opt.native, opt.wine)
            linked_callers(tmp, verified, copies)
        if opt.wine:
            windows_caller(tmp, copies)
        if opt.native:
            native(tmp, verified, copies, libraries)


if __name__ == "__main__":
    main()
