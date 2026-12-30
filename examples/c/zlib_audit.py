#!/usr/bin/env python3
"""Build trusted zlib 1.3.2, inventory all definitions and check selected object proofs."""

import argparse
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from audit import inventory, report
import gz_records
import literals
from matrix import compare, measure
from check import (HERE, ROOT, CACHE, GZLIB_SOURCE, ZLIB_SOURCE, bytes_term, check, compilers, drivers, fixture, heather, limit_fixture,
                   literal, require, wrapper_fixture, zlib_bodies, zlib_fixture)
from read import Reader, invoke, module, sha256, source_proof
from zlib_build import build_library, cases, link, windows_library


def selected(tmp, unit, tree, expanded):
    """Re-import the definitions on the exact build command for this object."""
    name = Path(unit["source"]).name
    if name == "zutil.c":
        fn, = (f for f in unit["definitions"] if f["function"] == "zlibVersion")
        fn["expanded_definition"] = expanded[slice(*fn["definition"])].decode("ascii")
        return
    if name not in {"compress.c", "gzlib.c"}:
        return
    target = unit["profile"]
    require(target in ("linux", "mingw"), f"unexpected target {target}")
    if name == "compress.c":
        require(unit["source_sha256"] == ZLIB_SOURCE, "expected zlib 1.3.2 compress.c")
        zlib_fixture(tmp, zlib_bodies(tree, target), target)
        functions = ["compressBound_z", "compressBound"]
    else:
        require(unit["source_sha256"] == GZLIB_SOURCE, "expected zlib 1.3.2 gzlib.c")
        limit_fixture(tmp, tree, target=target)
        gz_records.inspect(unit, tree, expanded)
        functions = ["gz_intmax"]
    for function in functions:
        fn, = (f for f in unit["definitions"] if f["function"] == function)
        require(fn.get("symbol") and "graph_sha256" in fn, fn)
        receipt = {}
        Reader(tree, target).program(function, receipt)
        fn["import"] = receipt
        text = expanded[slice(*receipt["definition"])]
        fn["expanded_definition"] = text.decode("ascii")
        if function == "compressBound_z":
            fixture(tmp, "source/zlib.hthr",
                    "// Preprocessed from zlib 1.3.2 compress.c (see ../ZLIB-LICENSE).\n"
                    + module([], [source_proof(function, text)], "zlib_graph"), False)
        elif function == "compressBound":
            wrapper_fixture(tmp, text)


def instruction(dump, label):
    # Supply the bytes and both signed displacements. Heather checks
    # decoding and follows the jumps at any admissible load address.
    pattern = rf"^([0-9a-f]+) <{re.escape(label)}>:\n\s*[0-9a-f]+:\s*((?:[0-9a-f]{{2}} )+)"
    (pc, data), = re.findall(pattern, dump, re.M)
    return int(pc, 16), bytes.fromhex(data)


def dispatch(library, ident):
    dump = invoke(["objdump", "-d", "-Mintel", str(library)]).decode()
    pc, jump = instruction(dump, "compressBound")
    stub, read = instruction(dump, "compressBound_z@plt")
    require(len(jump) == 5 and len(read) == 6, "unexpected jump sequence")
    rel, offset = [int.from_bytes(data[-4:], "little", signed=True) for data in (jump, read)]
    require(pc + len(jump) + rel == stub, "wrapper does not jump to this stub")
    slot = stub + len(read) + offset
    rows = invoke(["readelf", "-Wr", str(library)]).decode().splitlines()
    entries = [r.split() for r in rows if "R_X86_64_JUMP_SLOT" in r]
    require(any(int(r[0], 16) == slot and r[4].split("@")[0] == "compressBound_z" for r in entries),
            "missing dynamic relocation for the callee")
    observations = {"file": str(library), "sha256": sha256(library.read_bytes()),
                    "entry": pc, "jump": jump.hex(), "stub": stub, "read": read.hex(), "slot": slot}
    entry = literal(jump)
    plt = literal(read)
    a, b = rel % (1 << 64), offset % (1 << 64)
    proof = f"""    fn {ident} → Dispatch {{
        Dispatch::mk({entry}, {a},
            AsmLine::encoded_right(features, asm({list(jump)}, Asm::jmp({a})), Refl()).decodes,
            {plt}, {b},
            AsmLine::encoded_right(features, asm({list(read)}, indirect({b})), Refl()).decodes)
    }}"""
    return observations, proof


def control(out, unit):
    """Change just the additive constant in a private file, compile and prove a mismatch at zero."""
    source = Path(unit["source"])
    original = source.read_bytes()
    require(sha256(original) == ZLIB_SOURCE and original.count(b"+ 13;") == 1, "control site changed")
    dest = out / "control"
    dest.mkdir()
    changed = dest / "compress.c"
    obj = dest / "changed.o"
    changed.write_bytes(original.replace(b"+ 13;", b"+ 12;"))
    compiler, mode, *rest = unit["preprocess"]
    require(mode == "-E" and rest.count(str(source)) == 1, "expected an absolute source path")
    rest[rest.index(str(source))] = str(changed)
    subprocess.run([compiler, "-c", *rest, "-o", obj], check=True, cwd=unit["build"]["directory"])
    return [bytes_term("changed", obj.read_bytes()),
            '    theorem control: Control::Mismatch(changed) {',
            '        Control::mismatch(changed, base_of(changed, b"compressBound_z", 12), Refl())',
            '    }']


def claims(terms, unit, compiler, label):
    """Keep complete ELF files in the claim, never a disassembler's instruction list."""
    obj = Path(unit["object"])
    data = obj.read_bytes()
    require(sha256(data) == unit["object_sha256"], "object changed since enumeration")
    key = f"obj_{label}_{unit['entry']}"
    terms.append(bytes_term(key, data))
    windows = unit["profile"] == "mingw"
    require(windows == (compiler == "mingw"), "build and compiler targets differ")
    layout = "LLP64" if windows else "LP64"
    target = "Object::Target::windows" if windows else "Object::Target::sysv"
    if windows and Path(unit["source"]).name == "compress.c":
        terms.append(f'    theorem {key}_reject_relocation: '
                     f'Object::Coff::body({key}, b"compress2_z", 256) = None {{ Refl() }}')
    for name, role in [("compressBound_z", "size"), ("compressBound", "wrapper"), ("gz_intmax", "int_limit")]:
        for fn in unit["definitions"]:
            if fn["function"] != name:
                continue
            title = key + "_" + role
            if role == "wrapper" and fn["symbol"]["size"] == 5:
                require(obj.parent.name == "zlib.dir", "unexpected transfer in static object")
                path = key + "_dispatch"
                library = Path(unit["database"]).parent / "libz.so"
                fn["linked_observation"], term = dispatch(library, path)
                terms.append(term)
                terms.append(f"    theorem {title}: Routed({key}, {path}) {{\n"
                             f"        route({key}, {path}, {key}_size, Refl())\n    }}")
                kind = "resolved jump"
            else:
                if role == "int_limit":
                    # The line markers contain the build's absolute source path.
                    text = key + "_source"
                    value = literal(fn["expanded_definition"].encode("ascii"))
                    terms.append(f"    fn {text} → Source::Text {{ {value} }}")
                    parsed = "Refl()"
                else:
                    text = "Expanded::" + name
                    parsed = "Parsed::" + (layout + "::" if role == "wrapper" else "") + name
                variant = "Variant::" + compiler
                if compiler == "gnu":
                    variant = "Variant::gnu(Base::argument)" if role == "int_limit" else f'identify_gnu({key}, b"{name}")'
                terms.append(f"    theorem {title}: Certificate({key}, Role::{role}, {target}, {text}) {{\n"
                             f"        certify({key}, Role::{role}, {variant}, {text}, {parsed}, Refl())\n"
                             "    }")
                kind = "body"
            yield fn, {"kind": kind, "theorem": "C::ZObject::" + title}
    if "records" in unit:
        yield from gz_records.claims(terms, unit, compiler, key, data)


def string_claim(terms, unit, label, cc):
    """A static archive needs a linked caller before the displacement has a value."""
    build = Path(unit["build"]["directory"])
    variant = unit["group"].split()[-1]
    image = gz_records.link_caller(Path(unit["source"]).parent, build, cc, unit["profile"] == "mingw",
                                   "zlibVersion", "literal", variant)
    fn, = (f for f in unit["definitions"] if f["function"] == "zlibVersion")
    file = Path(unit["object"]).read_bytes()
    require(fn["symbol"] and sha256(file) == unit["object_sha256"], "expected the original zutil object")
    data = fn["expanded_definition"].encode("ascii")
    key = f"obj_{label}_{unit['entry']}"
    detail = fn["literal"] = {}
    body, claim = literals.terms(key, "zlibVersion", data, unit["profile"], file, image, detail)
    terms.append(body)
    return fn, claim


def verify(out, databases):
    terms = ["import examples::c::zobject::dispatch;", "import examples::c::zobject::control;",
             "import examples::c::record::machine;",
             "import examples::c::position::machine;",
             "import examples::c::buffer::machine;",
             "import examples::c::object::files;", "import std::data::list::list;", "import std::core::option;",
             "import x86::Thread::Asm;", "import x86::Thread::Encoded;", "\nnamespace C::ZObject {"]
    units = []
    strings = [literals.IMPORTS]
    pending = []
    obligations = {}
    with tempfile.TemporaryDirectory(dir=out) as tmp:
        def inspect(unit, tree, expanded):
            selected(Path(tmp), unit, tree, expanded)

        for label, compiler, cc, db in databases:
            print("Reading", db, flush=True)
            current = list(inventory(db, label, inspect, driver=cc))
            units.extend(current)
            for u in current:
                if "object" not in u:
                    continue
                dest = Path(u["object"]).parent.name
                require(dest in ("zlib.dir", "zlibstatic.dir"), dest)
                u["group"] += " shared" if dest == "zlib.dir" else " static"
                measure(u)
                if Path(u["source"]).name == "zutil.c":
                    selected_claims = [string_claim(strings, u, label, cc)]
                elif Path(u["source"]).name in ("compress.c", "gzlib.c"):
                    selected_claims = claims(terms, u, compiler, label)
                else:
                    continue
                for fn, certificate in selected_claims:
                    obligations.setdefault(u["group"], []).append(fn["function"])
                    pending.append((fn, certificate))
    report(out, units)
    require(all("unparsed" not in u and "unavailable" not in u for u in units), "incomplete build inventory")
    expected = sorted(["compressBound", "compressBound_z", "gz_intmax", "zlibVersion", *gz_records.OPERATIONS])
    for label, *_ in databases:
        for variant in ("shared", "static"):
            group = f"{label} {variant}"
            actual = sorted(obligations.get(group, []))
            require(actual == expected, f"{group} has unexpected proof obligations {actual}")
    for name in ("compressBound_z", "gz_intmax"):
        graphs = {fn["graph_sha256"] for fn, _ in pending if fn["function"] == name}
        require(len(graphs) == 1, f"different graph for {name} across the builds")
    original, = (u for u in units if u["group"] == "gcc shared" and Path(u["source"]).name == "compress.c")
    terms.extend(control(out, original))
    versions = out / "versions.hthr"
    versions.write_text("\n\n".join(strings))
    check(versions, wire=out / "versions.k1", seconds=1200, arena_fuel=2_000_000_000)
    proof = out / "library.hthr"
    proof.write_text("\n".join(terms + ["}"]) + "\n")
    check(proof, wire=out / "library.k1", seconds=1800, arena_fuel=2_000_000_000)
    for fn, certificate in pending:
        fn["certificate"] = certificate
    report(out, units)
    (out / "functions.md").write_text(compare(units))
    print("Negative control proved. At zero the changed object returns 12 and the original source requires 13.")
    return units


def redirect(out, units):
    """Prove the actual linked jumps with the generated object installed at the resolved address."""
    heather("build", HERE / "size.hthr", "--root", ".", "--export", "compressBound_z", "--cache", CACHE,
            "--obj", out / "bound.o", "--header", out / "bound.h", "--proof", out / "generated.hthr",
            seconds=1200)
    actual = literal((out / "bound.o").read_bytes())
    header = literal((out / "bound.h").read_bytes())
    routine = "Proof::compressBound_z::native.routine.name"
    terms = [
        "import self::generated;", "import self::library;", "import examples::c::direct::redirect;",
        "import native::native;", "import native::machine::handed;", "import native::object::exported;",
        "", "namespace C::Direct {",
        f"    theorem bytes: Proof::file = {actual} {{ Refl() }}",
        f"    theorem header: Proof::header = {header} {{ Refl() }}",
        f"    theorem generated: BoundExport(Proof::file, {routine}) {{",
        "        λ own address linked n =>",
        "            Proof::compressBound_z::exported(own, address, linked).serves(n, ((), ()))",
        "    }",
    ]
    observations = {}
    for unit in units:
        if unit["profile"] != "linux" or not unit["group"].endswith(" shared"):
            continue
        for fn in unit["definitions"]:
            if fn["function"] != "compressBound":
                continue
            label = unit["group"].split()[0]
            routed = fn["certificate"]["kind"] == "resolved jump"
            observations[label] = routed
            if not routed:
                continue
            slot = fn["linked_observation"]
            require(sha256(Path(slot["file"]).read_bytes()) == slot["sha256"], "linked library changed")
            key = fn["certificate"]["theorem"].removeprefix("C::").removesuffix("_wrapper")
            terms.extend([
                f"    theorem {label}_replaced: Redirected({key}, {key}_dispatch, Proof::file, {routine}) {{",
                f"        redirect(_, _, _, _, {key}_wrapper, generated)",
                "    }",
            ])
    require(any(observations.values()), "no wrapper routed through the PLT")
    proof = out / "redirected.hthr"
    proof.write_text("\n".join([*terms, "}", ""]))
    check(proof, wire=out / "redirected.k1", seconds=1800, arena_fuel=3_000_000_000)
    return observations


def exercise(out, observations, wine, drivers_by_label):
    """Call the very same libraries and replacement for the concrete Linux and Wine tests."""
    if observations:
        data = cases()
        for label, expected in observations.items():
            cc = drivers_by_label[label]
            bound = link(out, out / "source", out / label, cc, data)
            require(expected == bound, f"{label} unexpected dynamic binding")
    if wine:
        windows_library(out, out / "source", out / "mingw", drivers_by_label["mingw"])


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("source", type=Path, help="zlib 1.3.2 source tree")
    cli.add_argument("--out", type=Path, required=True, help="new directory for builds and proof evidence")
    cli.add_argument("--interposition", action="store_true", help="repeat Clang with -fsemantic-interposition")
    cli.add_argument("--extra-gcc", action="append", default=[], metavar="CC",
                     help="also build with another GCC major version, e.g. gcc-15 (repeatable)")
    cli.add_argument("--mingw", action="store_true", help="include the MinGW-w64 DLL and static build")
    cli.add_argument("--replacement", action="store_true", help="prove and run a Linux callee replacement")
    cli.add_argument("--wine", action="store_true", help="build and run the MinGW-w64 DLL and static build")
    opt = cli.parse_args()
    require(Path.cwd() == ROOT, "run from the repository root")
    out = opt.out.resolve()
    require(not out.is_relative_to(opt.source.resolve()), "build outside the zlib source tree")
    out.mkdir(parents=True)
    # CMake can rename zconf.h in the source tree.
    private = out / "source"
    shutil.copytree(opt.source, private, ignore=shutil.ignore_patterns(".git", "build"))
    gcc, clang = compilers()
    runs = [("gcc", "gnu", gcc[1], "")]
    if opt.extra_gcc:
        def major(driver):
            value = invoke([driver, "-dumpversion"]).split(b".")[0].strip()
            require(value.isdigit(), f"expected a GCC version from {driver}")
            return int(value)

        versions = {major(gcc[1])}
        for cc in opt.extra_gcc:
            version = major(cc)
            require(version not in versions, f"duplicate GCC major version {version}")
            versions.add(version)
            runs.append((f"gcc{version}", "gnu", cc, ""))
    runs.append(("clang", "llvm", clang[1], ""))
    if opt.interposition:
        runs.append(("clang_interposition", "llvm", clang[1], "-fsemantic-interposition"))
    if opt.mingw or opt.wine:
        runs.append(("mingw", "mingw", drivers()[1][0], ""))
    databases = []
    for label, compiler, cc, flags in runs:
        build = out / label
        print("Building", cc, flags, flush=True)
        build_library(private, build, cc, flags, compiler == "mingw", both=True)
        databases.append((label, compiler, cc, build / "compile_commands.json"))
    units = verify(out, databases)
    exercise(out, redirect(out, units) if opt.replacement else {}, opt.wine,
             {label: cc for label, _, cc, _ in runs})
    for label, compiler, cc, _ in runs:
        gz_records.exercise(out, private, out / label, cc, compiler == "mingw", opt.wine)


if __name__ == "__main__":
    main()
