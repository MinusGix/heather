#!/usr/bin/env python3
"""Try the same search path proof generator on several builds of one translation unit."""

import argparse
from collections import Counter
import json
import os
from pathlib import Path
import subprocess
import sys

from audit import symbols
from check import bytes_term, targets
from compare import subject
from compile_commands import Unsupported
import edits
from k1 import ROOT, check, heather, require
import object_tables
from read import sha256
import search_paths as paths
from validate import SOURCE

OPTIONS = ["-O0", "-Og", "-O1", "-O2", "-O3", "-Os", "-Oz"]


def imports(folder, unit, build, opt):
    """Compile one preprocessed file and select both definitions in exactly those bytes."""
    _, data, _ = edits.compile_one(folder, unit, "input", *build, opt)
    second = folder / "find_in_lanes"
    second.mkdir()
    rec, expanded, _ = edits.expansion(unit, "find_in_lanes", *build, opt)
    require(expanded == (folder / "expanded.i").read_bytes(), "the two selections saw different input")
    edits.write(second / "receipt.json", rec)
    (second / "expanded.i").write_bytes(expanded)
    return data, [second, folder]


def block(label, shape, terms, name, start):
    leaf = object_tables.leaf(name, start, f"{shape}::code.bytes()")
    claim = paths.conclude(f"{shape}::loop", f"{shape}::paths")
    return "\n\n".join([f"namespace {label} {{", *terms, SOURCE, leaf, claim, "}"])


def prepare(out, unit, build, opt, label, shapes):
    family, abi, cc, flags = build
    platform = "linux" if abi == "sysv" else "windows"
    folder = out / label
    data, selected = imports(folder, unit, build, opt)
    obj = folder / "find.o"
    hints = symbols(obj)
    receipt = json.loads((folder / "receipt.json").read_bytes())
    record = dict(compiler=cc, family=family, abi=abi, option=opt,
                  command=receipt["compile"], direct=receipt["direct"],
                  object_sha256=sha256(data), direct_sha256=receipt["direct_sha256"], functions={})
    blocks = {}
    for index, source in enumerate(selected):
        terms, info = subject(source, "input", "function")
        name = info["function"]
        require(info["model"] == ("lp64" if abi == "sysv" else "llp64"), info)
        spec = dict(source=info)
        record["functions"][name] = spec
        try:
            h = hints.get(name)
            if not h or h["binding"] != "T":
                raise Unsupported("no global text symbol")
            plan = paths.propose(obj, abi, h["offset"], h["size"])
            key = abi, plan.body
            group = shapes.setdefault(plan.namespace, {})
            if key not in group:
                group[key] = (f"shape{len(group)}", plan)
        except Unsupported as exc:
            spec["refusal"] = str(exc)
            continue
        shape, _ = group[key]
        part = "selected" + str(index)
        spec.update(shape=shape, offset=h["offset"], namespace=plan.namespace, **plan.description(),
                    theorem=f"C::Object::{plan.namespace}::Builds::{label}::{part}::accepted")
        blocks.setdefault(plan.namespace, []).append(block(part, shape, terms, name, h["offset"]))
    if not blocks:
        return record, {}
    table = object_tables.directory(platform, data)
    preamble = [f"namespace {label} {{", f"    fn abi → Target {{ Target::{abi} }}", bytes_term("object", data), table]
    return record, {k: "\n\n".join([*preamble, *items, "}"]) for k, items in blocks.items()}


def drivers(args):
    for family, abi, cc, flags in targets(args.windows):
        yield family, abi, cc, flags
        if family == "clang":
            for extra in args.extra_clang:
                yield family, abi, extra, flags
        elif abi == "sysv":
            for extra in args.extra_gcc:
                yield family, abi, extra, flags


def proofs(namespace, records, bodies, shapes):
    """Limit each check and replay. Each namespace has a different memory contract."""
    labels = list(bodies)
    prefix, size = ("spills", 2) if namespace == "Spill" else ("builds", 2 * len(OPTIONS))
    imports = next(iter(shapes.values()))[1].imports
    for start in range(0, len(labels), size):
        group = labels[start:start + size]
        name = prefix + ("" if start == 0 else f"_{start // size + 1}") + ".hthr"
        used = set()
        for label in group:
            for fn in records[label]["functions"].values():
                if fn.get("namespace") == namespace:
                    fn["proof"] = name
                    used.add(fn["shape"])
        decls = ["namespace " + shape + " {\n" + plan.declaration + "\n}"
                 for shape, plan in shapes.values() if shape in used]
        yield name, "\n\n".join([
            imports, f"namespace C::Object::{namespace}::Builds {{", *decls, *(bodies[k] for k in group), "}\n"])


def collect(out, builds):
    unit = out / "neighbors.c"
    edits.neighbor_unit(unit)
    source_hash = sha256(unit.read_bytes())
    records, bodies, shapes = {}, {}, {}
    for j, build in enumerate(builds):
        family, abi, cc, _ = build
        # read.translation_unit uses the CLANG selected for this process.
        if family == "clang":
            os.environ["CLANG"] = cc
        version = subprocess.check_output([cc, "--version"], text=True).splitlines()[0]
        print(version, abi, flush=True)
        for opt in OPTIONS:
            label = f"build{j}_{opt[1:]}"
            record, body = prepare(out, unit, build, opt, label, shapes)
            record["version"] = version
            records[label] = record
            require(sha256(unit.read_bytes()) == source_hash, "the source changed during the build")
            count = sum("shape" in f for f in record["functions"].values())
            print(" ", opt, count, "candidates", flush=True)
            for namespace, chunk in body.items():
                bodies.setdefault(namespace, {})[label] = chunk
    require(shapes, "no proof candidates")
    files = {}
    for namespace, chunks in bodies.items():
        files.update(proofs(namespace, records, chunks, shapes[namespace]))
    for record in records.values():
        names = {f["proof"] for f in record["functions"].values() if "proof" in f}
        if len(names) == 1:
            record["proof"], = names
    counts = {namespace: len(group) for namespace, group in shapes.items()}
    return files, dict(source_sha256=source_hash, distinct_paths=sum(counts.values()), paths=counts, builds=records)


def stack_changes(root, out):
    """Re-import actual altered instructions, including the revised displacement."""
    folder = out / "build0_O0"
    obj = folder / "find.o"
    src = folder / "find_in_lanes"
    terms, info = subject(src, "input", "function")
    name = info["function"]
    h = symbols(obj)[name]
    data = obj.read_bytes()
    start = object_tables.elf(data)[2] + h["offset"]
    end = start + h["size"]
    code = data[start:end]
    require(code.count(b"\x38\x45\xdc") == 1 and code.endswith(b"\x48\x8b\x45\xf8\x5d\xc3")
            and code.count(b"\x45\xf8") == 5, "expected the GCC 14 -O0 loop for stack controls")
    variants = {
        "key": code.replace(b"\x38\x45\xdc", b"\x38\x45\xdd"),
        "result": code[:-3] + b"\xe0\x5d\xc3",
        # Move every use of i, including the proposed slot, to the return address.
        "return_slot": code.replace(b"\x45\xf8", b"\x45\x08"),
    }
    for label, changed in variants.items():
        obj = root / (label + ".o")
        altered = data[:start] + changed + data[end:]
        obj.write_bytes(altered)
        plan = paths.propose(obj, "sysv", h["offset"], h["size"])
        require(plan.body == changed, "did not reimport the modified instructions")
        if label == "return_slot":
            require(plan.stack["slots"]["index"]["offset"] == 0, "expected the index at the return address")
        yield label, paths.certificate(terms, name, "linux", "sysv", altered, h["offset"], plan, SOURCE)


def controls(root, out):
    """The decoder and the path proof must catch different mistakes."""
    from dataclasses import replace
    from field_checks import refuses

    root.mkdir()
    folder = out / "build0_Os"
    obj = folder / "find.o"
    terms, info = subject(folder / "find_in_lanes", "input", "function")
    name = info["function"]
    h = symbols(obj)[name]
    start = h["offset"]
    data = obj.read_bytes()
    code = paths.disassemble(obj, start, h["size"])
    load, = [i for i in code.values() if i.op == "read"]
    require(load.data == bytes.fromhex("381407"), "expected CMP with DL for the register control")
    offset = object_tables.elf(data)[2] + start + load.pc
    require(data[offset:offset + 3] == load.data, "unexpected comparison position")

    def candidate(file, ins):
        proposed = {**code, load.pc: ins}
        plan = paths.register_proof("sysv", proposed)
        return paths.certificate(terms, name, "linux", "sysv", file, start, plan, SOURCE)

    # Change the comparison to CL in both the object and the quoted
    # bytes. First keep the old disassembly, then correct that too.
    # The old invariant still says the needle is in DL.
    altered = bytearray(data)
    altered[offset + 1] = 0x0c
    wrong = replace(load, data=bytes(altered[offset:offset + 3]))
    refuses(root / "decode.hthr", candidate(altered, wrong), "decoded")
    corrected = replace(wrong, asm=load.asm.replace("Gpr::rdx", "Gpr::rcx"))
    refuses(root / "register.hthr", candidate(altered, corrected), "step", marker="Compare::equal")
    print("Rejected the wrong disassembly and the correctly decoded comparison against CL.", flush=True)
    for label, text in stack_changes(root, out):
        if label == "return_slot":
            refuses(root / (label + ".hthr"), text, ("entry", "step"), "index(v).inside(", "left: false")
        else:
            slot, distance = ("needle", 35) if label == "key" else ("index", 32)
            refuses(root / (label + ".hthr"), text, "step", "type mismatch", f"Asm::back({distance})",
                    marker=f"g.reads({slot}(v)")
    print("Rejected the wrong key, a different return value and the index on the return address.", flush=True)


def run(args):
    out = args.out.resolve()
    out.mkdir(parents=True)
    files, report = collect(out, list(drivers(args)))
    saved = out / "results.json"
    report.update(status="unchecked", proofs={})
    for name, text in files.items():
        src = out / name
        src.write_text(text)
        heather("fmt", "--write", "--quiet", src, seconds=600)
        report["proofs"][name] = dict(proof_sha256=sha256(src.read_bytes()))
    edits.write(saved, report)
    for name, result in report["proofs"].items():
        src = out / name
        wire = src.with_suffix(".k1")
        checked = check(src, wire=wire, seconds=2400, arena_fuel=3_000_000_000)
        result.update(checked=checked, wire_sha256=sha256(wire.read_bytes()))
        edits.write(saved, report)
    cases = [f for r in report["builds"].values() for f in r["functions"].values()]
    if args.controls:
        controls(out / "controls", out)
    count = sum("shape" in f for f in cases)
    report.update(status="checked",
                  summary=dict(function_builds=len(cases), validated=count, no_verdict=len(cases) - count),
                  controls=args.controls)
    edits.write(saved, report)
    print(f"Checked {count} of {len(cases)} function builds "
          f"using {report['distinct_paths']} distinct path proofs.")
    for why, n in Counter(f["refusal"] for f in cases if "refusal" in f).items():
        print(f"No verdict on {n} cases. {why}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--controls", action="store_true",
                        help="change register and stack operands in GCC 14 -Os and -O0 objects")
    parser.add_argument("--windows", action="store_true", help="include MinGW and Windows-targeting Clang")
    parser.add_argument("--extra-gcc", action="append", default=[], help="additional native GCC executable")
    parser.add_argument("--extra-clang", action="append", default=[], help="additional Clang executable")
    args = parser.parse_args()
    if Path.cwd() != ROOT or args.out.exists():
        parser.error("run from the Heather root and use a new output directory")
    try:
        run(args)
    except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as exc:
        if getattr(exc, "stdout", None):
            print(exc.stdout, file=sys.stderr)
        sys.exit(str(exc))


if __name__ == "__main__":
    main()
