#!/usr/bin/env python3
"""Compare a real GOT load into RDX with its relaxed LEA in two links of the same ELF object."""

import argparse
import json
from pathlib import Path
import struct
import subprocess

from check import literal
from k1 import ROOT, check, heather, require, verify_replay
import lift_code
import lift_input
from read import sha256
from relocate import Mapping, unique


def identity(obj, name, image, link_map):
    data = obj.read_bytes()
    mapping = Mapping(obj, data, image, link_map)
    row, body = lift_input.read(obj, name, image=image, mapping=mapping)
    require(row["extent"] == "ELF symbol" and body == data, "expected the complete ELF function")
    return row


def choose(a, b):
    require(a["object_sha256"] == b["object_sha256"] and a["name"] == b["name"] and
            a["linked"]["address"] == b["linked"]["address"], "different objects or function addresses")
    left, right = a["relocation"], b["relocation"]
    require(not left["relaxed"], "the first link already relaxed a relocation")
    at = unique(right["relaxed"], "relaxed load")
    index, patch = unique(((i, f) for i, f in enumerate(right["fields"]) if f["at"] == at), "opcode fixup")
    require(dict(patch, via="got") == left["fields"][index] and patch["kind"] == 42, "different relocations")
    sym = patch["symbol"]

    def value(rel, via):
        return unique((d for d in rel["values"] if d["symbol"] == sym and d["via"] == via), "symbol resolution")

    old, new = value(left, "got"), value(right, "direct")
    require(old["name"] == new["name"] and old.get("loader", {}).get("addend") == new["address"],
            "expected a RELATIVE relocation through the GOT")
    offset = at - a["start"] - 3

    def instruction(row, op):
        r = unique((r for r in row["lines"] if r["offset"] == offset), "instruction at the relaxation")
        raw = bytes.fromhex(r["bytes"])
        require(len(raw) == 7 and raw[:3] == bytes((0x48, op, 0x15)), "expected a RIP-relative MOV or LEA into RDX")
        return dict(raw=r["bytes"], disp=int.from_bytes(raw[3:], "little", signed=True) % 2**64)

    return dict(pc=a["linked"]["address"], offset=offset, symbol=sym, field=index, callee=old["name"],
                slot=old["address"], dest=new["address"], loader=old["loader"],
                mov=instruction(a, 0x8B), lea=instruction(b, 0x8D))


def assignment(r, ns):
    fn = f"Lift::{ns}::{lift_code.symbol(r)}"
    return f"Link::mk({fn}::interval, Lift::{ns}::addresses, {fn}::features, {fn}::lines)"


def claim(row, s):
    pc, offset = s["pc"], s["offset"]
    op = pc + offset
    da, db = s["mov"]["disp"], s["lea"]["disp"]
    slot, dest = s["slot"], s["dest"]
    fn = lift_code.symbol(row)
    name = f"Lift::SlotLoad::{fn}::name"
    refl = ", ".join(["Refl()"] * 10)
    return lift_code.imports([row]) + f"""
import examples::c::object::transition;
import self::load;
import self::address;

namespace C::Object::Materialize::Measured {{
    fn old → Link {{ {assignment(row, "SlotLoad")} }}

    fn new → Link {{ {assignment(row, "GetAddress")} }}

    fn a → Fragment {{ Fragment::mk({op}, {literal(bytes.fromhex(s["mov"]["raw"]))}) }}

    fn b → Fragment {{ Fragment::mk({op}, {literal(bytes.fromhex(s["lea"]["raw"]))}) }}

    fn row → List<Byte> {{ {literal(bytes.fromhex(s["loader"]["raw"]))} }}

    fn symbol → List<Byte> {{ {literal(s["callee"].encode())} }}

    theorem load: Checked(true, a, {da}, {slot}) {{
        Checked::mk(Fragment::Checked::mk(Refl(), Code::decoded(code(true, {da}), Refl(), λ _ _ => Refl(), λ _ _ => Refl())),
            Refl())
    }}

    theorem lea: Checked(false, b, {db}, {dest}) {{
        Checked::mk(Fragment::Checked::mk(Refl(), Code::decoded(code(false, {db}), Refl(), λ _ _ => Refl(), λ _ _ => Refl())),
            Refl())
    }}

    theorem pair: Pair(a, b, {da}, {db}, {slot}, {dest}, row) {{
        Pair::mk(load, lea, Refl(), Refl(), Refl())
    }}

    theorem left: Site(Lift::SlotLoad::object, {name}, old, {pc}, {offset}, a, true, {da}) {{
        Site::mk(Lift::SlotLoad::{fn}::checked, Refl(), Refl(), Fragment::Part::mk(Refl(), Refl()), Refl(), Refl())
    }}

    theorem right: Site(Lift::SlotLoad::object, {name}, new, {pc}, {offset}, b, false, {db}) {{
        Site::mk(Lift::GetAddress::{fn}::checked, Refl(), Refl(), Fragment::Part::mk(Refl(), Refl()), Refl(), Refl())
    }}

    theorem rewrite: Rewrite(Lift::SlotLoad::object, {name}, symbol, old, new,
        {pc}, {offset}, {s["symbol"]}, {s["field"]}, a, b, {da}, {db}, {slot}, {dest}, row)
    {{
        Rewrite::mk(left, right, {refl}, pair)
    }}
}}
"""


def controls(out, old, chosen):
    """Check the raw relocation row, the selected register and the named function."""
    from copy import deepcopy
    from field_checks import refuses

    folder = out / "controls"
    folder.mkdir()

    def source(s):
        return claim(old, s).replace("import self::", "import super::")

    positive = source(chosen)
    path = folder / "unchanged.hthr"
    path.write_text(positive)
    check(path, seconds=600)
    rejected = []

    def reject(key, edit, failed, end=None):
        text = source(edit)
        require(text != positive, "empty control " + key)
        if end:
            text = text.split("    theorem " + end)[0] + "}\n"
        refuses(folder / (key + ".hthr"), text, failed)
        rejected.append(key)

    for field, i in [("offset", 0), ("type", 8), ("symbol", 12), ("addend", 16)]:
        record = deepcopy(chosen)
        bad = bytearray.fromhex(record["loader"]["raw"])
        bad[i] ^= 1
        record["loader"]["raw"] = bad.hex()
        reject(field, record, "pair", "left:")
    for key, op, goal, end in [("load-register", "mov", "load", "lea:"), ("lea-register", "lea", "lea", "pair:")]:
        record = deepcopy(chosen)
        bad = bytearray.fromhex(record[op]["raw"])
        bad[2] ^= 8
        record[op]["raw"] = bad.hex()
        reject(key, record, goal, end)
    reject("name", dict(chosen, callee=chosen["callee"] + "_"), "rewrite")
    print(f"Rejected {len(rejected)} changes to the loader record or linked function", flush=True)
    return rejected


def run(args):
    obj, out = args.object.resolve(strict=True), args.out.resolve()
    old = identity(obj, args.name, *args.load)
    new = identity(obj, args.name, *args.lea)
    chosen = choose(old, new)
    data = obj.read_bytes()
    out.mkdir(parents=True)
    texts = {}
    for key, ns, row in [("load", "SlotLoad", old), ("address", "GetAddress", new)]:
        texts[key] = lift_code.imports([row]) + "\n" + lift_code.unit(ns, data, [row]) + "\n"
    texts["steps"] = claim(old, chosen)
    hashes = {}
    for key, text in texts.items():
        path = out / (key + ".hthr")
        path.write_text(text)
        heather("fmt", "--write", "--quiet", path, seconds=600)
        hashes[key] = sha256(path.read_bytes())
    result = dict(chosen=chosen, load=old, lea=new, files=hashes)
    save = out / "receipt.json"
    save.write_text(json.dumps(result, indent=2) + "\n")
    wire = out / "steps.k1"
    proof = check(out / "steps.hthr", wire=wire, seconds=1800, arena_fuel=3_000_000_000)
    result["proof"] = dict(proof, sha256=hashes["steps"], wire_sha256=sha256(wire.read_bytes()))
    verify_replay(out, "steps", result["proof"])
    if args.controls:
        result["refused"] = controls(out, old, chosen)
    require(old == identity(obj, args.name, *args.load) and new == identity(obj, args.name, *args.lea), "inputs changed")
    for key, digest in hashes.items():
        require(sha256((out / (key + ".hthr")).read_bytes()) == digest, "certificate changed")
    save.write_text(json.dumps(result, indent=2) + "\n")
    print(f'{args.name}+{chosen["offset"]} materializes {chosen["callee"]} through a slot or a direct address')
    print("See", save)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("object", type=Path)
    cli.add_argument("name")
    for option in ("load", "lea"):
        cli.add_argument("--" + option, type=Path, nargs=2, metavar=("IMAGE", "MAP"), required=True)
    cli.add_argument("--out", type=Path, required=True)
    cli.add_argument("--controls", action="store_true")
    args = cli.parse_args()
    if Path.cwd() != ROOT or not args.out.resolve().is_relative_to(ROOT) or args.out.exists():
        cli.error("run from the checkout root with a new output directory")
    try:
        run(args)
    except (ValueError, OSError, RuntimeError, KeyError, IndexError, struct.error, subprocess.SubprocessError) as exc:
        cli.error(str(exc))


if __name__ == "__main__":
    main()
