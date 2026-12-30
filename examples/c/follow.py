#!/usr/bin/env python3
"""Check two field getters in sequence, optionally from different compiler inventories."""

import argparse
import json
from pathlib import Path
import subprocess

import fields
from k1 import ROOT, check
from read import Unsupported, sha256


def load(path, name, namespace):
    rows = json.loads(path.read_bytes())
    matches = [(u, i, f) for u in rows for i, f in enumerate(u["definitions"])
               if f["function"] == name and f.get("certificate", {}).get("kind") == "field body"]
    if len(matches) != 1:
        raise Unsupported(f"expected one checked field body for {name} in {path}")
    unit, i, fn = matches[0]
    profile = unit["profile"]
    probe = unit["field_probe"]
    detail = fn["attempt"]
    folder = Path(probe["path"])
    data = (folder / "unit.i").read_bytes()
    file = (folder / ("unit.o" if profile == "linux" else "unit.obj")).read_bytes()
    if sha256(data) != unit["input_sha256"] or sha256(file) != unit["object_sha256"]:
        raise Unsupported(f"evidence has changed for {name}")
    pos = fields.WIDTH * detail["probe_row"]
    if probe["values"][pos:pos + fields.WIDTH] != detail["values"]:
        raise Unsupported("the selection disagrees with its measurement")
    if fn["certificate"]["code_bytes"] != fields.code_length(detail["values"]):
        raise Unsupported("the recorded instruction length disagrees with its operation")
    info = detail["selection"]
    if info["name"] != name or sha256(data[slice(*detail["definition"])]) != detail["definition_sha256"]:
        raise Unsupported("wrong field definition")
    term = fields.item(i, fn, info, data, namespace)
    body = fields.bodies(profile, file, [term], namespace)
    item = f"{namespace}::item{i}"
    getter = f"Field::Getter::mk({item}::input, {item}::spec, {item}::selected)"
    entry = {"inventory": str(path.resolve()), "entry": unit["entry"], "compiler": unit["build"]["version"],
             "input_sha256": unit["input_sha256"], "object_sha256": unit["object_sha256"],
             "name": name, "type": info, "values": detail["values"], "profile": profile,
             "code_bytes": fn["certificate"]["code_bytes"]}
    return body, getter, item, entry


IMPORTS = fields.IMPORTS + """import examples::c::field::follow;
import std::core::bool;
"""


def connection(left, right, name, inner, outer):
    _, f, start, a = left
    _, g, finish, b = right
    if a["profile"] != b["profile"]:
        raise Unsupported("the two calls require the same target")
    start_type, end_type = a["type"], b["type"]
    if not start_type["pointer"] or start_type["address"] or start_type["result"] != end_type["record"]:
        raise Unsupported("expected the first getter to read a pointer to the second record type")
    if start_type["const"] and not end_type["readonly"]:
        raise Unsupported("cannot drop const on the second call")
    qualifier = "λ _ => Refl()" if end_type["readonly"] else "λ bad => false_elim(impossible_ft(bad))"
    return f"""
namespace C::{name} {{
    fn first → Field::Getter {{ {f} }}
    fn second → Field::Getter {{ {g} }}

    theorem checked: Field::Path(first, second, {inner}::object, {outer}::object, {inner}::abi,
        {a["values"]}, {b["values"]})
    {{
        Field::Path::mk(Field::Connects::mk(Refl(), Refl(), {qualifier}),
            {start}::checked, {finish}::checked)
    }}
}}
"""


def connect(left, right):
    return IMPORTS + left[0] + right[0] + connection(left, right, "Together", "Enter", "Leave")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("inventory", type=Path)
    cli.add_argument("first")
    cli.add_argument("second")
    cli.add_argument("--second-from", type=Path, help="a different audit for the second call on the same target")
    cli.add_argument("--caller", type=Path, help="expanded unit containing the calling function")
    cli.add_argument("--function", help="name of the caller returning second(first(argument))")
    cli.add_argument("--image", type=Path, help="linked executable containing all three functions")
    cli.add_argument("--out", type=Path, required=True)
    opt = cli.parse_args()
    if Path.cwd() != ROOT:
        cli.error("run from the Heather repository root")
    if sum(bool(x) for x in (opt.caller, opt.function, opt.image)) not in (0, 3):
        cli.error("supply --caller, --function and --image together")
    try:
        left = load(opt.inventory, opt.first, "Enter")
        right = load(opt.second_from or opt.inventory, opt.second, "Leave")
        proof = connect(left, right)
        claim = {"certificate": "C::Together::checked", "contract": "C::Field::Path::start"}
        if opt.caller:
            import relay
            proof, claim = relay.attach(proof, opt.caller, opt.function, opt.image, left[3], right[3])
        opt.out.mkdir(parents=True)
        source, wire = opt.out / "pair.hthr", opt.out / "pair.k1"
        source.write_text(proof)
        result = check(source, wire=wire, seconds=1200, arena_fuel=3_000_000_000)
        receipt = {"first": left[3], "second": right[3], "verification": result,
                   "source_sha256": sha256(source.read_bytes()), "wire_sha256": sha256(wire.read_bytes()),
                   **claim}
        (opt.out / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    except (OSError, ValueError, RuntimeError, subprocess.CalledProcessError) as exc:
        cli.error(str(exc))


if __name__ == "__main__":
    main()
