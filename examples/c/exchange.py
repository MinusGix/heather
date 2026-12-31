#!/usr/bin/env python3
"""Check both directions of substitution for two compiled first-match searches."""

import argparse
import json
from pathlib import Path
import subprocess
import sys

from compile_commands import Unsupported
from k1 import ROOT, check, heather
from read import sha256
import search_paths
import spill_paths
from validate import proposal


def frame(receipt):
    values = receipt.get("stack", {})
    return values.get("below", 0), values.get("above", 0)


def accepted(receipt, label):
    namespace = "Spill" if "stack" in receipt else "Walk"
    return f"{namespace}::{label}::accepted"


def direction(name, caller, callee, budget, need):
    """Propose the theorem appropriate to this budget. Heather checks the comparison."""
    if all(a >= b for a, b in zip(budget, need)):
        return "fits", f"""    theorem {name}: Meets({caller}.contract(), {callee}.provider()) {{
        replace({caller}.offer, {callee}.offer, Refl(), Refl(), Refl())
    }}"""
    return "outside budget", f"""    theorem {name}:
        {caller}.contract().budget.admits({callee}.contract().budget) = false
    {{ Refl() }}"""


def compare(first, second):
    imports = ["import examples::c::validation::replacement;"]
    blocks, rows = [], []
    for (folder, obj), label in zip((first, second), ("FirstBuild", "SecondBuild")):
        text, row = proposal(folder, obj, label=label)
        header = spill_paths.IMPORTS if "stack" in row else search_paths.IMPORTS
        imports.extend(line for line in header.splitlines() if line.startswith("import "))
        blocks.append(text)
        rows.append(row)
    a, b = rows
    if (a["abi"], a["symbol"]) != (b["abi"], b["symbol"]):
        raise Unsupported("substitution requires the same target ABI and exported name")
    x, y = accepted(a, "FirstBuild"), accepted(b, "SecondBuild")
    forward, left = direction("use_second", x, y, frame(a), frame(b))
    reverse, right = direction("use_first", y, x, frame(b), frame(a))
    below, above = (max(u, v) for u, v in zip(frame(a), frame(b)))
    common = f"""    fn shared → Request {{
        Request::mk({x}.contract().src, {x}.contract().target, Spill::Area::mk({below}, {above}))
    }}

    theorem old_build: Meets(shared, {x}.provider()) {{
        supply(shared, {x}.source, {x}.offer, Refl(), Refl(), Refl())
    }}

    theorem new_build: Meets(shared, {y}.provider()) {{
        supply(shared, {x}.source, {y}.offer, Refl(), Refl(), Refl())
    }}"""
    heading = "// The checked replacement keeps the caller's source, ABI and stack budget.\n"
    proof = "\n\n".join([heading + "\n".join(dict.fromkeys(imports)), *blocks,
                          "namespace C::Object::Exchange::Pair {", left, right, common, "}\n"])
    return proof, dict(status="unchecked", first=a, second=b, use_second=forward, use_first=reverse,
                       shared=dict(below=below, above=above))


def validate(first, second, out):
    proof, record = compare(first, second)
    out.mkdir(parents=True)
    path, wire, report = out / "exchange.hthr", out / "exchange.k1", out / "receipt.json"
    path.write_text(proof)
    heather("fmt", "--write", "--quiet", path)
    record["proof_sha256"] = sha256(path.read_bytes())
    report.write_text(json.dumps(record, indent=2) + "\n")
    try:
        record["checked"] = check(path, wire=wire, seconds=1800, arena_fuel=3_000_000_000)
    except subprocess.CalledProcessError as exc:
        if exc.stdout:
            print(exc.stdout, file=sys.stderr)
        raise Unsupported(f"no verdict. Inspect {path}") from None
    for key in ("first", "second"):
        record[key]["status"] = "checked"
    record.update(status="checked", wire_sha256=sha256(wire.read_bytes()))
    report.write_text(json.dumps(record, indent=2) + "\n")
    print(f"Replace first with second — {record['use_second']}. Replace second with first — {record['use_first']}.")
    print("Both providers meet the first source contract with the shared stack budget", record["shared"])
    return record


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    for label in ("first", "second"):
        cli.add_argument(label, type=Path, help=f"read.py --load directory for the {label} build")
        cli.add_argument(label + "_object", type=Path, help=f"relocatable object for the {label} build")
    cli.add_argument("--out", type=Path, required=True, help="new directory for both proofs and the replay")
    args = cli.parse_args()
    if Path.cwd() != ROOT or args.out.exists():
        cli.error("run from the Heather root and use a new output directory")
    try:
        validate((args.first, args.first_object), (args.second, args.second_object), args.out)
    except (OSError, ValueError, KeyError, TypeError, AttributeError, RuntimeError, subprocess.CalledProcessError) as exc:
        sys.exit(str(exc))


if __name__ == "__main__":
    main()
