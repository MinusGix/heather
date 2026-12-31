#!/usr/bin/env python3
"""Check extraction and decoding of named x86-64 C functions in one object."""

import argparse
from collections import Counter
import json
from pathlib import Path
import re
import struct
import subprocess
import sys

from k1 import ROOT, check, heather, require, verify_replay
import lift_code
import lift_input
from read import Unsupported, invoke, sha256


def names(path):
    # Repeated COFF section symbols are not functions.
    rows = invoke(["nm", "-P", "--defined-only", path]).decode("ascii", errors="replace").splitlines()
    return sorted({fields[0] for row in rows if len(fields := row.split()) >= 3 and fields[1] in ("T", "t")
                   and not fields[0].startswith((".", "$"))})


def label(rows):
    keys = [(r["object_sha256"], r["name"], r["skip"], r["length"], r["features"],
             r.get("linked", {}).get("sha256")) for r in rows]
    return "Input_" + sha256(json.dumps(keys).encode())[:16]


def proposal(data, rows):
    return lift_code.imports(rows) + "\n" + lift_code.unit(label(rows), data, rows) + "\n"


def save(out, report):
    report["counts"] = dict(Counter(r["status"] for r in report["symbols"]))
    (out / "receipt.json").write_text(json.dumps(report, indent=2) + "\n")


def refusal(src, log):
    """Retain the failing declaration and distinguish a limit from a rejected equation."""
    match = re.search(rf"{re.escape(src.name)}:(\d+):\d+: error: (.*)", log.read_text())
    if not match:
        return f"check refused, see {log.name}"
    lines = src.read_text().splitlines()
    declarations = re.findall(r"^\s*(?:fn|theorem) (\w+)", "\n".join(lines[:int(match[1])]), re.M)
    what = declarations[-1] if declarations else src.name
    return f"{what} at line {match[1]} in {src.name}, {match[2]} (see {log.name})"


def prove(out, report, data, rows, stem):
    """In a batch, keep one refused symbol from hiding the checked neighbors."""
    src = out / (stem + ".hthr")
    wire = src.with_suffix(".k1")
    proposed = proposal(data, rows)
    src.write_text(proposed)
    heather("fmt", "--write", "--quiet", src, seconds=600)
    diagnostic = src.with_suffix(".log")
    try:
        with diagnostic.open("w") as log:
            passed = check(src, wire=wire, seconds=1800, arena_fuel=3_000_000_000, stderr=log)
    except subprocess.CalledProcessError as exc:
        if exc.returncode != 1 or exc.cmd[2:3] != ["check"]:
            raise
        report["attempts"].append({"file": src.name, "log": diagnostic.name, "symbols": [r["name"] for r in rows]})
        if len(rows) == 1:
            row, = rows
            row.update(status="no verdict", reason=refusal(src, diagnostic))
            print(row["name"], row["reason"], flush=True)
            save(out, report)
            return
        midpoint = len(rows) // 2
        prove(out, report, data, rows[:midpoint], stem + "_a")
        prove(out, report, data, rows[midpoint:], stem + "_b")
        return
    proof = {**passed, "proposal_sha256": sha256(proposed.encode()), "sha256": sha256(src.read_bytes()),
             "wire_sha256": sha256(wire.read_bytes())}
    verify_replay(out, stem, proof)
    report["proofs"][stem] = proof
    for row in rows:
        entry = "C::Object::Lift::" + label(rows) + "::" + lift_code.symbol(row)
        row.update(status="decoded", proof=stem, entry=entry)
        n = len(row["targets"])
        boundary = "all inside" if row["internal"] else "some outside the instruction starts"
        where = f"relative targets={n} ({boundary})" if n else "no relative targets"
        print(f'{row["name"]}  bytes={row["length"]}  instructions={len(row["lines"])}  {where}', flush=True)
    save(out, report)


def inspect(args):
    out, path = args.out, args.object
    out.mkdir(parents=True)
    report = {"status": "unchecked", "symbols": [], "proofs": {}, "attempts": []}
    save(out, report)
    path = path.resolve(strict=True)
    data = path.read_bytes()
    report.update(file=str(path), sha256=sha256(data))
    todo = names(path) if args.all else args.symbols
    if not todo:
        raise Unsupported("no text symbols selected")
    pending = []
    for key in todo:
        try:
            row, observed = lift_input.read(path, key, args.offset, args.length, args.linked, args.feature)
            require(data == observed, "file changed between symbols")
            row["status"] = "unchecked"
            pending.append(row)
        except (ValueError, KeyError, IndexError, struct.error) as exc:
            row = {"name": key, "status": "no verdict", "reason": str(exc)}
            print(key, row["reason"], flush=True)
        report["symbols"].append(row)
    save(out, report)
    if pending:
        prove(out, report, data, pending, "lifted")
    require(path.read_bytes() == data, "object changed during proof")
    for stem, proof in report["proofs"].items():
        members = [r for r in pending if r.get("proof") == stem]
        require(proof["proposal_sha256"] == sha256(proposal(data, members).encode()), "changed proposal")
        verify_replay(out, stem, proof)
    for r in pending:
        if "linked" in r:
            require(sha256(Path(r["linked"]["image"]).read_bytes()) == r["linked"]["sha256"], "changed executable")
    if args.controls and report["proofs"]:
        from lift_controls import controls
        report["refused"] = controls(out, data, next(r for r in pending if r["status"] == "decoded"))
    accepted = sum(r["status"] == "decoded" for r in pending)
    report["status"] = "checked" if accepted == len(todo) else ("partial" if accepted else "no verdict")
    save(out, report)
    return report


def number(value):
    return int(value, 0)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("object", type=Path)
    cli.add_argument("symbols", nargs="*", help="C function names in this object")
    cli.add_argument("--all", action="store_true", help="try all ordinary text symbols, including local ones")
    cli.add_argument("--offset", type=number, default=0, help="byte offset within one named function")
    cli.add_argument("--length", type=number, help="byte length of one interval")
    cli.add_argument("--linked", type=Path, help="also require a matching interval in an unstripped executable")
    cli.add_argument("--feature", action="append", default=[], help="additional x86 Feature name, repeatable")
    cli.add_argument("--controls", action="store_true", help="also require rejection of altered evidence")
    cli.add_argument("--out", type=Path, required=True, help="new directory under the checkout")
    args = cli.parse_args()
    args.out = args.out.resolve()
    if Path.cwd() != ROOT or args.out.exists() or not args.out.is_relative_to(ROOT):
        cli.error("run at the checkout root and choose a new directory under it")
    if args.all == bool(args.symbols) or len(set(args.symbols)) != len(args.symbols):
        cli.error("select distinct function names or --all")
    if (args.offset or args.length is not None) and len(args.symbols) != 1:
        cli.error("select one named function with --offset or --length")
    try:
        result = inspect(args)
    except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as exc:
        print(f"Could not finish checking {args.object}: {exc}", file=sys.stderr)
        return 1
    print(result["counts"], "See", args.out / "receipt.json")
    return 0 if result["status"] == "checked" or (args.all and result["status"] == "partial") else 1


if __name__ == "__main__":
    sys.exit(main())
