#!/usr/bin/env python3
"""Check extraction and decoding of named x86-64 C functions in one object."""

import argparse
from collections import Counter
import json
from pathlib import Path
import re
import signal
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


def large(row):
    return ("relocation" in row and not row["skip"]
            and (row["length"] > 2400 or len(row["lines"]) > 460))


def sources(data, rows, stem):
    if len(rows) == 1 and large(rows[0]):
        import lift_parts
        return lift_parts.modules(data, rows[0], label(rows), stem)
    return {stem: proposal(data, rows)}


def verify(out, stem, proof, data, rows):
    """Compare the raw proposal and every formatted module, including imported blocks."""
    raw = sources(data, rows, stem)
    require(proof["proposal_sha256"] == sha256(raw.pop(stem).encode()), f"changed proposal in {out}")
    files = {name: dict(proposal_sha256=sha256(text.encode()), sha256=sha256((out / (name + ".hthr")).read_bytes()))
             for name, text in raw.items()}
    require(files == proof.get("imports", {}), f"changed block in {out}")
    return verify_replay(out, stem, proof)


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
    modules = sources(data, rows, stem)
    dependencies = {}
    for name, text in modules.items():
        path = out / (name + ".hthr")
        path.write_text(text)
        heather("fmt", "--write", "--quiet", path, seconds=600)
        if name != stem:
            dependencies[name] = dict(proposal_sha256=sha256(text.encode()), sha256=sha256(path.read_bytes()))
    diagnostic = src.with_suffix(".log")
    try:
        with diagnostic.open("w") as log:
            passed = check(src, wire=wire, seconds=1800, arena_fuel=3_000_000_000, stderr=log)
    except subprocess.CalledProcessError as exc:
        limit = exc.returncode == -signal.SIGABRT and b"memory allocation of " in diagnostic.read_bytes()
        if exc.cmd[2:3] != ["check"] or (exc.returncode != 1 and not (limit and len(rows) > 1)):
            raise
        report["attempts"].append({"file": src.name, "log": diagnostic.name, "symbols": [r["name"] for r in rows],
                                   "returncode": exc.returncode})
        if len(rows) == 1:
            row, = rows
            error = diagnostic.read_text()
            bad = next((out / (n + ".hthr") for n in modules if n + ".hthr:" in error), src)
            row.update(status="no verdict", reason=refusal(bad, diagnostic))
            print(row["name"], row["reason"], flush=True)
            save(out, report)
            return
        midpoint = len(rows) // 2
        prove(out, report, data, rows[:midpoint], stem + "_a")
        prove(out, report, data, rows[midpoint:], stem + "_b")
        return
    proof = {**passed, "proposal_sha256": sha256(modules[stem].encode()), "sha256": sha256(src.read_bytes()),
             "wire_sha256": sha256(wire.read_bytes())}
    if dependencies:
        proof["imports"] = dependencies
    verify(out, stem, proof, data, rows)
    report["proofs"][stem] = proof
    for row in rows:
        entry = "C::Object::Lift::" + label(rows) + "::" + lift_code.symbol(row)
        row.update(status="decoded", proof=stem, entry=entry)
        n = len(row["targets"])
        boundary = "all inside" if row["internal"] else "some outside the instruction starts"
        where = f"relative targets={n} ({boundary})" if n else "no relative targets"
        print(f'{row["name"]}  bytes={row["length"]}  instructions={len(row["lines"])}  {where}', flush=True)
    save(out, report)


def batches(rows, limit):
    """Keep a function together. Account for decoder terms, not just the number of symbols."""
    packet = []
    count = 0
    for row in rows:
        n = len(row["lines"])
        if large(row):
            if packet:
                yield packet
                packet, count = [], 0
            yield [row]
            continue
        if packet and count + n > limit:
            yield packet
            packet, count = [], 0
        packet.append(row)
        count += n
    if packet:
        yield packet


def inspect(args):
    out, path = args.out, args.object
    out.mkdir(parents=True)
    report = {"status": "unchecked", "symbols": [], "proofs": {}, "attempts": []}
    save(out, report)
    path = path.resolve(strict=True)
    data = path.read_bytes()
    report.update(file=str(path), sha256=sha256(data))
    mapping = None
    if getattr(args, "link_map", None):
        from relocate import Mapping
        mapping = Mapping(path, data, args.linked, args.link_map, getattr(args, "map_object", None))
        report["mapping"] = mapping.identity()
    todo = names(path) if args.all else args.symbols
    if not todo:
        raise Unsupported("no text symbols selected")
    pending = []
    for key in todo:
        try:
            row, observed = lift_input.read(path, key, args.offset, args.length, args.linked, args.feature,
                                            mapping=mapping)
            require(data == observed, "file changed between symbols")
            row["status"] = "unchecked"
            pending.append(row)
        except (ValueError, KeyError, IndexError, struct.error) as exc:
            row = {"name": key, "status": "no verdict", "reason": str(exc)}
            print(key, row["reason"], flush=True)
        report["symbols"].append(row)
    save(out, report)
    if pending:
        packets = list(batches(pending, 1200)) if mapping is not None else [pending]
        for i, packet in enumerate(packets):
            stem = "lifted" if len(packets) == 1 else f"lifted_{i}"
            prove(out, report, data, packet, stem)
    if args.controls and report["proofs"]:
        if mapping is None:
            from lift_controls import controls
        else:
            from relocate_checks import controls
        accepted = [r for r in pending if r["status"] == "decoded"]
        # Exercise a real relocation whenever the batch has one.
        focus = max(accepted, key=lambda r: (bool(r.get("relocation", {}).get("relaxed")),
                                            bool(r.get("relocation", {}).get("fields")), not large(r)))
        if large(focus):
            from lift_parts import controls
        report["refused"] = controls(out, data, focus)
        report["control_symbol"] = focus["name"]
    require(path.read_bytes() == data, "object changed during proof")
    for stem, proof in report["proofs"].items():
        members = [r for r in pending if r.get("proof") == stem]
        verify(out, stem, proof, data, members)
    for r in pending:
        if "linked" in r:
            require(sha256(Path(r["linked"]["image"]).read_bytes()) == r["linked"]["sha256"], "changed executable")
    if mapping is not None:
        require(mapping.identity() == report["mapping"], "mapping changed")
    count = sum(r["status"] == "decoded" for r in pending)
    report["status"] = "checked" if count == len(todo) else ("partial" if count else "no verdict")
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
    cli.add_argument("--link-map", type=Path, help="check relative relocations using a GNU ld map and --linked")
    cli.add_argument("--map-object", help="exact object label in the map, defaults to the absolute object path")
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
    if args.link_map and not args.linked:
        cli.error("--link-map requires --linked")
    if args.map_object and not args.link_map:
        cli.error("--map-object requires --link-map")
    try:
        result = inspect(args)
    except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as exc:
        print(f"Could not finish checking {args.object}: {exc}", file=sys.stderr)
        return 1
    print(result["counts"], "See", args.out / "receipt.json")
    return 0 if result["status"] == "checked" or (args.all and result["status"] == "partial") else 1


if __name__ == "__main__":
    sys.exit(main())
