#!/usr/bin/env python3
"""Try the object decoder on an audited directory of C translation units."""

import argparse
from collections import Counter
import csv
import json
from pathlib import Path
import struct
import subprocess
import sys
from types import SimpleNamespace

from k1 import ROOT, require, verify_replay
import lift
import lift_code
import lift_input
from read import sha256


def selection(inventory, source):
    """Keep the caller's exact selection of object files and versions."""
    source = source.resolve(strict=True)
    seen = set()
    for unit in json.loads(inventory.read_bytes()):
        if not unit.get("source"):
            raise ValueError("cannot place an unnamed compilation unit")
        path = Path(unit["source"]).resolve()
        if path.parent != source:
            continue
        if path.name in seen:
            raise ValueError(f"more than one build of {path} in {inventory}, select a single build")
        seen.add(path.name)
        require(unit.get("object_sha256") and unit.get("source_sha256"), f"no input hashes for {path}")
        obj = Path(unit["object"]).resolve(strict=True)
        require(sha256(path.read_bytes()) == unit["source_sha256"], f"changed source {path}")
        require(sha256(obj.read_bytes()) == unit["object_sha256"], f"changed object {obj}")
        yield path.name, obj, unit
    if not seen:
        raise ValueError(f"no audited units directly in {source}")


def verified(folder, obj, digest, linked=None, link_map=None):
    """Check an inventory receipt against the original inputs and saved proof files.

    As elsewhere, reading a local receipt presumes a trusted earlier run.
    A hash comparison alone never replaces a kernel replay.
    """
    d = json.loads((folder / "receipt.json").read_bytes())
    data = obj.read_bytes()
    require(d["file"] == str(obj) and d["sha256"] == digest == sha256(data), f"wrong object in {folder}")
    mapping = None
    if link_map is not None:
        from relocate import Mapping
        mapping = Mapping(obj, data, linked, link_map)
    require(d.get("mapping") == (mapping.identity() if mapping else None), f"wrong link in {folder}")

    def read(key):
        return lift_input.read(obj, key, image=linked, mapping=mapping)

    rows = d["symbols"]
    require(rows and [r["name"] for r in rows] == lift.names(obj), f"changed inventory in {folder}")
    counts = Counter(r["status"] for r in rows)
    require(set(counts) <= {"decoded", "no verdict"} and counts == d["counts"], f"incomplete {folder}")
    status = "checked" if not counts["no verdict"] else ("partial" if counts["decoded"] else "no verdict")
    require(d["status"] == status, f"inconsistent status in {folder}")
    for r in rows:
        if r["status"] == "no verdict" and "lines" not in r:
            try:
                read(r["name"])
            except (ValueError, KeyError, IndexError, struct.error) as exc:
                r["reason"] = str(exc)
            else:
                raise ValueError(f'new candidate {r["name"]} in {folder}, rerun this build')
    accepted = [r for r in rows if r["status"] == "decoded"]
    require({r["proof"] for r in accepted} == set(d["proofs"]), f"missing or unused proof in {folder}")
    for stem, proof in d["proofs"].items():
        require(Path(stem).name == stem and stem.startswith("lifted"), f"unexpected proof name in {folder}")
        batch = [r for r in accepted if r["proof"] == stem]
        for r in batch:
            fresh, payload = read(r["name"])
            require(data == payload and fresh == {k: v for k, v in r.items() if k not in ("status", "proof", "entry")},
                    f'changed instruction record for {r["name"]} in {folder}')
            entry = "C::Object::Lift::" + lift.label(batch) + "::" + lift_code.symbol(fresh)
            require(r["entry"] == entry, f'wrong proof name for {r["name"]} in {folder}')
        require(sha256(lift.proposal(data, batch).encode()) == proof["proposal_sha256"], f"changed proposal in {folder}")
        verify_replay(folder, stem, proof)
    if mapping is not None:
        require(mapping.identity() == d["mapping"], f"changed link in {folder}")
    return rows


def record(unit, name, r):
    matches = [f for f in unit["definitions"] if f["function"] == r["name"] and f.get("symbol")]
    item = dict(profile=unit["profile"], build=unit["group"], file=name, symbol=r["name"],
                same_name=len(matches) == 1, status=r["status"], object_sha256=unit["object_sha256"])
    if r["status"] != "decoded":
        return dict(item, reason=r["reason"])
    if "relocation" in r:
        link, changes = r["linked"], r["relocation"]
        item.update(address=hex(link["address"]), linked_sha256=link["sha256"], map_sha256=link["map_sha256"],
                    fields=len(changes["fields"]), changed_bytes=changes["changes"], bytes_sha256=r["bytes_sha256"])
    return dict(item, extent=r["extent"], binding=r["binding"], offset=r["offset"], length=r["length"],
                instructions=len(r["lines"]), direct=len(r["targets"]), internal=r["internal"],
                features=" ".join(r["features"]), proof=r["proof"], entry=r["entry"])


FIELDS = """profile build file symbol same_name status binding extent offset length instructions
            direct internal features proof entry reason object_sha256""".split()
PLACED = "address fields changed_bytes bytes_sha256 linked_sha256 map_sha256".split()


def collect(inventory, source, out, reuse, linked=None, link_map=None):
    rows = []
    for name, obj, unit in selection(inventory, source):
        folder = out / name
        if not reuse:
            print(obj, flush=True)
            lift.inspect(SimpleNamespace(out=folder, object=obj, all=True, offset=0, length=None,
                                         linked=linked, link_map=link_map, feature=[], controls=False))
        symbols = verified(folder, obj, unit["object_sha256"], linked, link_map)
        rows.extend(record(unit, name, r) for r in symbols)
    return rows


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("inventory", type=Path, help="trusted inventory.json from audit.py")
    cli.add_argument("source", type=Path, help="only translation units in this directory, excluding subdirectories")
    cli.add_argument("--out", type=Path, required=True, help="new directory below the repository root")
    cli.add_argument("--reuse", action="store_true", help="check saved receipts and emit the index to stdout")
    cli.add_argument("--linked", type=Path, help="unstripped image linked using these objects by absolute path")
    cli.add_argument("--link-map", type=Path, help="GNU ld map for --linked")
    args = cli.parse_args()
    if bool(args.linked) != bool(args.link_map):
        cli.error("give both --linked and --link-map for a linked inventory")
    out = args.out.resolve()
    if Path.cwd() != ROOT or not out.is_relative_to(ROOT) or out.exists() != args.reuse:
        cli.error("run at the checkout root and choose a new output directory, or --reuse a previous one")
    try:
        rows = collect(args.inventory, args.source, out, args.reuse, args.linked, args.link_map)
        if args.reuse:
            write(sys.stdout, rows)
        else:
            with (out / "symbols.csv").open("x", newline="") as fp:
                write(fp, rows)
            print(dict(Counter(r["status"] for r in rows)), "See", out / "symbols.csv")
    except (KeyError, OSError, ValueError, RuntimeError, subprocess.SubprocessError) as exc:
        cli.error(str(exc))


def write(fp, rows):
    columns = FIELDS + PLACED if any("address" in row for row in rows) else FIELDS
    table = csv.DictWriter(fp, fieldnames=columns, lineterminator="\n")
    table.writeheader()
    table.writerows(rows)


if __name__ == "__main__":
    main()
