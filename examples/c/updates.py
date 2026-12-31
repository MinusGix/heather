#!/usr/bin/env python3
"""Check direct assignments and subsequent getters in one or more trusted audit inventories."""

import argparse
import json
from pathlib import Path
import subprocess

from k1 import ROOT, check, heather, require
from read import sha256
from update_proof import proof
from update_select import collect


def run(inventories, out, controls):
    out.mkdir(parents=True)
    builds = {f"build{i}_": collect(path.resolve(), f"build{i}_", out) for i, path in enumerate(inventories)}
    require(len({u["profile"] for b in builds.values() for u in b["units"]}) == 1,
            "each group must have one target")
    text, pairs = proof(builds)
    path = out / "updates.hthr"
    wire = path.with_suffix(".k1")
    path.write_text(text)
    heather("fmt", "--write", "--quiet", path, seconds=600)
    record = {"builds": builds, "pairs": pairs}
    receipt = out / "receipt.json"
    receipt.write_text(json.dumps(record, indent=2) + "\n")
    for label, b in builds.items():
        names = [a["name"] for u in b["units"] for a in u["assignments"]]
        print(label, "candidates", names, "already checked pointer stores", len(b["prior"]),
              "skipped", len(b["skipped"]), flush=True)
    report = check(path, wire=wire, seconds=1800, arena_fuel=3_000_000_000)
    record["proof"] = {**report, "sha256": sha256(path.read_bytes()), "wire_sha256": sha256(wire.read_bytes())}
    receipt.write_text(json.dumps(record, indent=2) + "\n")
    if controls:
        from update_checks import controls as check_edits
        check_edits(out / "controls", builds)
    print("Checked the assignments and", len(pairs), "setter and getter pairs")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("inventory", type=Path, nargs="+", help="inventory.json from a trusted audit on one target")
    cli.add_argument("--out", type=Path, required=True, help="new directory")
    cli.add_argument("--controls", action="store_true", help="test the four libuv controls")
    opt = cli.parse_args()
    try:
        require(Path.cwd() == ROOT, "run in the Heather checkout")
        run(opt.inventory, opt.out.resolve(), opt.controls)
    except (OSError, TypeError, ValueError, KeyError, RuntimeError, subprocess.CalledProcessError) as exc:
        cli.error(str(exc))


if __name__ == "__main__":
    main()
