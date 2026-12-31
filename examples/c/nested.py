#!/usr/bin/env python3
"""Check the Clang allocator with either of two linked copy routines."""

import argparse
import json
from pathlib import Path
import subprocess

from grow import load, replay
from grow_proof import inline
from k1 import ROOT, require, verify_replay
from nested_build import binding, pairs, rebuild
from nested_checks import controls
from nested_proof import proof
from read import sha256


def gcc(data):
    return [inline(item) for item in data["images"] if item["allocator"] == "gcc"]


def verify(out, report):
    folder = Path(report["pool"])
    data, digest = load(folder)
    require(digest == report["allocator_sha256"], "changed allocator receipt")
    require(binding(out, data) == report["binding"], "changed allocator reference or copy provider")
    rows = pairs(out, data, False)
    require(rows == report["builds"], "changed linked callback")
    original = gcc(data)
    require(original == report["inline"], "changed inline implementation")
    text = proof(folder, data, original, rows)
    require(sha256(text.encode()) == report["proof"]["proposal_sha256"], "changed resize proof inputs")
    return verify_replay(out, "nested", report["proof"])


def run(folder, out, test):
    data, digest = load(folder)
    edit, rows = rebuild(out, data)
    original = gcc(data)
    checked = replay(out, "nested", proof(folder, data, original, rows))
    report = dict(pool=str(folder), allocator_sha256=digest, binding=edit, inline=original, builds=rows, proof=checked)
    entries = verify(out, report)
    print("Checked all 15 pairs of six linked implementations in", entries, "entries", flush=True)
    receipt = out / "nested.json"
    receipt.write_text(json.dumps(report, indent=2) + "\n")
    if test:
        report["controls"] = controls(out / "controls", rows)
        receipt.write_text(json.dumps(report, indent=2) + "\n")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("pool", type=Path, help="trusted Linux output of pool.py with its original build commands")
    cli.add_argument("--out", type=Path, required=True, help="new output directory")
    cli.add_argument("--controls", action="store_true", help="reject a wrong callee, address and copy length")
    opt = cli.parse_args()
    try:
        require(Path.cwd() == ROOT, "run in the Heather checkout")
        run(opt.pool.resolve(), opt.out.resolve(), opt.controls)
    except (KeyError, OSError, RuntimeError, ValueError, subprocess.SubprocessError) as exc:
        cli.error(str(exc))


if __name__ == "__main__":
    main()
