#!/usr/bin/env python3
"""Check positive, live uv__realloc calls in the Linux executables from pool.py."""

import argparse
import json
from pathlib import Path
import subprocess

from grow_checks import controls
from grow_proof import inline, proof
from k1 import ROOT, check, heather, require, verify_replay
from pool import verify as original
from read import sha256


def load(folder):
    record = folder / "allocator.json"
    data = record.read_bytes()
    report = json.loads(data)
    require(all(b["library"]["profile"] == "linux" for b in report["inputs"].values()),
            "expected Linux clients with System V calls")
    original(folder, report)
    return report, sha256(data)


def proposed(folder, data):
    rows = [inline(row) for row in data["images"] if row["allocator"] == "gcc"]
    require([r["library"] for r in rows] == ["gcc", "clang"], "both wrappers are required")
    return rows, proof(folder, data, rows)


def replay(out, name, text):
    path, wire = out / (name + ".hthr"), out / (name + ".k1")
    path.write_text(text)
    heather("fmt", "--write", "--quiet", path, seconds=900)
    result = check(path, wire=wire, seconds=2400, arena_fuel=3_000_000_000)
    return {**result, "proposal_sha256": sha256(text.encode()), "sha256": sha256(path.read_bytes()),
            "wire_sha256": sha256(wire.read_bytes())}


def verify(out, report):
    folder = Path(report["pool"])
    data, digest = load(folder)
    rows, text = proposed(folder, data)
    require(rows == report["builds"] and digest == report["allocator_sha256"], "changed linked calls")
    require(sha256(text.encode()) == report["proof"]["proposal_sha256"], "changed resize proof inputs")
    return verify_replay(out, "grow", report["proof"])


def run(folder, out, test):
    data, digest = load(folder)
    rows, text = proposed(folder, data)
    out.mkdir(parents=True)
    report = dict(pool=str(folder), allocator_sha256=digest, builds=rows, proof=replay(out, "grow", text))
    entries = verify(out, report)
    print("Checked both wrappers and the GCC allocator in", entries, "entries", flush=True)
    receipt = out / "grow.json"
    receipt.write_text(json.dumps(report, indent=2) + "\n")
    if test:
        report["controls"] = controls(out / "controls", rows[0])
        receipt.write_text(json.dumps(report, indent=2) + "\n")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("pool", type=Path, help="trusted pool.py Linux output")
    cli.add_argument("--out", type=Path, required=True, help="new output directory")
    cli.add_argument("--controls", action="store_true", help="reject incorrect call, address and size claims")
    opt = cli.parse_args()
    try:
        require(Path.cwd() == ROOT, "run in the Heather checkout")
        run(opt.pool.resolve(), opt.out.resolve(), opt.controls)
    except (KeyError, OSError, RuntimeError, ValueError, subprocess.SubprocessError) as exc:
        cli.error(str(exc))


if __name__ == "__main__":
    main()
