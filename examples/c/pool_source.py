"""Match complete source units to linked libuv builds and check a proof with optional controls."""

import argparse
from pathlib import Path
import subprocess

from k1 import ROOT, require, verify_replay
from lift_libuv import save
from owner import prove
from owner_evidence import collect


def match_pairs(pairs, items):
    result = {}
    for p in pairs:
        match, = [key for key, row in items.items() if all(
            row["report"][k]["object"] == r["pool"]["object_sha256"] for k, r in p["programs"].items()
        )]
        result[p["name"]] = match
    require(set(result.values()) == set(items), "unexpected request compilers")
    return result


def run(args, module, inputs, propose, controls, roots=None):
    stamp, pairs = collect(args.clients)
    args.out.mkdir()
    items = inputs(args.clients, args.out)
    builds = match_pairs(pairs, items)
    path = args.out / "receipt.json"
    record = dict(status="checking", clients=stamp, builds={k: v["report"] for k, v in items.items()},
                  pairs=builds, refused={})
    save(path, record)
    record["proof"] = prove(args.out, module, propose(items))
    save(path, record)
    if roots is not None and args.replay:
        from rapid import slice_proof
        record["replay"] = slice_proof(args.out / f"{module}.hthr", args.out / f"{module}.k1",
                                         roots(items), allow_partial=False)
        save(path, record)
    if args.controls:
        for key, item in items.items():
            record["refused"][key] = controls(args.out, key, item)
            save(path, record)
    require((stamp, pairs) == collect(args.clients), "changed inputs")
    verify_replay(args.out, module, record["proof"])
    record["status"] = "checked"
    save(path, record)
    print("Checked", path, flush=True)


def main(description, module, inputs, propose, controls, *, roots=None):
    cli = argparse.ArgumentParser(description=description)
    cli.add_argument("clients", type=Path, help="trusted owner_clients.py results")
    cli.add_argument("--out", type=Path, required=True)
    cli.add_argument("--controls", action="store_true")
    if roots is not None:
        cli.add_argument("--replay", action="store_true", help="replay the selected proof in both kernels")
    args = cli.parse_args()
    args.out = args.out.resolve()
    args.clients = args.clients.resolve()
    if Path.cwd() != ROOT or not args.out.is_relative_to(ROOT) or args.out.exists():
        cli.error("run at the checkout root with a fresh output directory")
    try:
        run(args, module, inputs, propose, controls, roots)
    except (OSError, ValueError, RuntimeError, KeyError, subprocess.CalledProcessError) as exc:
        cli.exit(1, f"{exc}\n")
