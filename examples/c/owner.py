#!/usr/bin/env python3
"""Check libuv work-queue owner recovery on the saved inputs to owner_clients.py."""

import argparse
from pathlib import Path
import subprocess

from k1 import ROOT, check, heather, require, verify_replay
from lift_libuv import digest, save
import owner_changes
from owner_evidence import collect
import owner_linked
import owner_setup
import owner_source
from read import sha256


def prove(folder, key, src):
    path = folder / (key + ".hthr")
    path.write_text(src)
    heather("fmt", "--write", "--quiet", path, seconds=600)
    approved = digest(path)
    wire = path.with_suffix(".k1")
    checked = check(path, wire=wire, seconds=1800, arena_fuel=3_000_000_000)
    record = dict(checked, proposal_sha256=sha256(src.encode()), sha256=approved, wire_sha256=digest(wire))
    verify_replay(folder, key, record)
    return record


def linked(args, pairs, record):
    targets = {}
    for pair in pairs:
        name = pair["name"]
        data = record["pairs"][name]
        programs = {k: r["pool"] for k, r in pair["programs"].items()}
        data["callbacks"] = {k: owner_linked.report(r) for k, r in programs.items()}
        key = "linked_" + programs["original"]["target"]
        data["certificate"] = key
        data["theorems"].append(f"C::Object::Work::Observed::{name}::versions")
        targets.setdefault(key, []).append(pair)
    record["linked"] = {}
    for key, group in targets.items():
        record["linked"][key] = prove(args.out, key, owner_linked.proposal(group))
        save(args.out / "receipt.json", record)
    if args.controls:
        record["altered"] = owner_linked.controls(args.out / "altered", pairs)


def handoff(args, pairs, record):
    """Keep each pair small enough for the standard wire node limit."""
    record["handoff"] = {}
    for p in pairs:
        name = p["name"]
        key = "registration_" + name
        proof = prove(args.out, key, owner_setup.proposal([p]))
        record["handoff"][key] = proof
        data = record["pairs"][name]
        data["registration"] = key
        data["theorems"].append(f"C::Object::Work::Observed::{name}::study")
        save(args.out / "receipt.json", record)
    if args.controls:
        record["registration_changes"] = owner_changes.controls(args.out / "registration_changes", pairs)


def run(args):
    fingerprint, pairs = collect(args.clients)
    args.out.mkdir(parents=True)
    record = dict(status="checking", clients_sha256=fingerprint, pairs={})
    for pair in pairs:
        name = pair["name"]
        sources = {k: sha256(v) for k, v in pair["data"].items()}
        images = {v: rows["pool"]["linked"]["sha256"] for v, rows in pair["programs"].items()}
        prefix = f"C::Source::Owner::Measured::{name}::"
        record["pairs"][name] = dict(sources=sources, images=images, layout=pair["layout"],
                                      theorems=[prefix + k for k in ("edit", "entry", "limited")])
    path = args.out / "receipt.json"
    save(path, record)
    record["source"] = prove(args.out, "source", owner_source.proposal(pairs))
    if args.linked:
        linked(args, pairs, record)
    if args.handoff:
        handoff(args, pairs, record)
    if args.controls:
        sample = pairs[0]
        record["control_pair"] = sample["name"]
        record["refused"] = owner_source.controls(args.out / "controls", sample)
    require(collect(args.clients) == (fingerprint, pairs), "inputs changed during proof")
    verify_replay(args.out, "source", record["source"])
    for group in ("linked", "handoff"):
        for key, proof in record.get(group, {}).items():
            verify_replay(args.out, key, proof)
    record["status"] = "checked"
    save(path, record)
    print(len(pairs), "host and callback pairs. See", path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("clients", type=Path, help="trusted local result from owner_clients.py")
    parser.add_argument("--out", type=Path, required=True, help="new output directory in the checkout")
    parser.add_argument("--linked", action="store_true", help="also check both linked versions through the lock call")
    parser.add_argument("--handoff", action="store_true",
                        help="also prove the registration path and link to both callback prefixes")
    parser.add_argument("--controls", action="store_true", help="require targeted refusals of altered claims")
    args = parser.parse_args()
    args.clients = args.clients.resolve()
    args.out = args.out.resolve()
    if Path.cwd() != ROOT or not args.out.is_relative_to(ROOT) or args.out.exists():
        parser.error("run at the checkout root with a new output directory")
    try:
        run(args)
    except (KeyError, OSError, ValueError, RuntimeError, subprocess.SubprocessError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
