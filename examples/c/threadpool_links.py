#!/usr/bin/env python3
"""Check both worker shutdown orders and their exact bytes in eight libuv links."""

import argparse
import json
from pathlib import Path
import subprocess

from k1 import ROOT, require, verify_replay
from lift_libuv import digest, save
from owner import prove
from queue_detach import prepare
from rapid import slice_proof
from read import sha256
import threadpool_assembly as asm
import threadpool_controls as negative
import threadpool_exit as ex


def report(rows):
    reached = {}
    for name, row in rows.items():
        one, two = asm.shutdown(row)
        _, second = ex.epilogue(two)
        calls = []
        for arg, z, (symbol, function) in zip([one[0], second], [one[-1], two[-1]], ex.services(name), strict=True):
            where, item, direct = ex.argument_data(row, arg, symbol)
            calls.append(dict(function=function, object=symbol, direct=direct, reference=where["offset"],
                              field=item["index"], argument=arg["offset"], transfer=z["offset"]))
        reached[name] = dict(installed=row["bytes_sha256"], entry=row["linked"]["address"], calls=calls,
                             instructions=[z["offset"] for z in one + two])
    return dict(before=asm.offsets(rows, "relocation", "before"), image=asm.offsets(rows, "linked", "bytes"),
                paths=reached)


def path_roots(pair):
    return [f"C::Object::Pool::{pair}{case}::{name}" for case in asm.LABELS.values()
            for name in ("layout", "call", "jump")]


def inputs(args):
    return {key: digest(getattr(args, key) / "receipt.json") for key in ("clients", "source", "links")}


def validate(args, path):
    pairs = asm.collect(args.clients, args.source, args.links)
    data = json.loads(path.read_bytes())
    require(data["inputs"] == inputs(args) and list(data["pairs"]) == list(pairs), "different inputs")
    for name, (key, rows, item) in pairs.items():
        folder = args.out / name
        entry = data["pairs"][name]
        require(entry["build"] == key and entry["worker"] == report(rows), "different paths")
        modules = asm.modules(name, key, rows, item)
        require(set(entry["imports"]) == set(modules) - {"shutdown"}, "different imports")
        for k, text in modules.items():
            record = entry["proof"] if k == "shutdown" else entry["imports"][k]
            require(record["proposal_sha256"] == sha256(text.encode())
                    and record["sha256"] == digest(folder / (k + ".hthr")), f"changed {name} {k}")
        verify_replay(folder, "shutdown", entry["proof"])
        if args.controls:
            checks = entry["negative"]
            text, tests = negative.mutations(name, rows)
            require(checks["sha256"] == digest(folder / "negative.hthr") == sha256(text.encode()), "changed tests")
            negative.check(name, tests, checks["reasons"])
        if args.replay_paths:
            replay = entry["replay"]
            require(replay["roots"] == path_roots(name)
                    and replay["sha256"] == digest(folder / "shutdown" / "proof.k1")
                    and replay["arena"]["entries"] == replay["ref"]["entries"], f"different {name} proof")
            for mode in ("arena", "ref"):
                r = replay[mode]
                require(r["mode"] == mode and r["entries"] > 0
                        and not any([r["axioms"], r["unfinished"], r["dependent"]]), f"incomplete {name} {mode}")
    return data


def run(args):
    data = dict(status="checking", inputs=inputs(args), pairs={})
    pairs = asm.collect(args.clients, args.source, args.links)
    args.out.mkdir()
    path = args.out / "receipt.json"
    save(path, data)
    for name, (key, rows, item) in pairs.items():
        print(name, flush=True)
        folder = args.out / name
        modules = asm.modules(name, key, rows, item)
        files = prepare(folder, modules, main="shutdown")
        proof = prove(folder, "shutdown", modules["shutdown"])
        entry = dict(build=key, worker=report(rows), imports=files, proof=proof)
        if args.controls:
            entry["negative"] = negative.controls(folder, name, rows)
        if args.replay_paths:
            replay = slice_proof(folder / "shutdown.hthr", folder / "shutdown.k1", path_roots(name), False)
            print("  path replay in both kernels", replay["ref"]["entries"], "entries", flush=True)
            entry["replay"] = replay
        data["pairs"][name] = entry
        save(path, data)
    checked = validate(args, path)
    checked["status"] = "checked"
    save(path, checked)
    print("Checked", path, flush=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("clients", type=Path, help="owner_clients.py output")
    cli.add_argument("source", type=Path, help="threadpool_source.py --controls output")
    cli.add_argument("links", type=Path, help="threadpool_relink.py output")
    cli.add_argument("--controls", action="store_true", help="try false source, argument and transfer claims")
    cli.add_argument("--replay-paths", action="store_true", help="also check the local paths in both kernels")
    cli.add_argument("--out", type=Path, required=True)
    args = cli.parse_args()
    for key in ("clients", "source", "links", "out"):
        setattr(args, key, getattr(args, key).resolve())
    if Path.cwd() != ROOT or not args.out.is_relative_to(ROOT) or args.out.exists():
        cli.error("run at the checkout root with a fresh output directory")
    try:
        run(args)
    except (OSError, ValueError, RuntimeError, KeyError, subprocess.CalledProcessError) as exc:
        cli.exit(1, f"{exc}\n")


if __name__ == "__main__":
    main()
