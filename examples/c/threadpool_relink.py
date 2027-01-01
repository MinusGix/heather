#!/usr/bin/env python3
"""Relink counterexamples from threadpool_source.py. Never run these executables."""

import argparse
import json
from pathlib import Path
import subprocess
from types import SimpleNamespace

from k1 import ROOT, require, verify_replay
from libuv import Build
from lift_libuv import digest, inputs, save
from linked_image import Image
from owner_clients import load, probe
from owner_evidence import collect
from read import sha256
import threadpool_edits as edits
import threadpool_objects as objects


def source(clients, directory):
    stamp, pairs = collect(clients)
    path = directory / "receipt.json"
    raw = path.read_bytes()
    report = json.loads(raw)
    require(report["status"] == "checked" and report["clients"] == stamp, "unverified worker input")
    verify_replay(directory, "thread", report["proof"])
    owner = json.loads((clients / "receipt.json").read_bytes())
    builds = {(b["platform"], b["compiler"]): b for b in owner["builds"]}
    variants = {}
    for (target, compiler), b in builds.items():
        key = target + "_" + compiler
        meta = report["builds"][key]
        src = meta["original"]
        require(report["refused"][key] and "objects" in meta, "need --controls on worker source")
        pool = b["units"]["pool"]
        data = Path(pool["compile"][-3]).read_bytes()
        require(sha256(data) == src["source"], "changed original source")
        a, z = src["spans"]["thread"]
        worker = data[a:z]
        require(sha256(worker) == meta["fields"]["thread"], "different worker")
        variants[key] = {"original": Path(pool["object"])}
        for name, text in edits.changes(worker).items():
            obj = directory / key / "edits" / (name + ".o")
            unit = data[:a] + text + data[z:]
            require(unit == obj.with_suffix(".i").read_bytes(), f"different source for {key} {name}")
            seen = meta["objects"][name]
            require(sha256(unit) == seen["unit"] and sha256(text) == seen["source"]
                    and digest(obj) == seen["object"], f"different object for {key} {name}")
            if name in edits.WITNESSES:
                variants[key][name] = obj
        for name, obj in variants[key].items():
            seen = objects.sites(obj, target)
            require(all(v == meta["objects"][name][k] for k, v in seen.items()), "different worker evidence")
    require(digest(path) == sha256(raw), "source receipt changed")
    return sha256(raw), builds, variants, {p["name"]: p["programs"]["original"]["pool"] for p in pairs}


def relink(cc, client, host, pool, name, symbol="worker"):
    items = [pool if key == "threadpool.c" else obj for key, (obj, _) in host.items()]
    image = cc.path(name)
    mapping = cc.dest / (name + ".map")
    cc.run(cc.cc, *cc.flags, client, *items, *cc.link, *cc.libraries,
           "-Wl,--discard-none", "-Xlinker", "-Map=" + str(mapping), "-o", image)
    return load(pool, symbol, image, mapping)


def verify(row, pool, target):
    linked = row["linked"]
    image = Image(Path(linked["image"]), target)
    require(row["name"] == "worker" and row["file"] == str(pool) and row["object_sha256"] == digest(pool)
            and row["target"] == target and row["binding"] == "local" and row["skip"] == 0
            and row["length"] == row["bound"] and linked["address"] == image.address("worker"),
            "unexpected worker selection")
    raw = pool.read_bytes()[row["offset"]:row["offset"] + row["length"]]
    require(len(raw) == row["length"] and row["bytes_sha256"] == sha256(bytes.fromhex(linked["bytes"])),
            "different linked worker bytes")
    return dict(object=row["object_sha256"], image=linked["sha256"], mapping=linked["map_sha256"],
                before=sha256(raw), after=row["bytes_sha256"],
                entry=linked["address"], bytes=row["length"], instructions=len(row["lines"]),
                relocations=len(row["relocation"]["fields"]))


def original(pool, obj):
    link = pool["linked"]
    row = load(obj, "worker", Path(link["image"]), Path(link["map"]))
    require(link["sha256"] == row["linked"]["sha256"] and link["map_sha256"] == row["linked"]["map_sha256"]
            and pool["object_sha256"] == row["object_sha256"], "wrong original image")
    return row


def hosts(args, builds, variants):
    """Recover the matching host objects and probe for every platform and compiler."""
    for (target, compiler), host in builds.items():
        windows = target == "windows"
        cfg = SimpleNamespace(out=args.out / target, libuv=args.libuv, windows=windows, sysroot=args.sysroot)
        cc = Build(cfg, compiler == "clang", link_only=True)
        cc.dest.mkdir(parents=True)
        inventory = (args.windows if windows else args.linux) / compiler / "audit/inventory.json"
        require(digest(inventory) == host["inventory_sha256"], "different inventory")
        units = dict(inputs(cc.source, inventory)[2])
        require(units["threadpool.c"][0].resolve() == variants[target + "_" + compiler]["original"].resolve(),
                "wrong host build")
        client = probe(cc, False)
        require(digest(client) == digest(args.clients / target / compiler / client.name), "different client")
        yield target, compiler, cc, client, units
        require(digest(inventory) == host["inventory_sha256"] and dict(inputs(cc.source, inventory)[2]) == units,
                "changed host inputs")


def run(args):
    stamp, builds, variants, saved = source(args.clients, args.source)
    report = dict(status="linking", source=stamp, links={})
    args.out.mkdir()
    for target, compiler, cc, client, units in hosts(args, builds, variants):
        for alt in ("gcc", "clang"):
            pair = target.title() + compiler.title() + alt.title()
            group = {}
            for name, pool in variants[target + "_" + alt].items():
                row = (original(saved[pair], pool) if name == "original"
                       else relink(cc, client, units, pool, alt + "-" + name))
                group[name] = verify(row, pool, target)
                save(cc.dest / (alt + "-" + name + ".json"), row)
            report["links"][pair] = group
            require(all(group["original"]["after"] != group[k]["after"] for k in edits.WITNESSES),
                    f"unexpected identical linked worker in {pair}")
            print(pair, "identical unlinked worker for",
                  [k for k in edits.WITNESSES if group[k]["before"] == group["original"]["before"]], flush=True)
            save(args.out / "receipt.json", report)
    require(source(args.clients, args.source)[0] == stamp and set(report["links"]) == set(saved),
            "changed input receipts")
    report["status"] = "linked"
    save(args.out / "receipt.json", report)


def main(description=__doc__, driver=run, evidence="threadpool_source.py --controls"):
    cli = argparse.ArgumentParser(description=description)
    cli.add_argument("libuv", type=Path)
    cli.add_argument("clients", type=Path, help="trusted owner_clients.py inputs")
    cli.add_argument("source", type=Path, help=f"trusted {evidence} results")
    cli.add_argument("linux", type=Path, help="gcc and clang audit directories")
    cli.add_argument("--windows", type=Path, required=True, help="MinGW-w64 builds")
    cli.add_argument("--sysroot", type=Path, required=True)
    cli.add_argument("--out", type=Path, required=True)
    args = cli.parse_args()
    args.out = args.out.resolve()
    args.clients = args.clients.resolve()
    args.source = args.source.resolve()
    if Path.cwd() != ROOT or not args.out.is_relative_to(ROOT) or args.out.exists():
        cli.error("run at the checkout root with a fresh output directory")
    try:
        driver(args)
    except (OSError, ValueError, RuntimeError, KeyError, subprocess.CalledProcessError) as exc:
        cli.exit(1, f"{exc}\n")


if __name__ == "__main__":
    main()
