#!/usr/bin/env python3
"""Link all five alternative store orders into each host. Keep the ordinary link as a control."""

import json
from pathlib import Path

from k1 import require, verify_replay
from lift_libuv import digest, save
from owner_evidence import collect
from pool_links import function
from read import sha256
import submit_edits as edits
import submit_inputs
import threadpool_relink as links

ENTRY = "uv_queue_work"


def source(clients, directory):
    """Reconstruct the proposal and each edited translation unit from the original inputs."""
    stamp, pairs = collect(clients)
    path = directory / "receipt.json"
    raw = path.read_bytes()
    receipt = json.loads(raw)
    require(receipt["status"] == "checked" and receipt["clients"] == stamp, "unverified inputs")
    verify_replay(directory, "orders", receipt["proof"])
    owner = json.loads((clients / "receipt.json").read_bytes())
    builds = {(b["platform"], b["compiler"]): b for b in owner["builds"]}
    items, variants = {}, {}
    for (target, compiler), b in builds.items():
        key = target + "_" + compiler
        pool = b["units"]["pool"]
        meta = receipt["builds"][key]
        data = Path(pool["compile"][-3]).read_bytes()
        spans = submit_inputs.select(data)
        require(sha256(data) == pool["input_sha256"] == meta["original"]["source"]
                and spans == meta["original"]["spans"], "different translation unit")
        parts = {k: data[slice(*span)] for k, span in spans.items()}
        items[key] = dict(parts=parts, report=meta)
        a, z = spans["enqueue"]
        variants[key] = {}
        for name, text in {"original": parts["enqueue"], **edits.changes(parts["enqueue"])}.items():
            obj = (Path(pool["object"]) if name == "original" else directory / key / "orders" / (name + ".o"))
            unit = data[:a] + text + data[z:]
            if name != "original":
                require(unit == obj.with_suffix(".i").read_bytes(), f"different edited source for {key} {name}")
            expect = dict(edits.measure(obj, target), unit=sha256(unit), source=sha256(text))
            require(expect == meta["orders"][name], f"different object for {key} {name}")
            variants[key][name] = obj
    require(sha256(edits.propose(items).encode()) == receipt["proof"]["proposal_sha256"]
            and digest(path) == sha256(raw), "changed source proof")
    return sha256(raw), builds, items, variants, {p["name"]: p["programs"]["original"]["pool"] for p in pairs}


def summary(row, obj):
    link = row["linked"]
    body = bytes.fromhex(link["bytes"])
    require(row["name"] == ENTRY and row["file"] == str(obj) and row["object_sha256"] == digest(obj)
            and row["length"] == row["bound"] == len(body) and row["skip"] == 0
            and row["binding"] == "external" and row["bytes_sha256"] == sha256(body),
            "unexpected public entry")
    return dict(object=row["object_sha256"], image=link["sha256"], mapping=link["map_sha256"],
                body=sha256(body), entry=link["address"], bytes=len(body), instructions=len(row["lines"]))


def run(args):
    stamp, builds, _, variants, saved = source(args.clients, args.source)
    report = dict(status="linking", source=stamp, pairs={})
    args.out.mkdir()
    for target, compiler, cc, client, units in links.hosts(args, builds, variants):
        for alt in ("gcc", "clang"):
            pair = target.title() + compiler.title() + alt.title()
            key = target + "_" + alt
            group = {}
            for name, pool in variants[key].items():
                tag = alt + "-" + name
                row = (function(saved[pair], ENTRY, "external") if name == "original" else
                       links.relink(cc, client, units, pool, tag, ENTRY))
                group[name] = summary(row, pool)
                save(cc.dest / (tag + ".json"), row)
            count = sum(s["body"] == group["original"]["body"] for s in group.values()) - 1
            print(pair, count, "of 5 linked entries identical to the original", flush=True)
            report["pairs"][pair] = dict(target=target, host=compiler, pool=alt, build=key, variants=group)
            save(args.out / "receipt.json", report)
    require(source(args.clients, args.source)[0] == stamp and set(report["pairs"]) == set(saved),
            "source or links changed")
    report["status"] = "linked"
    save(args.out / "receipt.json", report)


if __name__ == "__main__":
    links.main(__doc__, run, "submit_edits.py")
