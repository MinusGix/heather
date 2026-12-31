#!/usr/bin/env python3
"""Prove two Windows error translators in libuv and relink two unchanged clients.

Use a trusted checkout and the Windows output of libuv.py --prove. This
runs both compiler drivers and all four executables under Wine.
"""

import argparse
import json
from pathlib import Path
import subprocess

from dispatch_build import NAMES, OBSERVER, canonical, collect, compile_client, load, observe, observed
from dispatch_client import sites
from dispatch_coff import extract
from dispatch_image import measured
from dispatch_proof import modules
from k1 import ROOT, check, heather, require, verify_replay
from libuv import Build
from read import sha256


def generated(units, client):
    caller = Path(client["client"]).read_bytes()
    require(sha256(caller) == client["client_sha256"] and sha256(OBSERVER.read_bytes()) == client["source_sha256"],
            "changed Windows client")
    inputs = []
    for u, r in zip(units, client["images"], strict=True):
        data, obj = load(u)
        require(r["label"] == u["label"] and client["client"] in r["command"] and u["archive"] in r["command"],
                "different archive or client")
        image = measured(r["image"]["image"])
        require(canonical(image) == canonical(r["image"]), "different Windows image")
        link = extract(obj, image)
        require(canonical(link) == canonical(r["link"]) and list(link["placement"][2:4]) == u["starts"],
                "different table or relocation")
        text = Path(r["log"]).read_bytes()
        require(sha256(text) == r["log_sha256"] and canonical(observed(text, u["switch"])) == canonical(r["observed"]),
                "different observations")
        record = dict(label=u["label"], image=image, link=link, sites=sites(image), switch=u["switch"])
        inputs.append((record, data, obj))
    proofs = modules(inputs, caller)
    for r, (proposal, _, _) in zip(client["images"], inputs, strict=True):
        require(canonical(r["sites"]) == canonical(proposal["sites"]), "different client site or theorem")
    return proofs


def propose(units, client):
    inputs = [(dict(r, switch=u["switch"]), *load(u))
              for u, r in zip(units, client["images"], strict=True)]
    return modules(inputs, Path(client["client"]).read_bytes())


def digests(texts):
    return {k: sha256(v.encode()) for k, v in texts.items()}


def saved(folder, texts):
    return {k: sha256((folder / (k + ".hthr")).read_bytes()) for k in texts}


def prove(out, units, client):
    folder = out / client["name"]
    folder.mkdir()
    texts = propose(units, client)
    for name, text in texts.items():
        (folder / (name + ".hthr")).write_text(text)
    heather("fmt", "--write", "--quiet", folder, seconds=240)
    wire = folder / "comparison.k1"
    result = check(wire.with_suffix(".hthr"), wire=wire, seconds=2400, arena_fuel=3_000_000_000)
    inputs = saved(folder, texts)
    return dict(**result, wire_sha256=sha256(wire.read_bytes()), certificate_sha256=inputs["comparison"],
                proposals=digests(texts), modules=inputs)


def checked(out, record):
    """Re-read the local evidence and regenerate the obligations before indexing it."""
    clients = record["clients"]
    units = record["builds"]
    require(tuple(c["name"] for c in clients) == NAMES and tuple(u["label"].lower() for u in units) == NAMES,
            "expected two Windows clients and two providers")
    entries = {}
    for client in clients:
        folder = out / client["name"]
        proof = client["proof"]
        entries[client["name"]] = verify_replay(folder, "comparison", proof)
        texts = generated(units, client)
        require(digests(texts) == proof["proposals"] and saved(folder, texts) == proof["modules"],
                "different dispatch obligations")
    return entries


def run(opt):
    require(Path.cwd() == ROOT, "run in the Heather checkout")
    opt.windows = True
    out = opt.out.resolve()
    out.mkdir(parents=True)
    path = out / "dispatch.json"
    src = opt.libuv.resolve() / "src/win/error.c"
    units = [collect(opt.build, name, src, out) for name in NAMES]
    record = dict(builds=units, clients=[])

    def save():
        path.write_text(json.dumps(record, indent=2) + "\n")

    for name in NAMES:
        build = Build(opt, name == "clang")
        c = compile_client(build, out)
        c["images"] = [observe(build, out, c, u) for u in units]
        record["clients"].append(c)
    save()
    for c in record["clients"]:
        c["proof"] = prove(out, units, c)
        save()
    checked(out, json.loads(path.read_bytes()))
    if opt.controls:
        from dispatch_checks import controls, receipts
        record["rejected"] = controls(out, record)
        record["stale"] = receipts(out, record, checked)
        save()
    images = [r for c in record["clients"] for r in c["images"]]
    print(sum(r["observed"]["calls"] for r in images), "observed calls,",
          sum(len(r["sites"]) for r in images), "checked call sites in", len(images), "executables")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("libuv", type=Path, help="trusted libuv 1.52.1 checkout")
    cli.add_argument("build", type=Path, help="Windows output of libuv.py --prove")
    cli.add_argument("--sysroot", required=True, type=Path, help="MinGW-w64 sysroot used for Windows Clang")
    cli.add_argument("--out", required=True, type=Path, help="new directory for the proofs, clients and receipt")
    cli.add_argument("--controls", action="store_true", help="also require rejection of changed claims")
    try:
        run(cli.parse_args())
    except (KeyError, ValueError, RuntimeError, OSError, subprocess.SubprocessError) as exc:
        cli.error(str(exc))


if __name__ == "__main__":
    main()
