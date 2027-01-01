#!/usr/bin/env python3
"""Alternate proof clients of the linked loop, with intentional mistakes and repairs."""

import argparse
import json
from pathlib import Path
import shutil
import subprocess

from k1 import ROOT, require, verify_replay
from lift_libuv import digest, save
from owner import prove
import queue_agreement
from queue_dequeue import arguments
from checked_edits import exercise
from read import sha256

IMPORTS = """import examples::c::dequeue::client;
import self::detach;
import self::paths;
import self::dequeue;
import x86::Thread::View::{ View };
import x86::Thread::Steps::{ Eventually };
"""


def cases(name):
    """A theorem with the same parameters and a different question at each edit."""
    args, left, right, both = arguments(name)
    q = f"Detach::Observed::{name}"
    s = q + "::sources"
    versions = (q + "::Before::version" + left, q + "::After::version" + right)
    extra = (args[1:-1] + ",\n        ") if args else ""
    result = {}

    def variant(key, claim, proof):
        result[key] = IMPORTS + f"""
namespace C::Object::Dequeue::Observed::{name} {{
    theorem observe(
        {extra}j: Detach::Site, t: Detach::Task, p: Detach::Protocol,
        batch: Batch({s}, j, t, p),
        l: Client({s}, {versions[0]}, Before::plan, j, t, p),
        r: Client({s}, {versions[1]}, After::plan, j, t, p),
    ): {claim} {{
        let observed := loops{both}(j, t, p, batch, l, r);
        {proof}
    }}
}}
"""

    variant("entry", f"j.Entry({s}, t)", "observed.left")
    variant("old", "l.executed()", "observed.right.left")
    variant("new", "r.executed()", "observed.right.right")
    variant("pair", "r.executed() ∧ l.executed()", "⟨observed.right.right, observed.right.left⟩")
    variant("until_unlock", "l.caller.reaches() ∧ r.caller.reaches()",
            "⟨observed.right.left.prefix, observed.right.right.prefix⟩")
    variant("calls", "(v: View) → (start: r.run().detached(v)) → "
            "Trace(r.run(), r.inv, start.result.n, t.jobs, 0, v)", "observed.right.right.calls")
    variant("after_loop", "Eventually(l.run().own(), Result(l.run(), l.inv, j), l.caller.v)",
            "observed.right.left.reaches")
    return result


def wrong(name):
    valid = cases(name)
    return dict(reversed=valid["new"].replace("observed.right.right", "observed.right.left"),
                count=valid["calls"].replace("t.jobs, 0, v", "t.jobs, 1, v"),
                start=valid["after_loop"].replace("l.caller.v)", "l.caller.start)"))


def edits(dest, name, rounds, proof):
    sequence = ["entry", "old", "reversed", "new", "pair", "until_unlock", "count", "calls", "start", "after_loop"]
    bad = wrong(name)
    return exercise(dest, proof, rounds, cases(name), bad, sequence, {k: "type mismatch" for k in bad})


def files(src):
    """Recheck identities before trusting a folder from queue_dequeue.py."""
    path = src / "receipt.json"
    data = json.loads(path.read_bytes())
    require(data["status"] == "checked" and list(data["pairs"]) == queue_agreement.names(), "different pairs")
    for name, entry in data["pairs"].items():
        folder = src / name
        verify_replay(folder, "dequeue", entry["proof"])
        require(entry["sites"]["theorem"] == f"C::Object::Dequeue::Observed::{name}::loops", "wrong theorem")
        for key, expected in dict(entry["imports"], paths=entry["paths"]["sha256"]).items():
            require(key.isidentifier() and digest(folder / (key + ".hthr")) == expected, f"changed import {key}")
    return digest(path), data


def run(args):
    stamp, data = files(args.loops)
    args.out.mkdir()
    path = args.out / "receipt.json"
    result = dict(status="checking", inputs=stamp, rounds=args.rounds, pairs={})
    save(path, result)
    for name, pair in data["pairs"].items():
        print(name, flush=True)
        dest = args.out / name
        dest.mkdir()
        deps = dict(pair["imports"], paths=pair["paths"]["sha256"], dequeue=pair["proof"]["sha256"])
        for key, expected in deps.items():
            target = dest / (key + ".hthr")
            shutil.copyfile(args.loops / name / target.name, target)
            require(digest(target) == expected, f"changed {key}")
        proof = prove(dest, "client", cases(name)["after_loop"])
        timing = edits(dest, name, args.rounds, proof)
        codes = {key: sha256(src.encode()) for key, src in {**cases(name), **wrong(name)}.items()}
        result["pairs"][name] = dict(proof=proof, imports=deps, buffers=codes, edit=timing, repaired=True)
        save(path, result)
    for name, item in result["pairs"].items():
        dest = args.out / name
        verify_replay(dest, "client", item["proof"])
        for key, expected in item["imports"].items():
            require(digest(dest / (key + ".hthr")) == expected, f"changed {key}")
    require(files(args.loops)[0] == stamp, "changed loop proofs")
    result["status"] = "checked"
    save(path, result)
    print("Checked", path, flush=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("loops", type=Path, help="trusted queue_dequeue.py results")
    cli.add_argument("--rounds", type=int, default=5)
    cli.add_argument("--out", type=Path, required=True, help="a new directory under the checkout")
    args = cli.parse_args()
    args.out, args.loops = args.out.resolve(), args.loops.resolve()
    if Path.cwd() != ROOT or not args.out.is_relative_to(ROOT) or args.out.exists() or args.rounds < 1:
        cli.error("run at the checkout root with a fresh output directory and positive round count")
    try:
        run(args)
    except (OSError, ValueError, RuntimeError, KeyError, subprocess.CalledProcessError) as exc:
        cli.exit(1, f"{exc}\n")


if __name__ == "__main__":
    main()
