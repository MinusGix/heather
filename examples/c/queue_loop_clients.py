#!/usr/bin/env python3
"""Alternate proof clients of the linked loop, with intentional mistakes and repairs."""

import argparse
import json
import os
from pathlib import Path
import shutil
from statistics import median
import subprocess
import tempfile

from k1 import ROOT, require, verify_replay
from lift_libuv import digest, save
from owner import prove
import queue_agreement
from queue_dequeue import arguments
from rapid import EXAMPLES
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


def edits(dest, name, rounds):
    # Keep the same *module* name. The client theorem itself keeps
    # the same name and binders too, so a cached previous body could
    # produce a false positive if error recovery reused stale terms.
    ok, bad = cases(name), wrong(name)
    require(len(set((*ok.values(), *bad.values()))) == len(ok) + len(bad), "duplicate edit")
    # Put each repair immediately after its matching mistake.
    sequence = ["entry", "old", "reversed", "new", "pair", "until_unlock", "count", "calls", "start", "after_loop"]
    require(set(sequence) == set(ok) | set(bad) and not set(ok) & set(bad), "wrong edit schedule")
    template = dest / "client.hthr"
    require(template.is_file(), "missing checked client")
    with tempfile.TemporaryDirectory(dir=dest) as tmp:
        folder = Path(tmp)
        paths = {}
        for key, src in {**ok, **bad}.items():
            item = folder / (key + ".hthr")
            item.write_text(src)
            paths[key] = item
        order = ["after_loop"] + sequence * rounds
        response = subprocess.run(["scripts/capped", EXAMPLES / "proof_edit", template],
                                  input="".join(f"{paths[k]}\n" for k in order), cwd=ROOT,
                                  env={**os.environ, "CPU_SECONDS": "1800"},
                                  capture_output=True, text=True)
        for key in bad:
            require(response.stderr.count(f"{paths[key]}: type mismatch") == rounds,
                    f"expected a type error for {key}: {response.stderr[:1000]}")
        lines = response.stdout.splitlines()
        require(response.returncode == 1 and len(lines) == len(order) + 1
                and response.stderr.rstrip().endswith(f"{rounds * len(bad)} buffers rejected"),
                response.stderr[:1600] or "unexpected proof_edit response")
        ready, shared, opening = lines[0].split("\t")
        require(ready == "ready" and int(shared) > 0, "wrong startup response")
        timings = {key: [] for key in ok}
        rejected = {key: 0 for key in bad}
        for i, (line, key) in enumerate(zip(lines[1:], order), 1):
            fields = line.split("\t")
            require(int(fields[1]) == i, f"wrong request at {key}")
            if key in bad:
                require(fields == ["rejected", str(i)], f"{key} was accepted")
                rejected[key] += 1
            else:
                require(len(fields) == 4 and fields[0] == "checked" and int(fields[2]) == 1, f"{key}: {line}")
                if i == 1:
                    first = int(fields[3])
                else:
                    timings[key].append(int(fields[3]))
        samples = [v for values in timings.values() for v in values]
        print(f"  {len(samples)} changes {median(samples) / 1000:.3f} ms median, "
              f"{sum(rejected.values())} rejected", flush=True)
        return dict(imports=int(shared), startup_us=int(opening), first_us=first,
                    median_us=median(samples), times_us=timings, rejected=rejected, order=sequence)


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


def exported(dest, proof):
    """After a bad buffer, the repaired export must match a fresh check."""
    template = dest / "client.hthr"
    with tempfile.TemporaryDirectory(dir=dest) as tmp:
        folder = Path(tmp)
        bad = folder / "start.hthr"
        bad.write_text(wrong(dest.name)["start"])
        out = folder / "wires"
        response = subprocess.run(["scripts/capped", EXAMPLES / "proof_edit", template, "--out", out, bad, template],
                                  env={**os.environ, "CPU_SECONDS": "1800"}, text=True, capture_output=True)
        lines = response.stdout.splitlines()
        require(len(lines) == 3 and lines[0].startswith("ready\t") and lines[1] == "rejected\t1"
                and lines[2].startswith("checked\t2\t1\t")
                and response.returncode == 1 and f"{bad}: type mismatch" in response.stderr
                and response.stderr.rstrip().endswith("1 buffers rejected"), response.stderr[:1600])
        require(list(out.iterdir()) == [out / "2.k1"] and digest(out / "2.k1") == proof["wire_sha256"],
                "post-error export differs from fresh proof")
    print("  repaired export matches the independently replayed proof", flush=True)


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
        timing = edits(dest, name, args.rounds)
        require(timing["imports"] + 1 == proof["arena"]["entries"], "mismatched client size")
        exported(dest, proof)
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
