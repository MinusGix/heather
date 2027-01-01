#!/usr/bin/env python3
"""Check a caller's prediction on all the return paths observed in the libuv experiment."""

import argparse
import json
from pathlib import Path
import re
import shutil
import subprocess

from checked_edits import exercise
from k1 import ROOT, require, verify_replay
from lift_libuv import digest, save
from owner import prove
import queue_agreement
import queue_completions
from queue_dequeue import arguments
from read import sha256

IMPORTS = """import examples::c::tactic::readback;
import examples::c::notify::client;
import self::registration;
import self::detach;
import self::metrics;
import self::tail;
import self::complete;
import self::notify;
import self::linked;
import self::combined;
import std::data::list::list;
import x86::Thread::Steps::{ Eventually };
"""


def sample(words, timeout):
    a, b = words
    return f"Source::Metrics::Sample::mk(ptr, bv({a}, 64), bv({b}, 64), bv({timeout & 0xffffffff}, 32))"


def claim(name, build, side, size, timeout, start, want):
    args, old, new, both = arguments(name)
    prefix = args[1:-1] + ", " if args else ""
    s = f"Detach::Observed::{name}::sources"
    m = f"Metrics::Observed::{name}"
    x = f"Source::Notify::Observed::{build}::source"
    last = f"Source::Metrics::Observed::{name}::input"
    caller, run = {"Before": ("l", "left"), "After": ("r", "right")}[side]
    return IMPORTS + f"""
namespace C::Object::Notify::Observed::{name} {{
    theorem client(
        {prefix}j: Detach::Site, t: Detach::Task, p: Detach::Protocol,
        batch: Dequeue::Batch({s}, j, t, p),
        h: Source::Links::Queue::Callback::Handler,
        source: h.source = {x},
        abi: h.win = win(Work::Observed::{name}::Before::body.abi),
        action: p.invoke = h.invoke,
        l: Client({s}, Detach::Observed::{name}::Before::version{old},
            {m}::Before::loop, j, t, p, h, Before::body),
        r: Client({s}, Detach::Observed::{name}::After::version{new},
            {m}::After::loop, j, t, p, h, After::body),
        ptr: Store::Address,
        length: t.jobs.len() = {size},
        known: Metrics::Known({caller}.run(), j, {sample(start, timeout)}),
    ): Eventually({caller}.prefix.own, Metrics::Readback({caller}.run(), j, {last},
        {sample(want, timeout)}), {caller}.prefix.v) {{
        have runs := callback{both}(j, t, p, batch, h, source, abi, action, l, r);
        have facts := {m}::linked{both};
        by c_readback(runs.right.{run}, facts.loops.pair.read, runs.left, facts.parsed,
            batch.fits, known, length)
    }}
}}
"""


def traces(directory, links, platform, host, compiler, version, site):
    """One reported reading per invocation. Retain the raw words from the run."""
    tag = compiler + "-" + version
    link = links[tag]
    require(link["image"] == site["image"] and link["mapping"] == site["mapping"]
            and link["sites"]["uv__queue_done"] == dict(body=site["body"], address=site["address"]),
            "different run or handler")
    receipt = link["measurements"]
    raw = (directory / platform / host / (tag + ".metrics")).read_bytes()
    require(sha256(raw) == receipt["sha256"], "changed counter trace")
    rows = raw.decode("ascii").splitlines()
    status = -125 if platform == "linux" else -4081
    require(len(rows) == 257 and receipt["batches"] == 256 and receipt["returns"] == 768
            and rows.pop() == f"batches 256 normal 768 cancelled 1024 status {status}", "unexpected batch count")
    samples = []
    for i in range(4):
        start = [2**64 - 3, 2**64 - 2] if i // 2 else [41, 9]
        timeout = 0 if i % 2 else -1
        for mask in range(64):
            row = [int(x) for x in rows[64 * i + mask].split()]
            require(len(row) == 9 and row[:3] == [mask, i // 2, i % 2]
                    and all(0 <= x < 2**64 for x in row[3:]), "bad mask, seed, timeout or word")
            sample = dict(start=start, timeout=timeout, six=row[3:5], one=row[5:7], empty=row[7:])
            if not mask:
                samples.append(sample)
            require(sample == samples[-1], "a mask changed the observed values")
    require(samples == receipt["examples"], "counter report disagrees with raw words")
    require(all(x["empty"] == samples[0]["empty"] for x in samples), "different values after reset")
    return dict(trace=receipt["sha256"], samples=samples)


def cases(name, build, inputs):
    """Two links, four starting states, three paths. The empty case always starts from reset."""
    ok, wrong, order = {}, {}, []

    def ask(tag, side, n, timeout, start, expected, error=None):
        key = side.lower() + "_" + tag
        ok[key] = claim(name, build, side, n, timeout, start, expected)
        if error is not None:
            bad = "bad_" + key
            wrong[bad] = claim(name, build, side, n, timeout, start, error)
            order.append(bad)
        order.append(key)

    for side, observation in inputs.items():
        samples = observation["samples"]
        ask("empty", side, 0, 0, [0, 0], samples[0]["empty"], [2**64 - 1, 0])
        for i, s in enumerate(samples):
            # The singleton is invoked on the counters produced by the six.
            error = [s["six"][0] + 1, s["six"][1]] if not i else None
            ask(f"one_{i}", side, 1, s["timeout"], s["six"], s["one"], error)
            # Miscount one job or apply the other timeout branch.
            a, b = s["six"]
            wrong_count = [(a + 1) % 2**64, b]
            wrong_timeout = [a, (b + (5 if s["timeout"] else -5)) % 2**64]
            ask(f"six_{i}", side, 6, s["timeout"], s["start"], s["six"],
                wrong_count if i < 2 else wrong_timeout)
    require(len(ok) == 18 and len(wrong) == 12, "missing observation")
    return ok, wrong, order


def observations(pair, directory, records, platform, host, compiler):
    links = records["hosts"][platform + "_" + host]["links"]
    return {side: traces(directory, links, platform, host, compiler, version, pair["sites"]["runtime"][side])
            for side, version in [("Before", "original"), ("After", "changed")]}


def files(src, directory):
    path = src / "receipt.json"
    data = json.loads(path.read_bytes())
    require(data["status"] == "checked" and list(data["pairs"]) == queue_agreement.names(), "different pairs")
    raw = (directory / "observed.json").read_bytes()
    records = json.loads(raw)
    require(records["status"] == "observed" and records["clients"] == data["inputs"]["clients"]
            and records["source"] == digest(queue_completions.CLIENT), "different measurement client")
    inputs = {}
    for name, item in data["pairs"].items():
        verify_replay(src / name, "combined", item["proof"])
        for key, expected in item["imports"].items():
            require(key.isidentifier() and digest(src / name / (key + ".hthr")) == expected["sha256"],
                    f"changed {name} {key}")
        coords = [x.lower() for x in re.findall("[A-Z][a-z]+", name)]
        platform, _, compiler = coords
        build = platform + "_" + compiler
        for side, version in [("Before", "original"), ("After", "changed")]:
            require(item["sites"]["handler"][side]["object"] == data["handlers"][build][version]["object"],
                    "mismatched compiler")
        require(item["sites"]["runtime"], "run notify_pair.py with --executions")
        inputs[name] = (build, observations(item, directory, records, *coords))
    return dict(combined=digest(path), observations=sha256(raw)), data, inputs


def check(src, dest, name, pair, inputs, rounds):
    print(name, flush=True)
    dest.mkdir()
    hashes = {k: v["sha256"] for k, v in dict(pair["imports"], combined=pair["proof"]).items()}
    for key, expected in hashes.items():
        target = dest / (key + ".hthr")
        shutil.copyfile(src / name / target.name, target)
        require(digest(target) == expected, f"changed {key}")
    valid, bad, order = cases(name, *inputs)
    proof = prove(dest, "client", valid[order[-1]])
    errors = {k: "`c_readback` refuses this: incorrect reading after the completion loop" for k in bad}
    timing = exercise(dest, proof, rounds, valid, bad, order, errors)
    codes = {key: sha256(src.encode()) for key, src in {**valid, **bad}.items()}
    return dict(proof=proof, imports=hashes, build=inputs[0], readings=inputs[1], buffers=codes, edit=timing, repaired=True)


def run(args):
    stamp, data, inputs = files(args.combined, args.executions)
    args.out.mkdir()
    path = args.out / "receipt.json"
    result = dict(status="checking", inputs=stamp, rounds=args.rounds, pairs={})
    save(path, result)
    for name, pair in data["pairs"].items():
        result["pairs"][name] = check(args.combined, args.out / name, name, pair, inputs[name], args.rounds)
        save(path, result)
    for name, row in result["pairs"].items():
        dest = args.out / name
        verify_replay(dest, "client", row["proof"])
        for key, expected in row["imports"].items():
            require(digest(dest / (key + ".hthr")) == expected, f"changed {key}")
    require(files(args.combined, args.executions)[0] == stamp, "changed inputs")
    result["status"] = "checked"
    save(path, result)
    print("Checked", path, flush=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("combined", type=Path, help="trusted notify_pair.py outputs with execution check")
    cli.add_argument("executions", type=Path, help="matching queue_completions.py results")
    cli.add_argument("--rounds", type=int, default=1)
    cli.add_argument("--out", type=Path, required=True)
    args = cli.parse_args()
    for key in ("combined", "executions", "out"):
        setattr(args, key, getattr(args, key).resolve())
    if Path.cwd() != ROOT or not args.out.is_relative_to(ROOT) or args.out.exists() or args.rounds < 1:
        cli.error("run at the checkout root with a new output directory and positive round count")
    try:
        run(args)
    except (OSError, ValueError, RuntimeError, KeyError, subprocess.CalledProcessError) as exc:
        cli.exit(1, f"{exc}\n")


if __name__ == "__main__":
    main()
