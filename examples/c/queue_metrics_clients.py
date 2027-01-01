#!/usr/bin/env python3
"""Change a postcondition of the complete callback without reopening the two links."""

import argparse
import json
from pathlib import Path
import shutil
import subprocess

from k1 import ROOT, heather, require, verify_replay
from lift_libuv import digest, save
from owner import prove
import queue_agreement
from queue_dequeue import arguments
from checked_edits import exercise
from read import sha256

BASE = """import examples::c::metrics::caller;
import self::registration;
import self::detach;
import self::metrics;
import self::tail;
import self::complete;
import x86::Thread::Calls;
import x86::Thread::Pieces;
import x86::Thread::View::{ View };
"""


def claims(name):
    """Derive stack separation from the actual frame plans once per link."""
    args, left, right, both = arguments(name)
    q = "Detach::Observed::" + name
    return BASE + f"""
namespace C::Object::Metrics::Observed::{name} {{
    theorem before: Below(Work::Observed::{name}::Before::instance) {{
        λ v => by c_stack
    }}

    theorem after: Below(Work::Observed::{name}::After::instance) {{
        λ v => by c_stack
    }}

    theorem framed{args}: Framed({q}::sources, {q}::Before::version{left}, {q}::After::version{right},
        Before::loop, After::loop, Source::Metrics::Observed::{name}::input)
    {{
        linked{both}.frame(before, after)
    }}
}}
"""


def cases(name):
    args, left, right, both = arguments(name)
    q = "Detach::Observed::" + name
    last = "Source::Metrics::Observed::" + name + "::input"
    extra = (args[1:-1] + ",\n        ") if args else ""
    result = {}

    def variant(key, claim, proof):
        result[key] = BASE + f"""import self::frame;

namespace C::Object::Metrics::Observed::{name} {{
    theorem observe(
        {extra}j: Detach::Site, t: Detach::Task, p: Detach::Protocol,
        batch: Dequeue::Batch({q}::sources, j, t, p),
        l: Client({q}::sources, {q}::Before::version{left}, Before::loop, j, t, p),
        r: Client({q}::sources, {q}::After::version{right}, After::loop, j, t, p),
    ): {claim} {{
        have runs := framed{both}(j, t, p, batch, l, r);
        {proof}
    }}
}}
"""

    variant("entry", f"j.Entry({q}::sources, t)", "runs.left")
    variant("old", f"l.reaches({last})", "runs.right.left")
    variant("new", f"r.reaches({last})", "runs.right.right")
    variant("pair", f"r.reaches({last}) ∧ l.reaches({last})", "⟨runs.right.right, runs.right.left⟩")
    first, second = f"l.project(last := {last}, runs.right.left", f"r.project(last := {last}, runs.right.right"
    variant("caller", "l.shows(λ u => u.rip = l.prefix.v.returnTo() ∧ u.gpr.rsp = l.prefix.v.gpr.rsp + bv(8, 64))",
            f"{first}, λ u back => by c_abi(back.reply, back.extra))")
    more = ("u.gpr.rsi = r.prefix.v.gpr.rsi ∧ u.gpr.rdi = r.prefix.v.gpr.rdi" if name.startswith("Windows")
            else "u.gpr.r14 = r.prefix.v.gpr.r14 ∧ u.gpr.r15 = r.prefix.v.gpr.r15")
    variant("preserve", f"r.shows(λ u => u.flags.df = false ∧ u.gpr.rbx = r.prefix.v.gpr.rbx ∧ {more})",
            f"{second}, λ u back => by c_abi(back.reply, back.extra))")
    variant("account", f"l.shows(Account(l.run(), j, {last}))", f"{first}, λ u back => back.account())")
    variant("counters", f"(sample: Source::Metrics::Sample) → (k: ℕ) → Forecast(r.run(), j, sample, k)\n"
            f"        → r.shows(Measured(r.run(), j, {last}, sample.next(k)))",
            f"λ sample k f => {second}, λ u back =>\n"
            f"            back.measured(linked{both}.loops.pair.read, runs.left, linked{both}.parsed, f))")
    return result


ORDER = ["entry", "old", "reversed", "new", "pair", "wrong_sp", "caller", "volatile",
         "preserve", "other_image", "account", "extra_job", "counters"]


def mistakes(valid):
    bad = dict(reversed=valid["new"].replace("runs.right.right", "runs.right.left"),
               wrong_sp=valid["caller"].replace("bv(8, 64)", "bv(16, 64)"),
               volatile=valid["preserve"].replace("gpr.rbx", "gpr.rax"),
               other_image=valid["account"].replace("runs.right.left", "runs.right.right"),
               extra_job=valid["counters"].replace("sample.next(k)", "sample.next(k + 1)"))
    return bad


def files(src):
    path = src / "receipt.json"
    data = json.loads(path.read_bytes())
    require(data["status"] == "checked" and list(data["pairs"]) == queue_agreement.names(), "different pairs")
    for name, entry in data["pairs"].items():
        verify_replay(src / name, "complete", entry["proof"])
        require(entry["sites"]["theorem"] == f"C::Object::Metrics::Observed::{name}::callback", "wrong theorem")
        for key, expected in entry["imports"].items():
            require(key.isidentifier() and digest(src / name / (key + ".hthr")) == expected["sha256"],
                    f"changed import {key}")
    return digest(path), data


def check(src, dest, name, pair, rounds):
    print(name, flush=True)
    dest.mkdir()
    hashes = {k: v["sha256"] for k, v in dict(pair["imports"], complete=pair["proof"]).items()}
    for key, expected in hashes.items():
        require(key.isidentifier(), "invalid dependency name")
        target = dest / (key + ".hthr")
        shutil.copyfile(src / name / target.name, target)
        require(digest(target) == expected, f"changed {key}")
    frame = dest / "frame.hthr"
    frame.write_text(claims(name))
    heather("fmt", "--write", "--quiet", frame, seconds=600)
    hashes["frame"] = digest(frame)
    valid = cases(name)
    bad = mistakes(valid)
    proof = prove(dest, "client", valid[ORDER[-1]])
    errors = {k: "type mismatch" for k in bad}
    errors.update(wrong_sp="there is no instance", volatile="there is no instance")
    timing = exercise(dest, proof, rounds, valid, bad, ORDER, errors)
    codes = {key: sha256(src.encode()) for key, src in {**valid, **bad}.items()}
    return dict(proof=proof, imports=hashes, buffers=codes, edit=timing, repaired=True)


def run(args):
    stamp, data = files(args.callbacks)
    args.out.mkdir()
    path = args.out / "receipt.json"
    result = dict(status="checking", inputs=stamp, rounds=args.rounds, pairs={})
    save(path, result)
    for name, pair in data["pairs"].items():
        result["pairs"][name] = check(args.callbacks, args.out / name, name, pair, args.rounds)
        save(path, result)
    for name, item in result["pairs"].items():
        dest = args.out / name
        verify_replay(dest, "client", item["proof"])
        for key, expected in item["imports"].items():
            require(digest(dest / (key + ".hthr")) == expected, f"changed {key}")
    require(files(args.callbacks)[0] == stamp, "changed inputs")
    result["status"] = "checked"
    save(path, result)
    print("Checked", path, flush=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("callbacks", type=Path, help="trusted queue_metrics.py results")
    cli.add_argument("--rounds", type=int, default=5)
    cli.add_argument("--out", type=Path, required=True, help="a new directory under the checkout")
    args = cli.parse_args()
    args.out, args.callbacks = args.out.resolve(), args.callbacks.resolve()
    if Path.cwd() != ROOT or not args.out.is_relative_to(ROOT) or args.out.exists() or args.rounds < 1:
        cli.error("run at the checkout root with a fresh output directory and positive round count")
    try:
        run(args)
    except (OSError, ValueError, RuntimeError, KeyError, subprocess.CalledProcessError) as exc:
        cli.exit(1, f"{exc}\n")


if __name__ == "__main__":
    main()
