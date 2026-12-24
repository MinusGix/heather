#!/usr/bin/env python3
"""Compare lib/x86 with the processor runs that SequentAI/x86-hol recorded.

    replay.py WORKDIR [--kind KIND] [--processor NAME] [--count N] [--seed N] [--open] [--spoil] [--as-written]
    replay.py WORKDIR --keep FILE [--count N] [--seed N]

It fetches x86-hol into WORKDIR at a fixed commit. Build two programs first:

    cargo build --release -p heather-k1-cli
    cargo build --release -p heather-k1-arena --example evaluate

Each case has the bytes, the registers and memory before, and what a processor
did (recordings.py reads them). The model fetches, decodes and runs the same
bytes from the same state as the chip that it was, in `Observe::end`
(lib/x86/Tests/Observe.hthr), and Heather's kernel proves whether the outcome is
the same. Where only a part of the state was recorded, partly.hthr compares that
part. Bytes of the data and stack pages that were not recorded are expected not
to change. `--open` also counts the bits that the manual leaves open. `--spoil`
changes one thing in what was seen in each case, and then each must differ.
`--as-written` takes the state after an unmasked floating-point exception from
x86-hol's scripts, which have the state from before it there. `--keep` writes a
sample as a test file.
"""
import argparse
import os
import random
import re
import subprocess
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.dont_write_bytecode = True
import observe
import recordings

COMMIT = "261d2f368ed25c8b9a27919827e04626a76fc923"
SOURCE = "https://github.com/SequentAI/x86-hol"
NOTICE = ["What some processors did with some instructions, as recorded in the tests of SequentAI/x86-hol,", f"{SOURCE}, commit", COMMIT + ".",
          "Copyright (c) 2026, Sequent Inc. BSD 3-Clause License, with its text in lib/x86/NOTICE.", "SPDX-License-Identifier: BSD-3-Clause",
          "`zen4` stands for the processor that x86-hol doesn't name, by its tests an AMD EPYC 9V74.",
          "The model has to do the same. The comment above each case is the name that x86-hol gives it."]


def checkout(work):
    """A checkout of x86-hol at COMMIT."""
    tree = os.path.join(work, "x86-hol")
    if not os.path.exists(tree):
        subprocess.run(["git", "init", "-q", tree], check=True)
        subprocess.run(["git", "-C", tree, "fetch", "-q", "--depth", "1", SOURCE, COMMIT], check=True)
        subprocess.run(["git", "-C", tree, "checkout", "-q", "FETCH_HEAD"], check=True)
    at = subprocess.run(["git", "-C", tree, "rev-parse", "HEAD"], capture_output=True, text=True, check=True).stdout.strip()
    if at != COMMIT:
        sys.exit(f"{tree} is at {at}, not at {COMMIT}")
    return tree


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("workdir")
    p.add_argument("--kind", choices=recordings.KINDS)
    p.add_argument("--processor")
    p.add_argument("--count", type=int)
    p.add_argument("--seed", type=int, default=1)
    p.add_argument("--jobs", type=int, default=4)
    p.add_argument("--size", type=int, default=100)
    p.add_argument("--keep")
    p.add_argument("--open", action="store_true")
    p.add_argument("--spoil", action="store_true")
    p.add_argument("--as-written", action="store_true")
    a = p.parse_args()
    rng = random.Random(a.seed)
    cases = [c for c in recordings.recordings(checkout(a.workdir), a.as_written) if a.kind in (None, c["kind"]) and a.processor in (None, c["processor"])]
    if not cases:
        sys.exit("there is no such case")
    for c, text in zip(cases, observe.disassemble([c["bytes"] for c in cases])):
        if re.fullmatch(r"rex\S*", text):       # a REX prefix that another prefix makes void
            text = observe.disassemble([c["bytes"][1:]])[0]
        c["family"] = recordings.ONE_FAMILY.get(c["kind"]) or observe.family(text)
    if a.keep:
        rng.shuffle(cases)
        observe.sample(a.keep, NOTICE, cases, a.count or 60, a.jobs, f"replay.py --keep FILE --count {a.count or 60} --seed {a.seed}")
        return
    if a.count:
        cases = [cases[i] for i in sorted(rng.sample(range(len(cases)), min(a.count, len(cases))))]
    if a.spoil:
        observe.report_spoiled(cases, rng, a.jobs, a.size)
    observe.report(cases, observe.judge(cases, a.jobs, a.size))
    if a.open:
        observe.report_open(cases, a.jobs, a.size)
    seen = lambda c, place: any(p == place for p, _, _ in c["looks"]) if "looks" in c else c["scope"]["mxcsr"] if place == 18 else c["stop"] is not None
    print(f"MXCSR was not recorded in {sum(not seen(c, 18) for c in cases)} cases.")
    left = [(0xCD5 & ~c["scope"]["flags"]).bit_count() for c in cases if seen(c, 17)]
    print(f"{sum(left)} flags in {sum(map(bool, left))} cases were not recorded, as the architecture does not define them.")


if __name__ == "__main__":
    main()
