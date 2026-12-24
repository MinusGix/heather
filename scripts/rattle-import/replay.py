#!/usr/bin/env python3
"""Compare lib/x86 with the processor runs that SequentAI/x86-hol recorded.

    replay.py WORKDIR [--kind exec|fp|avx_fp|avx] [--count N] [--seed N] [--open] [--spoil]
    replay.py WORKDIR --keep FILE [--count N] [--seed N]

It fetches x86-hol into WORKDIR at a fixed commit. Build two programs first:

    cargo build --release -p heather-k1-cli
    cargo build --release -p heather-k1-arena --example evaluate

Each case has the bytes, the registers and memory before, and what an AMD EPYC
9V74 (Zen 4) did. The model fetches, decodes and runs the same bytes from the
same state in `Observe::differences` (lib/x86/Tests/Observe.hthr), and
Heather's kernel proves whether the outcome is the same. Bytes of the data and
stack pages that were not recorded are expected not to change. `--open` also counts the
bits that the manual leaves open. `--spoil` changes one thing in what was seen
in each case, and then each must differ. `--keep` writes a sample as a test file.
"""
import argparse
import json
import os
import random
import re
import subprocess
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.dont_write_bytecode = True
import observe

COMMIT = "4f90811e3f499e3300e3a76cf18cd26dcb3194c7"
SOURCE = "https://github.com/SequentAI/x86-hol"
NOTICE = ["What an AMD EPYC 9V74 (Zen 4) did with some instructions, as recorded in the tests of", f"SequentAI/x86-hol, {SOURCE}, commit",
          COMMIT + ".", "Copyright (c) 2026, Sequent Inc. BSD 3-Clause License, with its text in lib/x86/NOTICE.",
          "SPDX-License-Identifier: BSD-3-Clause", "The model has to do the same. The comment above each case is the name that x86-hol gives it."]
FAULTS = {"Fetch": 1, "Load": 2, "Store": 3, "Divide": 4, "Alignment": 5, "Unsupported": 6}
CODE, DATA, STACK = 0x100000, 0x200000, 0x300000


def recorded(work):
    """The cases of x86-hol at COMMIT."""
    out = os.path.join(work, "x86", "cases.json")
    if not os.path.exists(out):
        tree = os.path.join(work, "x86-hol")
        if not os.path.exists(tree):
            subprocess.run(["git", "init", "-q", tree], check=True)
            subprocess.run(["git", "-C", tree, "fetch", "-q", "--depth", "1", SOURCE, COMMIT], check=True)
            subprocess.run(["git", "-C", tree, "checkout", "-q", "FETCH_HEAD"], check=True)
        os.makedirs(os.path.dirname(out), exist_ok=True)
        subprocess.run([sys.executable, "-I", "-B", f"{observe.REPO}/scripts/rattle-import/parse_cases.py", os.path.join(tree, "tests"), out],
                       check=True, stdout=subprocess.DEVNULL)
    with open(out) as f:
        return json.load(f)["cases"]


def access(letters):
    return sum(n for n, x in zip((4, 2, 1), letters) if x == "T")


def case(c):
    """A recorded case in the form of observe.py."""
    kind, reached = c["kind"], c["outcome"] == "reached"
    # For an AVX case that faulted x86-hol wrote down the MXCSR of the start (`render_avx_fp`).
    wide, has_mxcsr = "avx" in kind, "mxcsr" in c and (reached or kind != "avx_fp")
    data, ret = bytes(c["data"]), c["ret"].to_bytes(8, "little")
    vec = [x | (y << 128) for x, y in zip(c["xmm"], c["ymmh"])] if wide else c["xmm"]
    pages = [(CODE, 5, 0xCC, [(c["entry"], bytes(c["bytes"]))] if c["entry"] < DATA else []),
             (DATA, access(c["perms"][:3]), 0, [(DATA, data)] if data else []),
             (STACK, access(c["perms"][3:]), 0, [(STACK + 0xFF8, ret)])]
    out = {"name": c["name"], "id": c["id"], "kind": kind, "bytes": bytes(c["bytes"]), "chip": "zen4", "leaves": [], "answers": [],
           "loaded": {"gpr": c["regs"], "rip": c["entry"], "flags": c["flags"], "mxcsr": c.get("mxcsr", 0x1F80), "fs": c.get("fs", 0), "gs": c.get("gs", 0),
                      "x87": [0] * 9 + [0x37F], "mask": [0], "vec": vec, "pages": pages},
           "scope": {"flags": c["mask"] if reached else 0, "mxcsr": has_mxcsr, "vec_bits": 256 if wide else 128, "vecs": 16, "bases": wide, "others": False},
           "regs": {}, "memory": [], "stop": [] if reached else None, "fault": 0 if reached else FAULTS[c["outcome"].split(":")[1]]}
    # Whatever is outside the recorded windows is expected not to change.
    if c["data_after"] and bytes(c["data_after"]) != data[:len(c["data_after"])]:
        out["memory"].append((DATA, bytes(c["data_after"])))
    if c["stack_after"]:
        b = bytes(c["stack_after"])
        out["memory"].append((STACK + 0x1000 - len(b), b))
    if has_mxcsr:
        out["regs"][18] = c["mxcsr_after"]
    if reached:
        out["regs"].update({i: v for i, v in enumerate(c["regs_after"]) if v != c["regs"][i]})
        out["regs"][16] = c["rip"]
        if (c["flags_after"] ^ c["flags"]) & c["mask"]:
            out["regs"][17] = c["flags_after"] & c["mask"]
        after = [x | (y << 128) for x, y in zip(c["xmm_after"], c["ymmh_after"])] if wide else c["xmm_after"]
        out["regs"].update({observe.FIRST_VECTOR + i: v for i, v in enumerate(after) if v != vec[i]})
        if wide:
            out["regs"].update({19 + i: c[k + "_after"] for i, k in enumerate(("fs", "gs")) if c[k + "_after"] != c[k]})
    return out


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("workdir")
    p.add_argument("--kind", choices=["exec", "fp", "avx_fp", "avx"])
    p.add_argument("--count", type=int)
    p.add_argument("--seed", type=int, default=1)
    p.add_argument("--jobs", type=int, default=4)
    p.add_argument("--size", type=int, default=100)
    p.add_argument("--keep")
    p.add_argument("--open", action="store_true")
    p.add_argument("--spoil", action="store_true")
    a = p.parse_args()
    rng = random.Random(a.seed)
    cases = [case(c) for c in recorded(a.workdir) if a.kind in (None, c["kind"])]
    for c, text in zip(cases, observe.disassemble([c["bytes"] for c in cases])):
        if re.fullmatch(r"rex\S*", text):       # a REX prefix that another prefix makes void
            text = observe.disassemble([c["bytes"][1:]])[0]
        c["family"] = observe.family(text)
    if a.keep:
        rng.shuffle(cases)
        observe.sample(a.keep, NOTICE, cases, a.count or 60, a.jobs, f"replay.py --keep FILE --count {a.count or 60} --seed {a.seed}")
        return
    if a.count:
        cases = [cases[i] for i in sorted(rng.sample(range(len(cases)), min(a.count, len(cases))))]
    if a.spoil:
        observe.report_spoiled(cases, rng, a.jobs, a.size)
    verdicts = observe.judge(cases, a.jobs, a.size)
    observe.report(cases, verdicts)
    if a.open:
        observe.report_open(cases, a.jobs, a.size)
    print(f"MXCSR was not recorded in {sum(not c['scope']['mxcsr'] for c in cases)} cases.")
    left = [(0xCD5 & ~c["scope"]["flags"]).bit_count() for c in cases if c["stop"] is not None]
    print(f"{sum(left)} flags in {sum(map(bool, left))} cases were not recorded, as the architecture does not define them.")


if __name__ == "__main__":
    main()
