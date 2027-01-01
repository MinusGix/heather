#!/usr/bin/env python3
"""Inspect a concrete Cerberus execution alongside each exhaustive pointer-byte result."""

import argparse
from collections import Counter
import json
import os
from pathlib import Path
import re
import subprocess

from byte_study import CASES, MODES, SOURCE, outcome, variants
from k1 import ROOT, require
from lift_libuv import digest, save
from read import invoke

LOCATION = r"\(\(@(\d+), (0x[0-9a-f]+)\)\)"
POINTER = LOCATION + r" \(ptr\(\(@(\d+|empty), (0x[0-9a-f]+)\)\)\)$"
NUMBER = LOCATION + r" \((\d+)\)$"


def address(line, pattern):
    m = re.search(pattern, line)
    require(m is not None, line)
    obj, base, *rest = m.groups()
    return (obj, int(base, 16)), rest


def inspect(text, index, answer):
    """Check the four actions on the slot of the pointer argument, including their addresses."""
    lines = [s for s in text.splitlines() if "({arg0}" in s and s.startswith(("load ", "store "))]
    require(len(lines) == 4, lines)
    start, take, put, end = lines
    require(start.startswith("store ") and end.startswith("load ")
            and all(" (signed int*) " in s for s in (start, end)), lines)
    require(take.startswith("load ") and put.startswith("store ")
            and all(" (unsigned char) " in s for s in (take, put)), lines)
    slot, (owner, original) = address(start, POINTER)
    final, (new_owner, result) = address(end, POINTER)
    src, (before,) = address(take, NUMBER)
    dst, (after,) = address(put, NUMBER)
    require(final == slot and src == dst == (slot[0], slot[1] + index), lines)
    require(original == result and int(before) == int(after) == ((int(original, 16) >> (index * 8)) & 255), lines)
    require(owner.isdigit() and owner != slot[0] and new_owner in (owner, "empty"), lines)
    kept = owner == new_owner
    target = [s for s in text.splitlines() if "({main.value})" in s and s.startswith(("load ", "store "))]
    expected = ["store", "load"] if kept else ["store"]
    require([s.split(" ", 1)[0] for s in target] == expected, target)
    require(all(address(s, NUMBER) == ((owner, int(original, 16)), ["11"]) for s in target), target)
    returned = "function_return probe (11)" in text.splitlines()
    invalid = "undefined behaviour: the operand of the unary '*' operator has an invalid value" in text
    require(kept == returned and invalid != returned and answer == ("11" if returned else "UB043"), lines)
    return dict(slot=hex(slot[1]), index=index, byte=int(before), pointer=original,
                before=owner, after=new_owner, outcome=answer)


# The pretty-printed file omits the C loader's function table. Keep the
# emitted probe intact and give it a direct call with a real argument slot.
MAIN = """proc main (): eff loaded integer :=
  let strong value: pointer = create(Ivalignof('signed int'), 'signed int') in
  store('signed int', value, Specified(11)) ;
  let strong p: pointer = create(Ivalignof('signed int*'), 'signed int*') in
  store('signed int*', p, Specified(value)) ;
  let strong y: loaded integer = pcall(probe, p) in
  kill('signed int*', p) ;
  kill('signed int', value) ;
  pure(y)
"""


def without_wrap(text):
    # On these inputs both arguments are bounded and the second is zero.
    # The sum fits unsigned int. Only omit the wrap step in this diagnostic.
    pattern = r"wrapI_add\('unsigned int', ((?:__conv_int__|conv_int)\('unsigned int', \w+\)), ((?:__conv_int__|conv_int)\('unsigned int', \w+\))\)"
    out, count = re.subn(pattern, r"(\1 + \2)", text)
    require(count == 1, "expected one unsigned addition")
    return out


def interventions(base, case):
    yield "unchanged", base
    if case in ("select", "copy"):
        return
    primitive, library = "__conv_int__(", "conv_int("
    old, new = (primitive, library) if case.endswith("-add") else (library, primitive)
    require(base.count(old) == 2 and new not in base, "expected two operand conversions")
    altered = base.replace(old, new)
    yield "convert", altered
    if case == "unsigned-add":
        yield "sum", without_wrap(base)
        yield "both", without_wrap(altered)


def core_runs(folder, cerb, expected):
    """Run the emitted procedure in isolation, then flip one choice at a time."""
    folder.mkdir()
    matrix = {}
    for key, args in variants():
        case = key[:-2]
        text = invoke([cerb, "--std=c11", "--batch", "--pp=core", "-DCLIENT", *args, SOURCE]).decode()
        (folder / f"{key}.printed.core").write_text(text)
        require(text.startswith("proc probe (") and text.count("proc main (") == 1, "unexpected Core")
        base = text.partition("proc main (")[0] + MAIN
        cases = matrix[key] = {}
        for change, src in interventions(base, case):
            stem = f"{key}-{change}"
            path = folder / (stem + ".core")
            path.write_text(src)
            entry = cases[change] = dict(core=digest(path))
            for mode in ("default", "PNVI_ae_udi"):
                cmd = [cerb, "--std=c11", "--batch", "--typecheck-core", "--exec", "--mode=exhaustive",
                       *MODES[mode], path]
                got = outcome(cmd, folder / f"{stem}-{mode}.txt")
                if change == "unchanged":
                    require(got == expected[key][mode], f"{key} {mode} differs in the direct caller")
                entry[mode] = got
        if key.endswith("-7"):
            for change in cases:
                outcomes = [matrix[f"{case}-{i}"][change] for i in range(8)]
                print(case, change, Counter((r["default"], r["PNVI_ae_udi"]) for r in outcomes), flush=True)
    return matrix


def run(study, dest, core):
    path = study / "study.json"
    stamp = digest(path)
    data = json.loads(path.read_bytes())
    require(data["status"] == "collected" and data["source"] == digest(SOURCE), "changed source or study")
    expected = data["cerberus"]
    require(set(expected) == {k for k, _ in variants()}, "missing or extra cases")
    dest.mkdir()
    cerb = os.environ.get("CERBERUS", "cerberus")
    rows = {}
    for key, args in variants():
        # Batch/exhaustive suppresses these actions. Take one separate single execution.
        cmd = [cerb, "--std=c11", "--exec", "--mode=random", "--trace", "-DCLIENT", *args, SOURCE]
        trial = subprocess.run(cmd, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=90)
        trace = dest / (key + ".txt")
        trace.write_text(trial.stdout)
        ans = expected[key]["default"]
        # In this mode the interpreter reports an invalid indirection in the text and exits 0.
        require(trial.returncode == (11 if ans == "11" else 0), (key, trial.returncode))
        row = inspect(trial.stdout, int(key[-1]), ans)
        rows[key] = dict(row, trace_sha256=digest(trace))
    result = core_runs(dest / "core", cerb, expected) if core else None
    require(stamp == digest(path) and data["source"] == digest(SOURCE), "input changed")
    for case in CASES:
        group = [rows[f"{case}-{i}"] for i in range(8)]
        print(case, [r["byte"] for r in group], Counter(r["outcome"] for r in group))
    save(dest / "traces.json", dict(study=stamp, source=data["source"], rows=rows, core=result))


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("study", type=Path, help="byte_study.py output made with --cerberus")
    cli.add_argument("--out", type=Path, required=True, help="fresh directory under the checkout")
    cli.add_argument("--core", action="store_true", help="isolate the printed Core procedure and vary conversions")
    args = cli.parse_args()
    dest = args.out.resolve()
    if Path.cwd() != ROOT or dest.exists() or not dest.is_relative_to(ROOT):
        cli.error("run from the checkout root with a fresh output directory")
    try:
        run(args.study, dest, args.core)
    except (KeyError, ValueError, RuntimeError, OSError, subprocess.SubprocessError) as exc:
        cli.error(str(exc))


if __name__ == "__main__":
    main()
