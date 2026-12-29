#!/usr/bin/env python3
"""Compare real property assignments, including throws and final descriptors, to Heather."""
import argparse
from collections import defaultdict
from pathlib import Path
import subprocess
import sys

from assignment_probes import OUT, cases, check, classify, equations, observe
from shell_tests import ANNEX, LOGICAL, SIMPLE, run_tests
from source import ROOT, TARGET


def compare(engines, replay):
    inputs = list(cases())
    results = defaultdict(list)
    for engine in engines:
        for row in zip(inputs, observe(engine, inputs), strict=True):
            results[row].append(engine)
    print(f"Checking {len(results)} distinct observations for {len(inputs)} assignments per engine.", flush=True)
    rejected = classify(results)
    for engine in engines:
        misses = [row for row, group in results.items() if engine in group and row in rejected]
        print(f"{engine}: {len(inputs) - len(misses)}/{len(inputs)} assignments agree", flush=True)
        for case, actual in misses:
            print(f"  FAIL {case}: {actual}")
    equations(OUT / "assignment-disagreements.hthr", [r for r in results if r in rejected])
    agreed = [r for r in results if r not in rejected]
    path = OUT / "assignments.hthr"
    equations(path, agreed)
    if agreed:
        wire = OUT / "assignments.k1"
        run = check(path, wire if replay else None)
        if run.returncode:
            raise ValueError(run.stdout[:1600])
        print(f"Heather accepted {len(agreed)} equations in {path}.", flush=True)
        if replay:
            for options in (["--arena"], []):
                subprocess.run(["scripts/capped", TARGET / "release/heather", "replay", "--json", *options, wire],
                               cwd=ROOT, check=True)
    return len(rejected)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--engine", action="append", help="script shell (default node), may be repeated")
    parser.add_argument("--test262", type=Path, help="also run the pinned logical and simple assignment tests")
    parser.add_argument("--annex-b", action="store_true", help="add Test262 web cases (requires createIsHTMLDDA)")
    parser.add_argument("--replay", action="store_true", help="also replay the accepted equations in both Rust kernels")
    args = parser.parse_args()
    if args.annex_b and not args.test262:
        parser.error("--annex-b requires --test262")
    OUT.mkdir(parents=True, exist_ok=True)
    engines = list(dict.fromkeys(args.engine or ["node"]))
    failures = compare(engines, args.replay)
    if args.test262:
        for engine in engines:
            groups = (LOGICAL, SIMPLE, ANNEX) if args.annex_b else (LOGICAL, SIMPLE)
            failures += run_tests(engine, args.test262, groups)
    if failures:
        sys.exit("Engine disagreements or Test262 failures above.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, TypeError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
