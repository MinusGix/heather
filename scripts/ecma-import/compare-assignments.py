#!/usr/bin/env python3
"""Compare real property assignments, including throws and final descriptors, to Heather."""
import argparse
from pathlib import Path
import subprocess
import sys

from assignment_probes import ASSIGNMENTS, cases, observe
from probe_results import compare
from shell_tests import ANNEX, LOGICAL, SIMPLE, run_tests
from source import TARGET


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--engine", action="append", help="script shell (default node), may be repeated")
    parser.add_argument("--test262", type=Path, help="also run the pinned logical and simple assignment tests")
    parser.add_argument("--annex-b", action="store_true", help="add Test262 web cases (requires createIsHTMLDDA)")
    parser.add_argument("--replay", action="store_true", help="also replay the accepted equations in both Rust kernels")
    args = parser.parse_args()
    if args.annex_b and not args.test262:
        parser.error("--annex-b requires --test262")
    TARGET.mkdir(parents=True, exist_ok=True)
    engines = list(dict.fromkeys(args.engine or ["node"]))
    inputs = list(cases())
    answers = {engine: observe(engine, inputs) for engine in engines}
    failures = compare(ASSIGNMENTS, inputs, answers, args.replay)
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
