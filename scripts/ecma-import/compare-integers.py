#!/usr/bin/env python3
"""Compare Number predicates and collisions after converting adjacent BigInts."""
from pathlib import Path
import subprocess
import sys

from probe_results import compare
from shell_probes import collect, platform_parser
from shell_tests import GROUPS, run_tests
from integer_probes import INTEGERS, cases, observation, predict


def main():
    parser = platform_parser(__doc__)
    parser.add_argument("--test262", type=Path, help="also run the pinned Test262 scripts in the selected shells")
    parser.add_argument("--replay", action="store_true", help="also replay the observations in both Rust kernels")
    args = parser.parse_args()
    engines = args.engine or ([] if args.chromium or args.firefox else ["node"])
    if args.test262 and not engines:
        parser.error("--test262 needs a script shell via --engine")
    inputs = list(cases())
    results = collect(args, "integer", inputs, observation)
    failures = compare(INTEGERS, inputs, results, args.replay, predict=predict)
    if args.test262:
        for engine in dict.fromkeys(engines):
            failures += run_tests(engine, args.test262, GROUPS["number-predicates"])
    if failures:
        sys.exit("Engine disagreements or Test262 failures above.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, TypeError, KeyError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
