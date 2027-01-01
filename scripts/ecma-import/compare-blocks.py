#!/usr/bin/env python3
"""Compare declaration hoisting and function properties across read orders."""
from pathlib import Path
import subprocess
import sys

from block_cases import cases
from block_probes import BLOCK, prediction, readings, summarize
from probe_results import compare
from shell_probes import platform_parser
from shell_tests import GROUPS, run_tests


def main():
    parser = platform_parser(__doc__)
    parser.add_argument("--replay", action="store_true", help="check the equations in both Rust kernels")
    parser.add_argument("--details", action="store_true", help="show each disagreeing case in full")
    parser.add_argument("--test262", type=Path, help="also run the pinned tests on each script shell")
    args = parser.parse_args()
    engines = list(dict.fromkeys(args.engine or ([] if args.chromium or args.firefox else ["node"])))
    if args.test262 and not engines:
        parser.error("the Test262 scripts require a script shell, supply --engine")
    inputs = list(cases())
    samples = readings(args, inputs)
    failures = compare(BLOCK, inputs, samples, args.replay, prediction,
                       summarize=None if args.details else summarize)
    if args.test262:
        for engine in engines:
            failures += run_tests(engine, args.test262, GROUPS["block"])
    if failures:
        sys.exit("Engine disagreements or Test262 failures above.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, TypeError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
