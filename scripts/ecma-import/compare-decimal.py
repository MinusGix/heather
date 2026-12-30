#!/usr/bin/env python3
"""Check the first 21-digit binary64 interval against the allowed decimal choices."""
from pathlib import Path
import subprocess
import sys

from decimal_probes import DECIMAL, cases, check, observation
from shell_probes import collect, platform_parser
from shell_tests import GROUPS, run_tests


def main():
    parser = platform_parser(__doc__)
    parser.add_argument("--test262", type=Path, help="also run Number and BigInt scripts in the selected shells")
    parser.add_argument("--replay", action="store_true", help="also replay the observations in both Rust kernels")
    args = parser.parse_args()
    engines = args.engine or ([] if args.chromium or args.firefox else ["node"])
    if args.test262 and not engines:
        parser.error("--test262 needs a script shell via --engine")
    blocks = list(cases())
    answers = collect(args, DECIMAL.prefix, blocks, observation)
    check(blocks, answers, args.replay)
    if args.test262:
        failures = sum(run_tests(engine, args.test262, GROUPS["decimal-integers"])
                       for engine in dict.fromkeys(engines))
        if failures:
            sys.exit("Test262 failures above.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, TypeError, KeyError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
