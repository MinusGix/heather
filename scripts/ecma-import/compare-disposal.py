#!/usr/bin/env python3
"""Check registration, calls, thenable access and nested failures at scope exit."""
from pathlib import Path
import subprocess
import sys

from disposal_probes import PROBE, cases, decode, predict
from probe_results import compare
from shell_probes import collect, platform_parser
from shell_tests import GROUPS, run_tests


def main():
    parser = platform_parser(__doc__)
    parser.add_argument("--replay", action="store_true", help="also replay the proofs in both Rust kernels")
    parser.add_argument("--test262", help="also run pinned resource tests in the requested shells", type=Path)
    args = parser.parse_args()
    shells = args.engine or ([] if args.chromium or args.firefox else ["node"])
    if args.test262 and not shells:
        parser.error("--test262 needs a script shell via --engine")
    inputs = list(cases())
    rows = collect(args, PROBE.prefix, inputs, decode)
    terms = {name: [r.term for r in observations] for name, observations in rows.items()}
    failures = compare(PROBE, inputs, terms, args.replay, predict)
    # Keep diagnostic properties distinct from the properties read by
    # the trial. Count cases with a message on at least one wrapper.
    for name, observations in rows.items():
        wrapped = sum(r.wrapped for r in observations)
        message = sum(r.message for r in observations)
        print(f"{name}: own message in {message}/{wrapped} cases with wrappers (separate observation)")
    if args.test262:
        for engine in dict.fromkeys(shells):
            failures += run_tests(engine, args.test262, GROUPS["disposal"])
    if failures:
        sys.exit("Engine disagreements or Test262 failures above.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, TypeError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
