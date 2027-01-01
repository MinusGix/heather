#!/usr/bin/env python3
"""Check literal values, early errors and Test262 comparisons against the reader."""
from pathlib import Path
import subprocess
import sys

from literal_probes import PROBE
from literal_test262 import cases
from probe_results import compare
from shell_probes import collect, platform_parser
from shell_tests import GROUPS, run_tests


def main():
    parser = platform_parser(__doc__)
    parser.add_argument("--replay", action="store_true", help="replay the proofs in both Rust kernels")
    parser.add_argument("--test262", type=Path, help="also project the pinned literal tests and run their scripts")
    args = parser.parse_args()
    engines = list(dict.fromkeys(args.engine or ([] if args.chromium or args.firefox else ["node"])))
    if args.test262 and not engines:
        parser.error("running Test262 requires a script shell, supply --engine")
    answers = cases(args.test262)
    if args.test262:
        origins = [x for c in answers for x in c.origins if x != "boundary"]
        modes = {x.rsplit("/", 1)[0] for x in origins}
        print(f"Projected {len(origins)} expectations from {len(modes)} Test262 runs.", flush=True)
    inputs = list(answers)
    raw = collect(args, PROBE.prefix, inputs, lambda row: row)
    observations = {name: [case.proposal(row) for case, row in zip(inputs, rows, strict=True)]
                    for name, rows in raw.items()}
    failures = compare(PROBE, inputs, observations, args.replay, predict=answers.__getitem__)
    if args.test262:
        for engine in engines:
            failures += run_tests(engine, args.test262, GROUPS["literals"])
    if failures:
        sys.exit("Engine differences or Test262 failures above.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, TypeError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
