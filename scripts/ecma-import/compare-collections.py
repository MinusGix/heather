#!/usr/bin/env python3
"""Compare intrinsic outcomes, callback effects and ordered Map and Set entries."""
from pathlib import Path
import subprocess
import sys

from collection_probes import BASE, UPSERT, cases, observation, upserts
from probe_results import compare
from visit_probes import VISITS, cases as iterations, returned
from shell_probes import collect, platform_parser
from shell_tests import GROUPS, run_tests


def main():
    parser = platform_parser(__doc__)
    selection = parser.add_mutually_exclusive_group()
    selection.add_argument("--for-each", action="store_true", help="select live Map and Set iteration")
    selection.add_argument("--upsert", action="store_true", help="select the two ES2026 insertion methods")
    parser.add_argument("--test262", type=Path, help="also run the pinned Test262 scripts in the selected shells")
    parser.add_argument("--replay", action="store_true", help="also replay the observations in both Rust kernels")
    args = parser.parse_args()
    engines = args.engine or ([] if args.chromium or args.firefox else ["node"])
    if args.test262 and not engines:
        parser.error("--test262 needs a script shell via --engine")
    probe, samples, group = (UPSERT, upserts, "upsert") if args.upsert else (BASE, cases, "collections")
    if args.for_each:
        probe, samples, group = VISITS, iterations, "forEach"
    inputs = list(samples())
    results = collect(args, "collection", inputs, returned if args.for_each else observation)
    failures = compare(probe, inputs, results, args.replay)
    if args.test262:
        for engine in dict.fromkeys(engines):
            failures += run_tests(engine, args.test262, GROUPS[group])
    if failures:
        sys.exit("Engine disagreements or Test262 failures above.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, TypeError, KeyError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
