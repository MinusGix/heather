#!/usr/bin/env python3
"""Check module namespace methods before initialization and through four live writes."""
from pathlib import Path
import subprocess
import sys

from module_probes import observe
from namespace_probes import PROBE, cases, decode, predict, summarize, validate
from probe_results import compare
from shell_probes import collect, platform_parser
from shell_tests import GROUPS, run_tests


def main():
    parser = platform_parser(__doc__)
    parser.add_argument("--replay", action="store_true", help="replay equations and differences in both Rust kernels")
    parser.add_argument("--details", action="store_true", help="show every disagreeing case")
    parser.add_argument("--test262", type=Path, help="also run the pinned namespace tests on each script shell")
    args = parser.parse_args()
    engines = list(dict.fromkeys(args.engine or ([] if args.chromium or args.firefox else ["node"])))
    if args.test262 and not engines:
        parser.error("the Test262 modules require a script shell, supply --engine")
    inputs = list(cases())
    results = collect(args, "namespaces", inputs, decode, observe_shell=observe)
    validate(inputs, results)
    failures = compare(PROBE, inputs, results, args.replay, predict=predict,
                       summarize=lambda misses: summarize(misses, args.details))
    if args.test262:
        for engine in engines:
            failures += run_tests(engine, args.test262, GROUPS["namespaces"])
    if failures:
        sys.exit("Engine differences or Test262 failures above.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, TypeError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
