#!/usr/bin/env python3
"""Compare string iteration, well-formedness and repair on arbitrary UTF-16."""
from pathlib import Path
import subprocess
import sys

from probe_results import compare
from shell_probes import collect, platform_parser
from shell_tests import GROUPS, run_tests
from unicode_probes import STRINGS, WEB, cases, observation, predict


class Sweep:
    def input(self):
        return {"sweep": True}


def counts(answer):
    if type(answer) is not list or any(type(n) is not int for n in answer) or answer != [65536, 1048576]:
        raise ValueError(f"incomplete code point sweep: {answer}")
    return answer


def main():
    parser = platform_parser(__doc__)
    parser.add_argument("--web", action="store_true", help="read USVString via URLSearchParams and compare TextEncoder")
    parser.add_argument("--sweep", action="store_true", help="also check every code unit and every valid surrogate pair")
    parser.add_argument("--test262", type=Path, help="also run the pinned Test262 scripts in the selected shells")
    parser.add_argument("--replay", action="store_true", help="also replay the observations in both Rust kernels")
    args = parser.parse_args()
    engines = args.engine or ([] if args.chromium or args.firefox else ["node"])
    if args.test262 and not engines:
        parser.error("--test262 needs a script shell via --engine")
    if args.sweep:
        for engine, (row,) in collect(args, "unicode", [Sweep()], counts).items():
            print(f"{engine}: {row[0]} single units, {row[1]} surrogate pairs (engine checks)", flush=True)
    inputs = list(cases(args.web))
    results = collect(args, "unicode", inputs, observation)
    failures = compare(WEB if args.web else STRINGS, inputs, results, args.replay, predict=predict)
    if args.test262:
        for engine in dict.fromkeys(engines):
            failures += run_tests(engine, args.test262, GROUPS["strings"] + GROUPS["codePoints"])
    if failures:
        sys.exit("Engine disagreements or Test262 failures above.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, TypeError, KeyError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
