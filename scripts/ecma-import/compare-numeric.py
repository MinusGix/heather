#!/usr/bin/env python3
"""Check numeric recognition and exact integer conversion in scripts and browsers."""
import subprocess
import sys

from shell_probes import collect, platform_parser
from numeric_probes import NUMERIC, Sweep, check, corpus


def main():
    parser = platform_parser(__doc__)
    parser.add_argument("--replay", action="store_true", help="also replay all proofs in the Rust kernels")
    args = parser.parse_args()
    spaces, cases = corpus()
    inputs = [Sweep(), *cases]
    results = collect(args, NUMERIC.prefix, inputs, lambda row: row)
    if check(cases, spaces, results, args.replay):
        sys.exit("The answers above disagree with the grammar or integer value.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, TypeError, KeyError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
