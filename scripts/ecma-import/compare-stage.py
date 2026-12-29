#!/usr/bin/env python3
"""Distinguish the released and proposed rules for adding private elements."""
import subprocess
import sys

from shell_probes import collect, platform_parser
from stage_probes import STAGES, cases, compare, observation


def main():
    parser = platform_parser(__doc__)
    parser.add_argument("--replay", action="store_true", help="also replay both versions in the Rust kernels")
    args = parser.parse_args()
    inputs = list(cases())
    results = collect(args, STAGES.prefix, inputs, observation)
    if compare(inputs, results, args.replay):
        sys.exit("The answers above disagree with both models.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, TypeError, KeyError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
