#!/usr/bin/env python3
"""Check repeated Object.defineProperties calls with the target as their own source."""
import subprocess
import sys

from shell_probes import collect, platform_parser
from selfdefine_probes import PROBE, cases, check


def main():
    parser = platform_parser(__doc__)
    parser.add_argument("--replay", action="store_true", help="replay the proof bundle in both Rust kernels")
    args = parser.parse_args()
    inputs = cases()
    samples = collect(args, PROBE.prefix, inputs, lambda row: row)
    if check(inputs, samples, args.replay):
        sys.exit("Engine disagreements above.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
