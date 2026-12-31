#!/usr/bin/env python3
"""Check the order of function properties after reads and changes to enumerability."""
import subprocess
import sys

from shell_probes import collect, platform_parser
from enumeration_probes import PROBE, cases, check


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
