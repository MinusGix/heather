#!/usr/bin/env python3
"""Compare function parameter early errors and own length descriptors."""
import subprocess
import sys

from shell_probes import collect, platform_parser
from parameter_probes import EDITIONS, PROBE, cases, check


def main():
    parser = platform_parser(__doc__)
    parser.add_argument("--replay", action="store_true", help="replay the proof bundle in both Rust kernels")
    parser.add_argument("--edition", choices=("published", "proposed"), help="compare just one rule (default both)")
    parser.add_argument("--diff", action="store_true", help="print every disagreement")
    args = parser.parse_args()
    inputs = cases()
    samples = collect(args, PROBE.prefix, inputs, lambda row: row)
    editions = (args.edition.title(),) if args.edition else EDITIONS
    if check(inputs, samples, args.replay, detail=args.diff, editions=editions):
        sys.exit("Engine disagreements above.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
