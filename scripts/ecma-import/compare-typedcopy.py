#!/usr/bin/env python3
"""Check two identical descriptors with opposite deletion outcomes on one TypedArray."""
import subprocess
import sys

from shell_probes import collect, platform_parser
from typed_copy_probes import answer, cases, check


def main():
    parser = platform_parser(__doc__)
    parser.add_argument("--replay", action="store_true", help="replay agreements and differences in both Rust kernels")
    args = parser.parse_args()
    inputs = cases()
    samples = collect(args, "typedcopy", inputs, answer)
    if check(inputs, samples, args.replay):
        sys.exit("Engine disagreements above.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
