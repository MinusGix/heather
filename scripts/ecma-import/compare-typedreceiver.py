#!/usr/bin/env python3
"""Test invalid TypedArray assignments with a distinct receiver and prove each difference."""
import subprocess
import sys

from probe_results import compare
from shell_probes import collect, platform_parser
from typed_receiver_probes import PROBE, answer, cases, predict


def main():
    parser = platform_parser(__doc__)
    parser.add_argument("--replay", action="store_true", help="replay agreements and differences in both Rust kernels")
    args = parser.parse_args()
    inputs = cases()
    samples = collect(args, "typedreceiver", inputs, answer)
    if compare(PROBE, inputs, samples, args.replay, predict=predict):
        sys.exit("Engine disagreements above.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
