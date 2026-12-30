#!/usr/bin/env python3
"""Compare direct and two-step rounding around every binary16 midpoint, for both signs."""
import subprocess
import sys

from cast_probes import OFFSETS, blocks, check, observation
from shell_probes import collect, platform_parser


def main():
    args = platform_parser(__doc__).parse_args()
    samples = blocks()
    answers = collect(args, "cast", samples, observation)
    bad = 0
    for name, values in answers.items():
        failures, changes, examples = check(samples, values)
        half, array = values[0][:2]
        result = f"{changes} changed after Math.fround" if half else "Math.f16round unavailable"
        lane = " with Float16Array" if half and array else ""
        print(f"{name} checked {len(samples) * 1024 * len(OFFSETS)} inputs{lane}, {result}, {failures} mismatches")
        for sign, gap, offset, expected, got in examples:
            print(f"  sign {sign}, gap {gap}, offset {offset}, expected {expected}, got {got}")
        bad += failures
    if bad:
        sys.exit("Unexpected rounding decisions.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
