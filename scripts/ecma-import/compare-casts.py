#!/usr/bin/env python3
"""Compare direct and two-step rounding around every binary16 midpoint, for both signs."""
import subprocess
import sys

import cast_examples
from cast_probes import OFFSETS, blocks, check, observation
from shell_probes import collect, platform_parser


def main():
    parser = platform_parser(__doc__)
    parser.add_argument("--search", action="store_true",
                        help="also locate both crossings by binary search at each signed gap")
    args = parser.parse_args()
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
    if args.search:
        searched = collect(args, "castsearch", samples, cast_examples.observation)
        if searched.keys() != answers.keys():
            raise ValueError("different engines during search")
        for name, values in searched.items():
            supported = answers[name][0][0]
            failures, count, examples = cast_examples.check_search(samples, values, supported)
            if supported:
                print(f"{name} located {len(samples) * 2048} crossings, "
                      f"total distance {count}, {failures} mismatched pairs")
            for sign, gap, want, got in examples:
                print(f"  sign {sign}, gap {gap}, expected {want}, got {got}")
            bad += failures
    if bad:
        sys.exit("Unexpected rounding decisions.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
