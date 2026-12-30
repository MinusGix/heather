#!/usr/bin/env python3
"""Compare TypedArray assignments and unaligned DataView accesses in both byte orders."""
import subprocess
import sys

import endian_probes
from element_probes import CLOSER, ROWS, TARGET_TEXT, Case, cases, disagreements, observation
from shell_probes import collect, platform_parser


def main():
    parser = platform_parser(__doc__)
    parser.add_argument("--byte-orders", action="store_true",
                        help="also read every 16-bit pattern in both byte orders with DataView")
    parser.add_argument("--wide", action="store_true",
                        help="check all predicted Float32 matches and a sample of Float64 matches")
    args = parser.parse_args()
    samples = cases()
    results = collect(args, "element", samples, observation)
    failed = False
    for engine, answers in results.items():
        half, errors = disagreements(samples, answers)
        count = len(ROWS) if half else len(ROWS) - 1
        note = "" if half else " (Float16Array unavailable)"
        print(f"{engine} checked {len(samples)} strings × {count} constructors{note}, {len(errors)} mismatches")
        for text in (TARGET_TEXT, CLOSER):
            rows = answers[samples.index(Case(text))]
            classes = len({row[2] for row in rows if row is not None})
            print(f"  {text!r} produced {classes} distinct readings")
        for text, name, expected, actual in errors[:6]:
            print(f"  {text!r} {name} expected {expected!r}, got {actual!r}")
        failed |= bool(errors)
    if args.byte_orders:
        words = endian_probes.blocks()
        more = collect(args, "endian", words, endian_probes.observation)
        if more.keys() != results.keys():
            raise ValueError("different engines in byte-order check")
        for engine, observations in more.items():
            differences, common, half = endian_probes.check(words, observations)
            suffix = (f"{half[0]} extra Float16 matches, {half[1]} distinct NaN writes"
                      if half is not None else "DataView Float16 unavailable")
            print(f"{engine} read 65536 words, {common} integer matches, {suffix}, "
                  f"{differences} mismatched groups")
            failed |= bool(differences)
    if args.wide:
        samples = endian_probes.wide_blocks()
        wide = collect(args, "wideorder", samples, endian_probes.wide_observation)
        if wide.keys() != results.keys():
            raise ValueError("different engines in wide check")
        for engine, rows in wide.items():
            for bits in (32, 64):
                group = [(b, r) for b, r in zip(samples, rows, strict=True) if b.bits == bits]
                failures = sum(r != b.expected() for b, r in group)
                same, different, pal, nans = map(sum, zip(*(r for _, r in group), strict=True))
                print(f"{engine} Float{bits} checked {same} matches ({pal} palindromes, "
                      f"{nans} NaNs), {different} controls, {failures} mismatched blocks")
                failed |= bool(failures)
    if failed:
        sys.exit("Some observations differed. Inspect each lane and byte order above.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, TypeError, KeyError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
