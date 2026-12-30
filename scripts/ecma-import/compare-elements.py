#!/usr/bin/env python3
"""Compare TypedArray assignments and unaligned DataView accesses in both byte orders."""
import subprocess
import sys

from element_probes import CLOSER, ROWS, TARGET_TEXT, Case, cases, disagreements, observation
from shell_probes import collect, platform_parser


def main():
    args = platform_parser(__doc__).parse_args()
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
    if failed:
        sys.exit("Some observations differed. Inspect each lane and byte order above.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, TypeError, KeyError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
