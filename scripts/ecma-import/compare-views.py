#!/usr/bin/env python3
"""Compare the 2026 and draft DataView getter behavior on the same receivers."""
import subprocess
import sys

from shell_probes import collect, platform_parser
from view_probes import answer, cases, check


def main():
    parser = platform_parser(__doc__)
    parser.add_argument("--replay", action="store_true", help="replay the getter proofs in both Rust kernels")
    args = parser.parse_args()
    inputs = list(cases())
    samples = collect(args, "views", inputs, answer)
    print(f"{len(inputs)} fixtures. A missing feature is excluded from all three agreement counts.")
    for engine, (common, release, draft, skipped) in check(inputs, samples, args.replay).items():
        print(f"{engine}: both {common}, only 2026 {release}, only draft {draft}, missing {skipped}")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
