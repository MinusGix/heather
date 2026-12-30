#!/usr/bin/env python3
"""Check TypedArray and buffer getters on fixed, resized, detached and shared buffers."""
import subprocess
import sys

from shell_probes import collect, platform_parser
from typed_view_probes import answer, cases, check


def main():
    parser = platform_parser(__doc__)
    parser.add_argument("--replay", action="store_true", help="replay the getter proofs in both Rust kernels")
    args = parser.parse_args()
    inputs = list(cases())
    samples = collect(args, "views", inputs, answer)
    for engine, (verified, missing) in check(inputs, samples, args.replay).items():
        print(f"{engine}: {verified}/{len(inputs)} snapshots checked, missing {missing}")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
