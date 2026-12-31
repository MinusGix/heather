#!/usr/bin/env python3
"""Check the buffer-backed TypedArray constructor, its callbacks and the resulting views."""
import subprocess
import sys

from shell_probes import collect, platform_parser
from typed_create_probes import answer, cases, check


def main():
    parser = platform_parser(__doc__)
    parser.add_argument("--replay", action="store_true", help="replay the constructor proofs in both Rust kernels")
    args = parser.parse_args()
    inputs = list(cases())
    samples = collect(args, "typedcreate", inputs, answer)
    for engine, (verified, missing) in check(inputs, samples, args.replay).items():
        print(f"{engine}: {verified}/{len(inputs)} constructors checked, missing {missing}")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
