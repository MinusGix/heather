#!/usr/bin/env python3
"""Compare the single-agent two-buffer example under two readings of memory range."""
import subprocess
import sys

from memory_probes import Store, answer, check
from shell_probes import collect, platform_parser


def main():
    parser = platform_parser(__doc__)
    parser.add_argument("--replay", action="store_true", help="replay the verdicts in both Rust kernels")
    args = parser.parse_args()
    inputs = list(map(Store, range(256)))
    samples = collect(args, "memory", inputs, answer)
    counts = check(inputs, samples, args.replay)
    for engine, (offset, local) in counts.items():
        print(f"{engine}: permitted by integer offsets {offset}/256, by block and offset {local}/256")
        for x, (y, z) in enumerate(samples[engine]):
            if y != 0 or z != x:
                print(f"  write B[0] = {x}, read A[0] = {y}, read B[0] = {z}")
    if any(local != len(inputs) for _, local in counts.values()):
        sys.exit("a read disagreed with the block-aware rule")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
