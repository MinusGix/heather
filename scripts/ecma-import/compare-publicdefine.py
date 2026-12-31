#!/usr/bin/env python3
"""Check property descriptor reads, exceptions, and the resulting own property."""
import subprocess
import sys

from shell_probes import collect, platform_parser
from probe_results import compare
from public_define_probes import PAIR, answer, cases, check, pair_result, pairs, predict_pair


def main():
    parser = platform_parser(__doc__)
    parser.add_argument("--replay", action="store_true", help="replay agreements and differences in both Rust kernels")
    parser.add_argument("--pair-only", action="store_true", help="run just the eight ordinary two-getter examples")
    args = parser.parse_args()
    ordinary = pairs()
    samples = collect(args, PAIR.prefix, ordinary, pair_result)
    failures = compare(PAIR, ordinary, samples, args.replay, predict=predict_pair)
    if not args.pair_only:
        inputs = cases()
        samples = collect(args, "publicdefine", inputs, answer)
        failures += check(inputs, samples, args.replay)
    if failures:
        sys.exit("Engine disagreements above.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
