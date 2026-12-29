#!/usr/bin/env python3
"""Compare TextEncoder bytes and encodeInto writes at every buffer size around short strings."""
import subprocess
import sys

from encoding_probes import ENCODER, cases, observation, predict
from probe_results import compare
from shell_probes import collect, platform_parser


def main():
    parser = platform_parser(__doc__)
    parser.add_argument("--replay", action="store_true", help="also replay the observations in both Rust kernels")
    args = parser.parse_args()
    inputs = list(cases())
    answers = collect(args, "encoding", inputs, observation)
    if compare(ENCODER, inputs, answers, args.replay, predict=predict):
        sys.exit("Engine disagreements above.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, TypeError, KeyError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
