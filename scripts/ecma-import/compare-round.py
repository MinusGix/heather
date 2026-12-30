#!/usr/bin/env python3
"""Compare binary64 results against both permitted roundings. Always replay in the arena kernel."""
import subprocess
import sys

from shell_probes import collect, platform_parser
from round_probes import compare, decode, suite


def main():
    parser = platform_parser(__doc__)
    args = parser.parse_args()
    spaces, inputs = suite()
    results = collect(args, "round", inputs, decode)
    if compare(inputs, spaces, results):
        sys.exit("No permitted rounding policy explains the failing observations.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, TypeError, KeyError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
