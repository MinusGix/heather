#!/usr/bin/env python3
"""Check numeric recognition and exact integer conversion in scripts and browsers."""
import argparse
from pathlib import Path
import subprocess
import sys

from shell_probes import browser, observe
from source import TARGET
from numeric_probes import NUMERIC, Sweep, check, corpus


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--engine", action="append", help="script shell, may be repeated (default node if no browsers)")
    parser.add_argument("--chromium", type=Path, help="Chromium executable")
    parser.add_argument("--firefox", type=Path, help="Firefox executable")
    parser.add_argument("--replay", action="store_true", help="also replay all proofs in the Rust kernels")
    args = parser.parse_args()
    TARGET.mkdir(parents=True, exist_ok=True)
    spaces, cases = corpus()
    inputs = [Sweep(), *cases]
    engines = args.engine or ([] if args.chromium or args.firefox else ["node"])
    results = {engine: observe(engine, NUMERIC.prefix, inputs, lambda row: row) for engine in dict.fromkeys(engines)}
    for engine, path in [("chrome", args.chromium), ("firefox", args.firefox)]:
        if path:
            version, answers = browser(engine, path, NUMERIC.prefix, inputs, lambda row: row)
            results[version] = answers
    if check(cases, spaces, results, args.replay):
        sys.exit("The answers above disagree with the grammar or integer value.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, TypeError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
