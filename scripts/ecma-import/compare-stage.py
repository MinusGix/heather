#!/usr/bin/env python3
"""Distinguish the released and proposed rules for adding private elements."""
import argparse
from pathlib import Path
import subprocess
import sys

from shell_probes import browser, observe
from source import TARGET
from stage_probes import STAGES, cases, compare, observation


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--engine", action="append", help="script shell, may be repeated (default node if no browsers)")
    parser.add_argument("--chromium", type=Path, help="Chromium executable")
    parser.add_argument("--firefox", type=Path, help="Firefox executable")
    parser.add_argument("--replay", action="store_true", help="also replay both versions in the Rust kernels")
    args = parser.parse_args()
    TARGET.mkdir(parents=True, exist_ok=True)
    inputs = list(cases())
    engines = args.engine or ([] if args.chromium or args.firefox else ["node"])
    results = {engine: observe(engine, STAGES.prefix, inputs, observation) for engine in dict.fromkeys(engines)}
    for engine, path in [("chrome", args.chromium), ("firefox", args.firefox)]:
        if path:
            version, answers = browser(engine, path, STAGES.prefix, inputs, observation)
            results[version] = answers
    if compare(inputs, results, args.replay):
        sys.exit("The answers above disagree with both models.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, TypeError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
