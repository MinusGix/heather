#!/usr/bin/env python3
"""Check document.all in one or both local headless browsers."""
import argparse
from pathlib import Path
import subprocess
import sys

from probe_results import compare
from web_probes import FACTS, WEB, Fact, annex_b, assignments, observe


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--chromium", type=Path, help="Chromium executable")
    parser.add_argument("--firefox", type=Path, help="Firefox executable")
    parser.add_argument("--test262", type=Path, help="also run pinned Annex B scripts with the real document.all")
    parser.add_argument("--replay", action="store_true", help="replay the accepted equations in both Rust kernels")
    args = parser.parse_args()
    if not (args.chromium or args.firefox):
        parser.error("provide at least one browser executable")
    tests = annex_b(args.test262) if args.test262 else {}
    cases = assignments()
    answers = {}
    failures = 0
    for engine, path in [("chrome", args.chromium), ("firefox", args.firefox)]:
        if path:
            version, observed, errors = observe(engine, path, cases, tests)
            answers[version] = observed
            failures += errors
    failures += compare(WEB, [Fact(k) for k in FACTS] + cases, answers, args.replay)
    if failures:
        sys.exit("Browser disagreements or Test262 failures above.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, TypeError, KeyError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
