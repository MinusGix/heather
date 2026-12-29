#!/usr/bin/env python3
"""Check private names and class initialization on script shells and optional offline browsers."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

from private_probes import PLATFORM, PRIVATE, browser_cases, cases, observation, prediction
from probe_results import compare
from shell_probes import observe
from shell_tests import GROUPS, run_tests
from source import ROOT, TARGET


def browser(engine, path, rows):
    batch = json.dumps({"privateCases": [case.input() for case in rows]})
    script = Path(__file__).with_name("web-cases.mjs")
    result = subprocess.run(["node", script, engine, path.resolve()], cwd=ROOT, input=batch,
                            check=True, text=True, stdout=subprocess.PIPE, timeout=180)
    data = json.loads(result.stdout)
    if len(data["observations"]) != len(rows):
        raise ValueError("incomplete browser results")
    return data["version"], list(map(observation, data["observations"]))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--engine", action="append", help="script shell, may be repeated (default node if no browsers)")
    parser.add_argument("--chromium", type=Path, help="Chromium executable")
    parser.add_argument("--firefox", type=Path, help="Firefox executable")
    parser.add_argument("--test262", type=Path, help="also run the pinned membership and class element tests on each script shell")
    parser.add_argument("--replay", action="store_true", help="also replay the proofs in both Rust kernels")
    args = parser.parse_args()
    engines = list(dict.fromkeys(args.engine or ([] if args.chromium or args.firefox else ["node"])))
    if args.test262 and not engines:
        parser.error("the Test262 scripts require a script shell, supply --engine")
    TARGET.mkdir(parents=True, exist_ok=True)
    samples = list(cases())
    extra = list(browser_cases())
    observations = {engine: observe(engine, PRIVATE.prefix, samples, observation) for engine in engines}
    platform = {}
    for engine, path in [("chrome", args.chromium), ("firefox", args.firefox)]:
        if path:
            version, answers = browser(engine, path, samples + extra)
            observations[version] = answers[:len(samples)]
            platform[version] = answers[len(samples):]
    failures = compare(PRIVATE, samples, observations, args.replay, prediction)
    if platform:
        failures += compare(PLATFORM, extra, platform, args.replay, prediction)
    if args.test262:
        for engine in engines:
            failures += run_tests(engine, args.test262, GROUPS["private"])
    if failures:
        sys.exit("Engine disagreements or Test262 failures above.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, TypeError, KeyError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
