#!/usr/bin/env python3
"""Check IDBVersionChangeEvent construction in disconnected events. No database is opened."""
import argparse
from pathlib import Path
import subprocess
import sys

from probe_results import compare
from shell_probes import collect
from version_probes import (CASES, FLAGS, HOOKS, NUMERIC, Flags, Hook, flags_output, numeric_output,
                            pair, predict_numeric, predict_trace, trace_output, versions)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--chromium", type=Path, help="Chromium executable")
    parser.add_argument("--firefox", type=Path, help="Firefox executable")
    parser.add_argument("--replay", action="store_true", help="also replay the observations in both Rust kernels")
    args = parser.parse_args()
    if not (args.chromium or args.firefox):
        parser.error("supply --chromium or --firefox")
    args.engine = []
    flags = [Flags(i) for i in range(8)]
    hooks = [Hook(k) for k in CASES]
    numbers = list(versions())
    answers = collect(args, "webint", flags + hooks + numbers, lambda row: row)
    observed_flags, observed_hooks, observed_numbers = {}, {}, {}
    controls = 0
    for engine, rows in answers.items():
        f, h = len(flags), len(flags) + len(hooks)
        comparisons = [flags_output(row) for row in rows[:f]]
        missed = sum(case.values() != plain for case, (plain, _) in zip(flags, comparisons, strict=True))
        controls += missed
        composed = sum(case.values()[2] != event[2] for case, (_, event) in zip(flags, comparisons, strict=True))
        print(f"{engine}: ordinary Event preserved all flags on {f - missed}/{f} inputs. "
              f"IDBVersionChangeEvent.composed differed on {composed}/{f} inputs (unscored).", flush=True)
        observed_flags[engine] = [pair(event) for _, event in comparisons]
        observed_hooks[engine] = [trace_output(row) for row in rows[f:h]]
        observed_numbers[engine] = [numeric_output(c, row) for c, row in zip(numbers, rows[h:], strict=True)]

    print("Inherited bubbles and cancelable")
    failures = compare(FLAGS, flags, observed_flags, args.replay, lambda case: pair(case.values()))
    print("Getter and conversion order")
    failures += compare(HOOKS, hooks, observed_hooks, args.replay, predict_trace)
    print("Both versions after each of two constructions")
    failures += compare(NUMERIC, numbers, observed_numbers, args.replay, predict_numeric)
    if failures or controls:
        sys.exit(f"{failures} distinct model disagreements and {controls} ordinary Event control mismatches.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, TypeError, KeyError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
