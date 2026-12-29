"""Propose one theorem per distinct observation. Retain the failed proposals."""
from collections import defaultdict
from dataclasses import dataclass
import os
import re
import subprocess

from source import DIRECTORY, ROOT, TARGET

OUT = TARGET / "ecma"


@dataclass(frozen=True)
class Probe:
    name: str
    prefix: str
    module: str
    namespace: str
    parameters: str = ""


def bit(b):
    if type(b) is not bool:
        raise ValueError("expected a Boolean")
    return "true" if b else "false"


def equations(probe, path, rows):
    lines = [f"import {probe.module};", "", f"namespace {probe.namespace} {{"]
    positions = {}
    for number, (case, actual) in enumerate(rows, 1):
        lines.append(f"    // {case}")
        lines.append(f"    theorem observation_{number}{probe.parameters}: {case.term()} =")
        lines.append(f"        {actual}")
        lines.append("    { Refl() }")
        positions[len(lines)] = (case, actual)
    path.write_text("\n".join(lines + ["}", ""]), encoding="utf-8")
    return positions


def check(path, wire=None):
    cmd = ["scripts/capped", TARGET / "release/heather", "check", "--cache", TARGET / "k1-cache",
           "--root", DIRECTORY, path]
    if wire:
        cmd += ["--wire-out", wire]
    return subprocess.run(cmd, cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)


def classify(probe, rows, directory=OUT):
    """Each distinct answer is proposed once. Never choose a winner by
    voting. Only a failed Refl at the generated proof is a disagreement."""
    rejected = set()
    # Heather reports up to 100 errors. Retry any residual batch instead
    # of assuming that all the unreported observations were accepted.
    remaining = list(rows)
    file = directory / f"{probe.prefix}-candidates.hthr"
    while remaining:
        positions = equations(probe, file, remaining)
        run = check(file)
        if run.returncode == 0:
            break
        failures = set()
        for line in run.stdout.splitlines():
            if ": error:" not in line:
                continue
            match = re.fullmatch(r"(.+):(\d+):\d+: error: `Refl\(\)` proves an equality only.*", line)
            if not match or (ROOT / match[1]).resolve() != file or int(match[2]) not in positions:
                raise ValueError(run.stdout[:1600])
            failures.add(positions[int(match[2])])
        if not failures:
            raise ValueError(run.stdout[:1600])
        rejected.update(failures)
        remaining = [row for row in remaining if row not in failures]
        file = directory / f"{probe.prefix}-recheck.hthr"
    return rejected


def compare(probe, inputs, observations, replay):
    """Match an independently collected sequence to the same ordered inputs in each engine."""
    OUT.mkdir(parents=True, exist_ok=True)
    results = defaultdict(list)
    for engine, answers in observations.items():
        for row in zip(inputs, answers, strict=True):
            results[row].append(engine)
    print(f"Checking {len(results)} distinct observations for {len(inputs)} inputs per engine.", flush=True)
    rejected = classify(probe, results)
    for engine in observations:
        misses = [row for row, group in results.items() if engine in group and row in rejected]
        print(f"{engine}: {len(inputs) - len(misses)}/{len(inputs)} observations agree", flush=True)
        for case, actual in misses:
            print(f"  FAIL {case}: {actual}")
    equations(probe, OUT / f"{probe.prefix}-disagreements.hthr", [r for r in results if r in rejected])
    agreed = [r for r in results if r not in rejected]
    path = OUT / f"{probe.name}.hthr"
    equations(probe, path, agreed)
    if agreed:
        wire = OUT / f"{probe.name}.k1"
        run = check(path, wire if replay else None)
        if run.returncode:
            raise ValueError(run.stdout[:1600])
        print(f"Heather accepted {len(agreed)} equations in {path}.", flush=True)
        if replay:
            # The reference replay checks hundreds of independent proofs in parallel.
            # Budget the whole process, leaving the kernel's per-proof fuel unchanged.
            env = os.environ.copy()
            env.setdefault("CPU_SECONDS", "600")
            for options in (["--arena"], []):
                subprocess.run(["scripts/capped", TARGET / "release/heather", "replay", "--json", *options, wire],
                               cwd=ROOT, check=True, env=env)
    return len(rejected)
