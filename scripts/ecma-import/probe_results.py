"""Check observations against the model. Keep disagreeing proposals for inspection."""
from collections import defaultdict
from collections.abc import Callable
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
    certificate: Callable | None = None
    counterproposal: Callable | None = None
    prelude: Callable | None = None
    difference: Callable | None = None
    # Supply arguments (such as a heap invariant) that rewriting can't infer from the result.
    observation_args: str = ""


def bit(b):
    if type(b) is not bool:
        raise ValueError("expected a Boolean")
    return "true" if b else "false"


def equations(probe, path, rows, differences=()):
    lines = [f"import {probe.module};", "", f"namespace {probe.namespace} {{"]
    if probe.prelude:
        rows = list(rows)
        lines.extend(probe.prelude([case for case, _ in rows]))
    positions = {}
    agreed = {}
    for number, (case, actual) in enumerate(rows, 1):
        agreed[case] = number
        lines.append(f"    // {case}")
        lines.append(f"    theorem observation_{number}{probe.parameters}: {case.term()} =")
        lines.append(f"        {actual}")
        if probe.certificate:
            lines.extend(probe.certificate(case))
        else:
            lines.append("    { Refl() }")
        positions[len(lines)] = (case, actual)
    for number, (case, actual) in enumerate(differences, 1):
        # The model value already has a proof. Comparing two closed
        # observations avoids evaluating the program once per engine.
        proof = probe.difference(case, actual) if probe.difference else "by decide"
        lines.extend([f"    // {case}", f"    theorem difference_{number}{probe.parameters}: {case.term()} ≠",
                      f"        {actual}", "    {", f"        rw(observation_{agreed[case]}{probe.observation_args});",
                      f"        {proof}", "    }"])
    path.write_text("\n".join(lines + ["}", ""]), encoding="utf-8")
    return positions


def check(path, wire=None):
    cmd = ["scripts/capped", TARGET / "release/heather", "check", "--cache", TARGET / "k1-cache",
           "--root", DIRECTORY, path]
    if wire:
        cmd += ["--wire-out", wire]
    return subprocess.run(cmd, cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)


def check_bundle(path, replay):
    wire = path.with_suffix(".k1") if replay else None
    run = check(path, wire)
    if run.returncode:
        raise ValueError(run.stdout.rstrip())
    print(run.stdout, end="", flush=True)
    if wire:
        replay_both(wire)


def replay_both(wire):
    # Budget the whole process, leaving the kernel's per-proof fuel unchanged.
    env = os.environ.copy()
    env.setdefault("CPU_SECONDS", "600")
    for options in (["--arena"], []):
        subprocess.run(["scripts/capped", TARGET / "release/heather", "replay", "--json", *options, wire],
                       cwd=ROOT, check=True, env=env)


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


def prove(probe, agreed, proofs, replay):
    OUT.mkdir(parents=True, exist_ok=True)
    path = OUT / f"{probe.name}.hthr"
    equations(probe, path, agreed, proofs)
    if agreed:
        wire = OUT / f"{probe.name}.k1"
        run = check(path, wire if replay else None)
        if run.returncode:
            raise ValueError(run.stdout[:1600])
        print(f"Heather accepted {len(agreed)} equations in {path}.", flush=True)
    if agreed and replay:
        replay_both(wire)


def complete(probe, results, agreed, rejected, directory=OUT):
    """Keep a positive and a negative proof even on a single disagreeing shell."""
    known = dict(agreed)
    candidates = {}
    for case, actual in results:
        if case not in known:
            other = probe.counterproposal(actual)
            if other is not None:
                candidates[case, other] = None
    # A proposed change to a Boolean is just another untrusted guess. In
    # particular, it cannot repair a wrong trace or a missing exception.
    bad = classify(probe, candidates, directory)
    for case, answer in candidates:
        if (case, answer) not in bad:
            known[case] = answer
    proofs = [row for row in results if row in rejected and row[0] in known]
    return list(known.items()), proofs


def available(inputs, samples):
    """Preserve unsupported rows in position for a complete predictor.

    The fixture tests features in order. An engine reporting one missing
    capability must skip exactly the cases needing it, unless it already
    stopped at an earlier missing capability.
    """
    answers = {}
    for engine, values in samples.items():
        rows = list(zip(inputs, values, strict=True))
        missing = {answer for _, answer in rows if isinstance(answer, str)}
        result = []
        for case, answer in rows:
            skip = next((feature for feature in case.features() if feature in missing), None)
            if isinstance(answer, str):
                if skip != answer:
                    raise ValueError(f"{engine}: unexpected omission {answer} for {case}")
                result.append(None)
            elif skip is not None:
                raise ValueError(f"{engine}: inconsistent omission {skip} for {case}")
            else:
                result.append(case.proposal(answer))
        answers[engine] = result
    return answers


def compare(probe, inputs, observations, replay, predict=None, *, summarize=None):
    """Match the same ordered inputs across engines.

    With a prediction for each input we can prove disagreements too,
    including cases where no engine supplied a correct observation.
    With a complete predictor, a validated unsupported case may use None.
    """
    OUT.mkdir(parents=True, exist_ok=True)
    results = defaultdict(list)
    omitted = defaultdict(int)
    for engine, answers in observations.items():
        for row in zip(inputs, answers, strict=True):
            if row[1] is None:
                if not predict:
                    raise ValueError("omitted observations need a complete predictor")
                omitted[engine] += 1
                continue
            results[row].append(engine)
    print(f"Checking {len(results)} distinct observations for {len(inputs)} inputs per engine.", flush=True)
    if predict:
        # The predictor is untrusted. Check an equality on every input
        # and an inequality for every distinct alternative before scoring.
        if len(set(inputs)) != len(inputs):
            raise ValueError("duplicate prediction input")
        predicted = {case: predict(case) for case in inputs}
        agreed = list(predicted.items())
        rejected = {row for row in results if row[1] != predicted[row[0]]}
        proofs = [row for row in results if row in rejected]
    else:
        rejected = classify(probe, results)
        agreed = [r for r in results if r not in rejected]
        proofs = []
        if probe.counterproposal and rejected:
            agreed, proofs = complete(probe, results, agreed, rejected)
    prove(probe, agreed, proofs, replay)
    if predict or (probe.counterproposal and rejected):
        uncovered = len(inputs) - sum(row in results for row in agreed)
        if len(proofs) < len(rejected):
            print(f"Unproved differences: {len(rejected) - len(proofs)}.", flush=True)
        print(f"Proved {len(proofs)} distinct differences. Inputs with no matching engine: {uncovered}.", flush=True)
    for engine in observations:
        misses = [row for row, group in results.items() if engine in group and row in rejected]
        count = len(inputs) - omitted[engine]
        note = f", {omitted[engine]} unsupported" if omitted[engine] else ""
        print(f"{engine}: {count - len(misses)}/{count} observations agree{note}", flush=True)
        lines = summarize(misses) if summarize else (f"  FAIL {case}: {actual}" for case, actual in misses)
        for line in lines:
            print(line)
    equations(probe, OUT / f"{probe.prefix}-disagreements.hthr", [r for r in results if r in rejected])
    return len(rejected)
