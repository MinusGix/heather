"""Run the same cases on each script shell, then compare all proposals in Heather."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from probe_results import compare
from shell_tests import ANNEX_GROUPS, GROUPS, run_tests, shell
from source import ROOT, TARGET


def observe(engine, prefix, inputs, decode):
    # Cast searches and wide word checks make many calls per block. Keep each
    # shell invocation under the normal timeout even on interpreters.
    if prefix in ("castsearch", "wideorder") and len(inputs) > 4:
        return [item for start in range(0, len(inputs), 4)
                for item in observe(engine, prefix, inputs[start:start + 4], decode)]
    script = Path(__file__).with_name(f"{prefix}-cases.js")
    batch = json.dumps([case.input() for case in inputs])
    if prefix in ("disposal", "declaration"):
        call = (f"Promise.all({batch}.map({prefix}Case)).then(rows => output(JSON.stringify(rows)), "
                "error => output(String(error)));")
    else:
        call = f"output(JSON.stringify({batch}.map({prefix}Case)));"
    source = script.read_text(encoding="utf-8") + f"""
const output = typeof print === "function" ? print : console.log;
{call}
"""
    with TemporaryDirectory(dir=TARGET) as tmp:
        file = Path(tmp) / script.name
        file.write_text(source, encoding="utf-8")
        results = json.loads(shell(engine, file))
    if not isinstance(results, list) or len(results) != len(inputs):
        raise ValueError(f"{engine}: expected one result per input")
    return list(map(decode, results))


def browser(engine, path, prefix, inputs, decode):
    # Each observation creates a fresh iframe. Bound the work per timeout
    # even when a new fixture exercises thousands of inputs.
    # The exhaustive identifier comparison compiles two functions per code point.
    size = (2 if engine == "firefox" else 12) if prefix == "sweep" else 512
    version, answers = browser_batch(engine, path, prefix, inputs[:size], decode)
    for start in range(size, len(inputs), size):
        current, rows = browser_batch(engine, path, prefix, inputs[start:start + size], decode)
        if current != version:
            raise ValueError(f"{engine}: version changed between batches ({version} to {current})")
        answers.extend(rows)
    return version, answers


def browser_batch(engine, path, prefix, inputs, decode):
    batch = json.dumps({"fixture": prefix, "cases": [case.input() for case in inputs]})
    script = Path(__file__).with_name("web-cases.mjs")
    result = subprocess.run(["node", script, engine, path.resolve()], cwd=ROOT, input=batch,
                            check=True, text=True, stdout=subprocess.PIPE, timeout=180)
    data = json.loads(result.stdout)
    rows = data["observations"]
    if not isinstance(rows, list) or len(rows) != len(inputs):
        raise ValueError(f"{engine}: expected one result per input")
    return data["version"], list(map(decode, rows))


def platform_parser(description):
    parser = argparse.ArgumentParser(description=description)
    parser.add_argument("--engine", action="append", help="script shell, may be repeated (default node if no browsers)")
    parser.add_argument("--chromium", type=Path, help="Chromium executable")
    parser.add_argument("--firefox", type=Path, help="Firefox executable")
    return parser


def collect(args, prefix, inputs, decode, *, observe_shell=observe):
    TARGET.mkdir(parents=True, exist_ok=True)
    engines = args.engine or ([] if args.chromium or args.firefox else ["node"])
    results = {engine: observe_shell(engine, prefix, inputs, decode) for engine in dict.fromkeys(engines)}
    for engine, path in [("chrome", args.chromium), ("firefox", args.firefox)]:
        if path:
            version, answers = browser(engine, path, prefix, inputs, decode)
            if version in results:
                raise ValueError(f"duplicate engine label {version}")
            results[version] = answers
    return results


def run(description, probe, inputs, decode, group, *, predict=None, fixture=None):
    parser = argparse.ArgumentParser(description=description)
    parser.add_argument("--engine", action="append", help="script shell (default node), may be repeated")
    parser.add_argument("--test262", type=Path, help="also run the pinned Test262 scripts for this group")
    if group in ANNEX_GROUPS:
        parser.add_argument("--annex-b", action="store_true", help="include Annex B scripts (requires createIsHTMLDDA)")
    parser.add_argument("--replay", action="store_true", help="also replay the proofs in both Rust kernels")
    args = parser.parse_args()
    folders = GROUPS[group]
    if getattr(args, "annex_b", False):
        if not args.test262:
            parser.error("--annex-b requires --test262")
        folders = (*folders, *ANNEX_GROUPS[group])
    try:
        TARGET.mkdir(parents=True, exist_ok=True)
        engines = list(dict.fromkeys(args.engine or ["node"]))
        cases = list(inputs)
        answers = {engine: observe(engine, fixture or probe.prefix, cases, decode) for engine in engines}
        failures = compare(probe, cases, answers, args.replay, predict)
        if args.test262:
            for engine in engines:
                failures += run_tests(engine, args.test262, folders)
        if failures:
            sys.exit("Engine disagreements or Test262 failures above.")
    except (OSError, ValueError, TypeError, subprocess.SubprocessError) as error:
        sys.exit(str(error))


def run_common(description, probe, cases, decode, group, *, predict=None, statement=None):
    parser = platform_parser(description)
    parser.add_argument("--test262", type=Path, help="also run the pinned Test262 scripts in the selected shells")
    parser.add_argument("--replay", action="store_true", help="also replay the observations in both Rust kernels")
    args = parser.parse_args()
    engines = args.engine or ([] if args.chromium or args.firefox else ["node"])
    if args.test262 and not engines:
        parser.error("--test262 needs a script shell via --engine")
    inputs = list(cases)
    results = collect(args, probe.prefix, inputs, decode)
    if statement:
        results = {engine: [statement(c, r) for c, r in zip(inputs, rows, strict=True)]
                   for engine, rows in results.items()}
    failures = compare(probe, inputs, results, args.replay, predict=predict)
    if args.test262:
        for engine in dict.fromkeys(engines):
            failures += run_tests(engine, args.test262, GROUPS[group])
    if failures:
        sys.exit("Engine disagreements or Test262 failures above.")


def run_platform(description, probe, web, cases, browser_cases, observation, group, prediction=None, fixture=None):
    """Compare common inputs together, then check the extra browser cases separately."""
    parser = platform_parser(description)
    parser.add_argument("--test262", type=Path, help="also run the pinned tests on each script shell")
    parser.add_argument("--replay", action="store_true", help="also replay the proofs in both Rust kernels")
    args = parser.parse_args()
    engines = list(dict.fromkeys(args.engine or ([] if args.chromium or args.firefox else ["node"])))
    if args.test262 and not engines:
        parser.error("the Test262 scripts require a script shell, supply --engine")
    TARGET.mkdir(parents=True, exist_ok=True)
    samples = list(cases)
    extra = list(browser_cases)
    observations = {engine: observe(engine, fixture or probe.prefix, samples, observation) for engine in engines}
    platform = {}
    for engine, path in [("chrome", args.chromium), ("firefox", args.firefox)]:
        if path:
            version, answers = browser(engine, path, fixture or probe.prefix, samples + extra, observation)
            if version in observations:
                raise ValueError(f"duplicate engine label {version}")
            observations[version] = answers[:len(samples)]
            platform[version] = answers[len(samples):]
    failures = compare(probe, samples, observations, args.replay, prediction)
    if platform:
        failures += compare(web, extra, platform, args.replay, prediction)
    if args.test262:
        for engine in engines:
            failures += run_tests(engine, args.test262, GROUPS[group])
    if failures:
        sys.exit("Engine disagreements or Test262 failures above.")
