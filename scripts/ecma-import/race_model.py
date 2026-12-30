#!/usr/bin/env python3
"""Read the ECMA-262 race predicates and compare a one-condition alternative.

The source steps are normative prose algorithms without operation headers.
They are checked separately from the main operation inventory.
"""
import argparse
from dataclasses import dataclass
import hashlib
from pathlib import Path
import re
import sys
from textwrap import dedent

import draft
import source
from source import Algorithm, DIRECTORY, PARAMETER, clauses, parse
from tc39_proposal import RACES
from structured import require

FUNDAMENTALS = "sec-memory-model-fundamentals"
AGENT = "sec-agent-order"
HB = "sec-happens-before"
VALID = "sec-valid-executions"
RACE = "sec-races"
DATA = "sec-data-races"
SECTIONS = (AGENT, HB, VALID, RACE, DATA)
OUTPUT = DIRECTORY / "race_rules.hthr"
EARLIER = DIRECTORY / "race-2025.html"
RELEASE = DIRECTORY / "race-2026.html"
DRAFT = DIRECTORY / "race-draft.html"
ES2025 = "525626fffc5737ad2eab8898f36e2a29189ada2d31316cc5beffeea1b4122321"


def memory_range(section):
    line, = [s for s in section.splitlines() if "Two events' " in s and "disjoint" in s]
    return line


def excerpt(text, revision):
    parts = clauses(text, (FUNDAMENTALS, *SECTIONS))
    notice = f"<!-- Excerpts from tc39/ecma262@{revision}, spec.html. © Ecma International. See LICENSE-ECMA. -->"
    return "\n\n".join([notice, memory_range(parts[FUNDAMENTALS]), *(parts[k] for k in SECTIONS)]) + "\n"

PINS = {
    EARLIER: ("84b38ad852ff426795fa29cebc06949027336c64", ES2025,
              "fbe414d79f85b6561b461a8fb3e918325e7afff021cb10d195dafcecf8af545c"),
    RELEASE: (source.REVISION, source.SPEC_SHA256,
              "604d315728bc057c21961fabd98bfdf9abcda6e631c67594e225b7e8a0e6a18e"),
    DRAFT: (draft.REVISION, draft.SPEC_SHA256,
            "1272ecc3e66fdb67664f03cfd4775987fd0d4ceb0a6cb45c8d7e1a4edc74f367"),
}


def snapshot(path, raw=None):
    revision, full, digest = PINS[path]
    if raw is None:
        text = path.read_bytes().decode()
    else:
        require(hashlib.sha256(raw).hexdigest() == full, f"expected spec.html at tc39/ecma262@{revision}")
        text = excerpt(raw.decode(), revision)
    require(hashlib.sha256(text.encode()).hexdigest() == digest, f"changed {path.name}, check the full source")
    return text


# The equivalence of the two definitions on positive widths is a
# separate obligation in race_ranges.hthr.
RANGE = (
    '<p>Let the <dfn variants="memory ranges">memory range</dfn> of a Shared Data Block event _e_ be the Set of all '
    'integers in the interval from _e_.[[ByteIndex]] (inclusive) to _e_.[[ByteIndex]] + _e_.[[ElementSize]] (exclusive). '
    "Two events' memory ranges are equal when the events have the same [[Block]], [[ByteIndex]], and [[ElementSize]]. "
    "Two events' memory ranges are overlapping when the events have the same [[Block]], the ranges are not equal, "
    "and their intersection is non-empty. Two events' memory ranges are disjoint when the events do not have the "
    "same [[Block]] or their ranges are neither equal nor overlapping.</p>"
)
RANGE_2025 = (
    "<p>Let the range of a ReadSharedMemory, WriteSharedMemory, or ReadModifyWriteSharedMemory event be the Set of "
    "contiguous integers from its [[ByteIndex]] to [[ByteIndex]] + [[ElementSize]] - 1. Two events' ranges are "
    "equal when the events have the same [[Block]], and the ranges are element-wise equal. Two events' ranges are "
    "overlapping when the events have the same [[Block]], the ranges are not equal and their intersection is non-empty. "
    "Two events' ranges are disjoint when the events do not have the same [[Block]] or their ranges are neither "
    "equal nor overlapping.</p>"
)


def premises(parts, ranges):
    require(ranges in (RANGE, RANGE_2025), "unknown definition of memory ranges")
    require("<li>_execution_ admits a happens-before Relation that is a strict partial order.</li>" in parts[VALID],
            "missing strict partial order premise")
    # Keep the surrounding premises fixed when testing a new predicate.
    context = "\n".join(parts[k] for k in (AGENT, HB, VALID))
    digest = hashlib.sha256(context.encode()).hexdigest()
    expected = {
        "00676b3c2aaf5981c3f1a9c203db5049475aee6fc5057d3f4f76b44e4607fded": RANGE_2025,
        "f40ce7d5877d2eae892f714ad04f53098e7a7cf9f1d8b410cc123018cd61fb4f": RANGE,
        "135b6656d297cf803e8834b19f328aadac812bb649c52c3b2b78aafe608a7579": RANGE,
    }
    require(expected.get(digest) == ranges, "review the agent-order, happens-before and validity clauses")


@dataclass(frozen=True)
class Input:
    rule: Algorithm
    execution: str
    a: str
    b: str


def algorithm(parts, key):
    title, notion = ("Races", "<em>race</em>") if key == RACE else ("Data Races", "<dfn>data race</dfn>")
    name = PARAMETER.pattern
    section = dedent(parts[key])
    heading = (f'<emu-clause id="{key}">\n  <h1>{title}</h1>\n  <p>For an execution ')
    match = re.fullmatch(
        re.escape(heading) + rf"({name}) and events ({name}) and ({name}) that are contained in "
        + r"SharedDataBlockEventSet\(\1\), \2 and \3 are in a " + re.escape(notion)
        + r" if the following algorithm returns \*true\*\.</p>\n  <emu-alg>\n(.+)\n  </emu-alg>\n</emu-clause>",
        section, re.DOTALL)
    require(match, f"{title}: unexpected parameters or algorithm")
    ex, a, b, body = match.groups()
    require(len({ex, a, b}) == 3 and "<emu-alg" not in body, f"{title}: duplicate binding or algorithm")
    rule = Algorithm(key, "", tuple(dedent(body).splitlines()), 5, title)
    return Input(rule, ex, a, b)


def condition(ex, a, b, *, alternate=False):
    forward = f"{a} happens-before {b} in {ex}"
    backward = f"{b} happens-before {a} in {ex}"
    if alternate:
        return f"neither {forward} nor {backward}"
    return f"it is not the case that both {forward} and {backward}"


def tests(inp, ranges, *, alternate=False):
    ex, a, b = inp.execution, inp.a, inp.b
    if inp.rule.clause == DATA:
        return {
            f'{a} and {b} are in a <emu-xref href="#sec-races">race</emu-xref> in {ex}': "InRace",
            f"{a}.[[Order]] is not ~seq-cst~ or {b}.[[Order]] is not ~seq-cst~":
                ("or", ("not", "FirstSC"), ("not", "SecondSC")),
            f"{a} and {b} have overlapping {ranges}": "Overlap",
        }
    writes = "WriteSharedMemory or ReadModifyWriteSharedMemory"
    pair = ("and", ("and", "WritesA", "WritesB"), ("not", "Disjoint"))
    tail = f"and {a} and {b} do not have disjoint {ranges}"
    return {
        f"{a} and {b} are not the same Shared Data Block event": ("not", "SameEvent"),
        condition(ex, a, b, alternate=alternate):
            ("not", ("or" if alternate else "and", "BeforeAB", "BeforeBA")),
        f"{a} and {b} are both {writes} events {tail}": pair,
        f"{a} is either a {writes} event, {b} is either a {writes} event, {tail}": pair,
        f"{a} reads-from {b} in {ex} or {b} reads-from {a} in {ex}": ("or", "ReadsAB", "ReadsBA"),
    }


@dataclass(frozen=True)
class Branch:
    test: tuple | str
    yes: "Branch | bool"
    no: "Branch | bool"


def decision(inp, ranges, *, alternate=False):
    queries = tests(inp, ranges, alternate=alternate)

    def lower(steps, continuation):
        # Falling through a nested list resumes at the next outer step.
        result = continuation
        for i, step in reversed(list(enumerate(steps))):
            if step.branch:
                require(step.text in queries, f"{inp.rule.header} step {step.number}: unknown test {step.text!r}")
                require(result is not None, f"{inp.rule.header}: missing fallback")
                result = Branch(queries[step.text], lower(step.branch, result), result)
            else:
                require(step.text in ("Return *true*", "Return *false*"), "expected a Boolean return")
                require(i + 1 == len(steps), "unreachable step after a return")
                result = step.text == "Return *true*"
        require(result is not None, "missing result")
        return result

    return lower(parse(inp.rule), None)


def read(text, *, alternate=False):
    parts = clauses(text, SECTIONS)
    if f'id="{FUNDAMENTALS}"' in text:
        text = clauses(text, (FUNDAMENTALS,))[FUNDAMENTALS]
    definition = memory_range(text).strip()
    premises(parts, definition)
    ranges = "ranges" if definition == RANGE_2025 else "memory ranges"
    race = algorithm(parts, RACE)
    data = algorithm(parts, DATA)
    return decision(race, ranges, alternate=alternate), decision(data, ranges)


def node(term):
    if isinstance(term, str):
        return f"Ask({term})"
    op, *args = term
    name = {"not": "Opposite", "and": "Together", "or": "Alternative"}[op]
    return f"{name}({', '.join(map(node, args))})"


def emit(tree, indent=12):
    if isinstance(tree, bool):
        return f"Give({str(tree).lower()})"
    pad = "\n" + " " * indent
    return ("Branch(" + pad + node(tree.test) + "," + pad + emit(tree.yes, indent + 4)
            + "," + pad + emit(tree.no, indent + 4) + "," + pad[:-4] + ")")


def generate(ordinary, data, alternative):
    return f"""// ECMA-262 #sec-races and #sec-data-races, tc39/ecma262@{source.REVISION}.
// The alternative reads unmerged tc39/ecma262#4021 at {RACES.head}.
// © 2026 Ecma International. See LICENSE-ECMA. Regenerate with scripts/ecma-import/race_model.py --write.
import self::race_data;

namespace RaceCheck {{
    fn published → ChoiceRule::Rule<Question, Bool> {{
        {emit(ordinary)}
    }}

    fn data_rule → ChoiceRule::Rule<DataQuestion, Bool> {{
        {emit(data)}
    }}

    fn alternative → ChoiceRule::Rule<Question, Bool> {{
        {emit(alternative)}
    }}

    fn race(f: Facts) → Bool {{ ChoiceRule::run(published, query(f)) }}

    fn data_race(f: Facts) → Bool {{ ChoiceRule::run(data_rule, ask_data(f, race(f))) }}

    fn unordered_race(f: Facts) → Bool {{ ChoiceRule::run(alternative, query(f)) }}

    fn unordered_data_race(f: Facts) → Bool {{ ChoiceRule::run(data_rule, ask_data(f, unordered_race(f))) }}
}}
"""


def checked(texts):
    old, latest, draft_text = texts
    earlier, released, proposed = map(read, (old, latest, draft_text))
    require(earlier == released == proposed, "the race predicates disagree between editions")
    changed, data = read(RACES.compare(draft_text), alternate=True)
    require(data == released[1] and changed != released[0], "expected a change confined to the race test")
    return generate(*released, changed)


def review(text, *, full=False):
    if not full and all(f'id="{k}"' not in text for k in SECTIONS):
        return False
    forms = [snapshot(path) for path in PINS]
    require(read(text) == read(forms[1]), "candidate race conditions differ")
    require(OUTPUT.read_bytes() == checked(forms).encode(), "stale race rules")
    return True


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--earlier", type=Path, help="ECMAScript 2025 spec.html")
    parser.add_argument("--source", type=Path, help="ECMAScript 2026 spec.html")
    parser.add_argument("--draft", type=Path, help="spec.html at the draft pin")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    files = (args.earlier, args.source, args.draft)
    artifacts = {path: snapshot(path, file.read_bytes() if file else None)
                 for path, file in zip(PINS, files, strict=True)}
    artifacts[OUTPUT] = checked(artifacts.values())
    for path, text in artifacts.items():
        if args.write:
            path.write_text(text, encoding="utf-8")
        else:
            require(path.read_bytes() == text.encode(), f"{path.name} is stale, review and regenerate with --write")
    print("Both race predicates agree at three pins. The unmerged #4021 changes only Races step 1.1.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError) as error:
        sys.exit(str(error))
