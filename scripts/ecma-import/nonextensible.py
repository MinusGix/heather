#!/usr/bin/env python3
"""Apply the instance edits in the Stage 3 nonextensible-applies-to-private proposal."""
import argparse
from dataclasses import replace
import hashlib
from pathlib import Path
import re
import sys

import contracts
from check_calls import check_rule
from instances import define, initialize
from private_ops import add, browser_gate, refusal
from references import Reader
from source import (CLASS_TABLE, CORRECTIONS, DIRECTORY, FUNCTION_TABLE, HEADERS, INITIALIZE, PARAMETER, PRIVATE_TABLE,
                    REVISION, clauses, correct, numbered, pinned_snapshot, read_algorithms, table)
from source_map import address, coordinates
from translate import generate as released_code, verify


PROPOSAL = "a10e22e8b80dd3d3fe9e78ef228a44dd51400444"
PIN = "9492d7bca705d0763ec68b8c8313314ef01bbaafd61424d3a0dd9eecd32f0779"
SNAPSHOT = DIRECTORY / "nonextensible.emu"
OUTPUT = DIRECTORY / "nonextensible.hthr"
FIELD = "sec-privatefieldadd"
MEMBER = "sec-privatemethodoraccessoradd"
SELECTED = {name: HEADERS[name] for name in (FIELD, MEMBER, INITIALIZE)}
STATIC = "sec-runtime-semantics-classdefinitionevaluation"
PROPOSAL_CORRECTIONS = ()


def pinned(path=SNAPSHOT):
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != PIN:
        raise ValueError(f"expected unmodified spec.emu at tc39/proposal-nonextensible-applies-to-private@{PROPOSAL}")
    return raw.decode("utf-8")


def project(steps, after):
    """Only whole numbered steps are edited in these three algorithms."""
    keep = "ins" if after else "del"
    for line in steps:
        m = re.fullmatch(r"( *1\. )<(ins|del)>([^<>]+)</\2>", line)
        if m:
            if m[2] == keep:
                yield m[1] + m[3]
        else:
            if re.search(r"</?(ins|del)\b", line):
                raise ValueError(f"expected a whole inserted or deleted step: {line!r}")
            yield line


def normalize(rule):
    """Use integer positions, so a local or a stale spelling can never match a formal."""
    index = {name: i for i, (name, _) in enumerate(rule.parameters)}
    return tuple(tuple(index.get(token, token) for token in re.split(f"({PARAMETER.pattern})", line))
                 for line in rule.steps)


def instance_changes(text, release, rules, trace=None):
    parts = clauses(text, {**SELECTED, STATIC: None})
    # The two static edits assert freshness of the class constructor.
    # This importer does not translate ClassDefinitionEvaluation.
    static = parts[STATIC]
    assertion = "Assert: _ctorFunc_.[[Extensible]] is *true*."
    note = ("NOTE: _ctorFunc_ is freshly created and has not been exposed to user code, so it is always "
            "extensible when installing static private methods.")
    if (re.findall(r"<ins>(.*?)</ins>", static, re.S) != [assertion, note] or "<del>" in static
            or text.count("<ins>") != sum(part.count("<ins>") for part in parts.values())
            or text.count("<del>") != sum(part.count("<del>") for part in parts.values())):
        raise ValueError("unreviewed changes outside the three instance algorithms")
    # Use the record and slot types of the base edition. The proposal
    # only supplies replacement clauses, not another copy of the standard.
    tables = clauses(release, {PRIVATE_TABLE: None, CLASS_TABLE: None})
    combined = "\n".join([text, *tables.values(), table(release, FUNCTION_TABLE)])
    current = {r.clause: r for r in rules if r.clause in SELECTED}
    for rule in read_algorithms(combined, headers=SELECTED, productions={}):
        old = replace(rule, steps=tuple(project(rule.steps, False)))
        if normalize(old) != normalize(current[rule.clause]):
            raise ValueError(f"{rule.name}: deleted and unchanged steps must match the base edition")
        new = replace(rule, steps=tuple(project(rule.steps, True)))
        if trace is not None:
            # Addresses for deleted lines refer to the release. For inserted
            # lines they refer to the candidate, after removing deletions.
            before, after = iter(numbered(old)), iter(numbered(new))
            lines = text.splitlines()
            trace[rule.name] = []
            for n, line in enumerate(rule.steps, rule.first_line):
                if not lines[n - 1].endswith(line):
                    raise ValueError(f"{rule.name}: misplaced proposal step at line {n}")
                if "<ins>" not in line:
                    baseline, deleted = next(before)
                if "<del>" not in line:
                    candidate, inserted = next(after)
                if "<ins>" in line:
                    trace[rule.name].append(f"+ {n}  step {address(candidate)}  {inserted}")
                if "<del>" in line:
                    trace[rule.name].append(f"- {n}  step {address(baseline)}  {deleted}")
        yield new


def gate(r, obj, depth):
    browser_gate(r, obj, depth)
    error = refusal(r, f"? IsExtensible({obj}) is *false*", depth)
    return f"rt.admit(obj, {error})"


def entry_guard(r, obj, field):
    prefix = "let ops := rt.base.vm.ops;"
    if field:
        prefix += "\n    <- " + gate(r, obj, 0) + ";"
    return "Proposed", "rt: Proposed<X>", prefix


def method_guard(r, obj, items):
    r.expect(f"If {items} is not empty, then")
    return f"""<- match ctor.methods {{
        [] => Eval::pure(()),
        [_, .._] => {gate(r, obj, 1)},
    }};"""


HEADER = f"""// Instance changes from tc39/proposal-nonextensible-applies-to-private@{PROPOSAL}.
// Applied to tc39/ecma262@{REVISION}. See LICENSE-PRIVATE-PROPOSAL and LICENSE-ECMA.
// Regenerate with scripts/ecma-import/nonextensible.py --write.
import self::instances;
import self::extensibility;

struct Proposed<X> {{
    base: ClassRuntime<X>,
    methods: Extensibility<PrivateHeap<X>>,
}}

// The same sequence is inserted before each field addition and once
// before each nonempty list of private methods and accessors.
fn Proposed::admit<X>(rt: Proposed<X>, obj: ℕ, error: Allocation) → Eval<PrivateHeap<X>, Unit> {{
    <- rt.base.host.ensure(rt.base.vm.ops, obj);
    let open <- rt.methods.is_extensible(obj);
    if open {{ Eval::pure(()) }} else {{ rt.base.vm.ops.error(error) }}
}}"""


def generate(text, corrections=PROPOSAL_CORRECTIONS, edits=None):
    released = pinned_snapshot()
    rules = correct(read_algorithms(released), CORRECTIONS)
    interfaces = contracts.catalog(contracts.pinned(), rules)
    trace = {}
    projected = list(instance_changes(text, released, rules, trace))
    changes = {r.clause: r for r in correct(projected, corrections)}
    # DefineField itself is unchanged. Rebind its call to PrivateFieldAdd
    # to the proposed version using the original step reader.
    define_field = next(rule for rule in rules if rule.name == "DefineField")
    parts = [HEADER]
    blocks = {}
    for rule in (changes[FIELD], changes[MEMBER], define_field, changes[INITIALIZE]):
        check_rule(rule, interfaces)
        r = Reader(rule)
        if rule.clause in (FIELD, MEMBER):
            code = add(r, r.names["_O_"], rule.clause == FIELD, gate=entry_guard)
        else:
            if rule.clause == INITIALIZE:
                code = initialize(r, owner="Proposed", member="rt.member_add(obj, m.key, m.member)", gate=method_guard)
            else:
                code = define(r, owner="Proposed", runtime="rt.base", install="rt.field_add(obj, key, value)")
            r.expect("Return ~unused~.")
        r.finish()
        origin = "ECMA-262, with the proposed dependency" if rule == define_field else "Stage 3"
        notes = [f"// {origin} #{rule.clause}"]
        notes.extend(f"// Correction: {c.reason}" for c in corrections if (c.clause, c.production) == rule.key)
        parts.append("\n".join(notes + [code]))
        blocks[rule.name] = code
    output = "\n\n".join(parts) + "\n"
    if edits is not None:
        for name, code in blocks.items():
            pos = coordinates(OUTPUT, code, {OUTPUT: output})
            edits.append(f"{name} → {OUTPUT.name}:{pos['start']}-{pos['end']}")
            edits.extend(trace.get(name, ["  Unchanged ECMA-262 rule calling the proposed PrivateFieldAdd."]))
    return output


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, help="full proposal spec.emu at the pinned revision")
    parser.add_argument("--write", action="store_true", help="regenerate the proposed instance rules")
    parser.add_argument("--edits", action="store_true", help="show source lines and old (-) or new (+) step numbers")
    args = parser.parse_args()
    try:
        verify(released_code(read_algorithms(pinned_snapshot()), CORRECTIONS))
        source = pinned(args.source or SNAPSHOT)
        edits = []
        output = generate(source, edits=edits)
        if args.write:
            if args.source:
                SNAPSHOT.write_bytes(source.encode("utf-8"))
            OUTPUT.write_text(output, encoding="utf-8")
        else:
            verify({SNAPSHOT: source, OUTPUT: output})
        print(f"Stage 3 {PROPOSAL[:12]}: 3 edited instance rules and 1 rebound caller. Static initialization excluded.")
        if args.edits:
            print("\n".join(edits))
    except (OSError, ValueError) as error:
        sys.exit(str(error))


if __name__ == "__main__":
    main()
