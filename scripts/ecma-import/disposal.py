#!/usr/bin/env python3
"""Translate registration, method selection and resource disposal at the draft pin."""
import argparse
from dataclasses import dataclass
import json
from pathlib import Path
import re
import sys

import declarative
import draft
import registration
import resource_declaration
import statement_model
import statement_schema as schema
from references import Reader
from source import HEADERS as OPERATIONS, NEW_DECLARATIVE
from source import DIRECTORY, PARAMETER, clauses, correct, locate_edits, numbered, read_algorithms, rows
from structured import require
from tc39_proposal import read_pin


RECORD = "sec-disposableresource-records"
INSTANCE = "sec-properties-of-suppressederror-instances"
DISPOSE = "sec-disposeresources"
RESULT = "either a normal completion containing either an ECMAScript language value or ~empty~, or an abrupt completion"
HEADERS = {
    DISPOSE: f"DisposeResources ( _stack_: a List of DisposableResource Records, _pending_: {RESULT}, ): {RESULT}",
}
SNAPSHOT = DIRECTORY / "disposal-draft.html"
PINS = {SNAPSHOT: (draft.REVISION, draft.SPEC_SHA256,
                   "207fdc41b1ced5bf23e44671a2118a4eda255788e86d1e6c44d70c6c7704e33e")}
OUTPUT = DIRECTORY / "disposal.hthr"
BLOCKS = DIRECTORY / "resource_blocks.hthr"
# First lines of the original clauses in spec.html, checked by --draft.
ORIGINS = {DISPOSE: 7318, registration.ADD: 7261, registration.GET: 7289, registration.REJECT: 50484,
           NEW_DECLARATIVE: 11610, schema.BLOCK: 21634, schema.LEXICAL: 21803, resource_declaration.BINDING: 21822}
# Reviewed source.Correction entries at this pin, independent of release errata.
CORRECTIONS = ()


def excerpt(text, revision):
    notice = f"<!-- Excerpts from tc39/ecma262@{revision}, spec.html. © Ecma International. See LICENSE-ECMA. -->"
    ids = (RECORD, *HEADERS, INSTANCE, *registration.IDS, NEW_DECLARATIVE, schema.BLOCK,
           *resource_declaration.HEADERS, *resource_declaration.STATIC)
    parts = clauses(text, ids)
    return "\n\n".join([notice, *(parts[k] for k in ids), *resource_declaration.grammar(text)]) + "\n"


def snapshot(raw=None):
    return read_pin(PINS, SNAPSHOT, raw, excerpt)


def check_records(text):
    parts = clauses(text, (RECORD, INSTANCE))
    require(rows(parts[RECORD], "table-disposableresource-record-fields", 3) == [
        ["[[ResourceValue]]", "an Object or *undefined*"],
        ["[[Kind]]", "~sync-dispose~ or ~async-dispose~"],
        ["[[DisposeMethod]]", "a function object or *undefined*"],
    ], "changed DisposableResource fields")
    description = ("SuppressedError instances are ordinary objects that inherit properties from their SuppressedError "
                   "prototype object and have an [[ErrorData]] internal slot whose value is *undefined*.")
    require(parts[INSTANCE].count("<p>") == 1 and "<p>" + description in parts[INSTANCE],
            "expected ordinary SuppressedError with [[ErrorData]]")


@dataclass(frozen=True)
class Loop:
    needs: str
    awaited: str
    after_barrier: str
    after_await: str
    absent: str
    first: str
    second: str


class ResourceReader(Reader):
    def boolean(self):
        name, value = self.match(r"Let (" + PARAMETER.pattern + r") be \*(true|false)\*\.")
        require(name not in self.bound, f"step {self.index}: duplicate binding {name}")
        self.bound.add(name)
        return name, value

    def assign(self, name, depth):
        value, = self.match(f"Set {name} to " + r"\*(true|false)\*\.", depth)
        return value

    def define(self, obj, value):
        prefix = f"Perform CreateNonEnumerableDataPropertyOrThrow({obj}, "
        key, = self.match(re.escape(prefix) + r'\*"([a-zA-Z]+)"\*' + re.escape(f", {value})."), 4)
        return key

    def loop(self):
        stack, pending = self.names["_stack_"], self.names["_pending_"]
        needs, n = self.boolean()
        awaited, a = self.boolean()
        output = self.bind(pending)
        item = self.bind_between("For each element ", f" of {stack}, in reverse List order, do")
        value = self.bind(f"{item}.[[ResourceValue]]", 1)
        kind = self.bind(f"{item}.[[Kind]]", 1)
        method = self.bind(f"{item}.[[DisposeMethod]]", 1)

        guard = f"{needs} is *true* and {awaited} is *false*, then"
        self.expect(f"If {kind} is ~sync-dispose~, " + guard.replace(" and ", ", and "), 1)
        self.expect("Perform ! Await(*undefined*).", 2)
        barrier = self.assign(needs, 2)

        self.expect(f"If {method} is not *undefined*, then", 1)
        result = self.bind(f"Completion(Call({method}, {value}))", 2)
        self.expect(f"If {result} is a normal completion and {kind} is ~async-dispose~, then", 2)
        self.expect(f"Set {result} to Completion(Await({result}.[[Value]])).", 3)
        after = self.assign(awaited, 3)

        self.expect(f"If {result} is a throw completion, then", 2)
        self.expect(f"If {output} is a throw completion, then", 3)
        self.expect(f"Set {result} to {result}.[[Value]].", 4)
        suppressed = self.bind(f"{output}.[[Value]]", 4)
        error = self.bind("a newly created *SuppressedError* object", 4)
        first = self.define(error, result)
        second = self.define(error, suppressed)
        self.expect(f"Set {output} to ThrowCompletion({error}).", 4)
        self.expect("Else,", 3)
        self.expect(f"Set {output} to {result}.", 4)

        self.expect("Else,", 1)
        self.expect(f"Assert: {kind} is ~async-dispose~.", 2)
        absent = self.assign(needs, 2)
        self.expect("NOTE: This indicates that either *undefined* or *null* was the initialized value of an "
                    "`await using` declaration or was passed to `AsyncDisposableStack.prototype.use`.", 2)
        self.expect("If " + guard)
        self.expect("Perform ! Await(*undefined*).", 1)
        self.expect(f"NOTE: At this point {stack} will never be used again. The contents of {stack} can be "
                    "discarded in implementations, such as by garbage collection.")
        self.expect(f"Return ? {output}.")
        self.finish()
        return Loop(n, a, barrier, after, absent, first, second)


def plan(text):
    check_records(text)
    rule, = read_algorithms(text, headers=HEADERS, productions={})
    return ResourceReader(rule).loop()


def render(loop):
    return f"""// Translated from tc39/ecma262@{draft.REVISION}, spec.html.
// © Ecma International. See LICENSE-ECMA. Regenerate with scripts/ecma-import/disposal.py --write.
import self::disposal_inputs;

// ECMA-262 draft #sec-disposeresources
namespace Disposal {{
    fn fields(newer, older: Value) → Fields {{
        Fields::mk(StringKey(JSString::ascii("{loop.first}")), newer, StringKey(JSString::ascii("{loop.second}")), older)
    }}

    // 4.5.3. Save a failure and continue with the remaining records.
    fn save<M>(rest: Rest<M>, p: Progress, result: Result<Value, Value>) → Program<M> {{
        match result {{
            Ok(_) => rest(p),
            Err(x) => match p.output.effect {{
                Throwing(y) => Suppress(fields(x, y), λ id => rest(p with {{ output = raised(Object(id)) }})),
                _ => rest(p with {{ output = raised(x) }}),
            }},
        }}
    }}

    // 4.5.1 and 4.5.2. A synchronous throw skips the await.
    fn invoke<M>(rest: Rest<M>, p: Progress, kind: Kind, method: M, obj: Option<ℕ>) → Program<M> {{
        InvokeDispose(method, receiver(obj), λ result => match (result, kind) {{
            (Ok(v), AsyncDispose) => AwaitDispose(v, save(rest, p with {{ awaited = {loop.after_await} }})),
            _ => save(rest, p, result),
        }})
    }}

    fn step<M>(rest: Rest<M>, resource: Resource<M>, p: Progress) → Program<M> {{
        match resource {{
            Registered(SyncDispose, obj, m) => if p.needs && ! p.awaited {{
                AwaitUndefined(invoke(rest, p with {{ needs = {loop.after_barrier} }}, SyncDispose, m, obj))
            }} else {{
                invoke(rest, p, SyncDispose, m, obj)
            }},
            Registered(AsyncDispose, obj, m) => invoke(rest, p, AsyncDispose, m, obj),
            EmptyAsync => rest(p with {{ needs = {loop.absent} }}),
        }}
    }}

    fn finish<M>(p: Progress) → Program<M> {{
        if p.needs && ! p.awaited {{ AwaitUndefined(ExitDisposal(p.output)) }} else {{ ExitDisposal(p.output) }}
    }}

    fn walk<M>(items: List<Resource<M>>) → Rest<M> {{
        match items {{
            [] => finish,
            [x, .._] with (rest) => step(rest, x),
        }}
    }}

    fn dispose<M>(stack: List<Resource<M>>, pending: Completion) → Program<M> {{
        walk(stack.rev(), Progress::mk({loop.needs}, {loop.awaited}, pending))
    }}
}}
"""


def block_rules(text):
    headers = {NEW_DECLARATIVE: OPERATIONS[NEW_DECLARATIVE]}
    productions = {schema.BLOCK: schema.PRODUCTIONS[schema.BLOCK]}
    rules = read_algorithms(text, headers=headers, productions=productions)
    env, = [r for r in rules if r.clause == NEW_DECLARATIVE]
    body, = [r for r in rules if r.production == schema.NONEMPTY]
    return env, body


def render_block(env, body):
    declarative.read(env, stack=True)
    code = statement_model.block(body, resources=True).code
    return f"""// Translated from tc39/ecma262@{draft.REVISION}, spec.html.
// © Ecma International. See LICENSE-ECMA. Regenerate with scripts/ecma-import/disposal.py --write.
import self::disposal_driver;
import self::disposal;
import self::registration_inputs;
import self::statement_blocks;

// ECMA-262 draft #{env.clause} and #{body.clause}
// {body.production}
{code}
"""


# Map an ecmarkup path to its most specific implementing function.
# A prefix covers the whole subtree unless a longer prefix takes over.
TARGETS = {
    DISPOSE: (OUTPUT, "Disposal", {
        (): "dispose", **{(4, i): "step" for i in range(1, 7)},
        (4, 5, 1): "invoke", (4, 5, 2): "invoke", (4, 5, 3): "save",
        (4, 5, 3, 1, 4): "fields", (4, 5, 3, 1, 5): "fields", (5,): "finish", (7,): "finish",
    }),
    registration.ADD: (registration.OUTPUT, "Registration", {(): "prepare", (4,): "add", (5,): "add"}),
    registration.GET: (registration.OUTPUT, "Registration", {(): "get", (8,): "wrap", (9,): "wrap", (10,): "adapter"}),
    NEW_DECLARATIVE: (BLOCKS, "Statement", {(): "resource_level"}),
    schema.BLOCK: (BLOCKS, "Statement", {(): "resource_block", (2,): "resource_level", (3,): "resource_level"}),
    registration.REJECT: (registration.OUTPUT, "Registration", {(): "if_abrupt"}),
}


def target(rule):
    if rule.clause in resource_declaration.HEADERS:
        return resource_declaration.OUTPUT, "Declaration", {(): rule.name}
    return TARGETS[rule.clause]


def address(path):
    return ".".join(map(str, path))


def translate(text, corrections=CORRECTIONS):
    check_records(text)
    loop, = read_algorithms(text, headers=HEADERS, productions={})
    core = (loop, *registration.rules(text), *block_rules(text))
    original = (*core, *resource_declaration.rules(text))
    edits = locate_edits(original, corrections)
    revised = correct(original, corrections)
    cleanup, *addition, env, body = revised[:len(core)]
    generated = {
        OUTPUT: render(ResourceReader(cleanup).loop()),
        registration.OUTPUT: registration.render(registration.selection(*addition)),
        BLOCKS: render_block(env, body),
        resource_declaration.OUTPUT: resource_declaration.render(revised[len(core):]),
    }
    # Keep the provenance in source order even if the edits were reordered.
    notes = {file: [] for file in generated}
    for rule in original:
        file, _, _ = target(rule)
        for i, (path, _) in enumerate(numbered(rule)):
            if fix := edits.get((rule.key, i)):
                notes[file].append(f"// Correction to {rule.name} {address(path)}: {fix.reason}\n")
    for file, comments in notes.items():
        generated[file] = "".join(comments) + generated[file]

    sections = clauses(text, ORIGINS)
    lines = text.splitlines()
    rules = []
    for rule in original:
        offset = ORIGINS[rule.clause] - (1 + text.count("\n", 0, text.index(sections[rule.clause])))
        file, namespace, targets = target(rule)
        code = generated[file].splitlines()
        steps = []
        for i, (path, raw) in enumerate(numbered(rule)):
            n = rule.line(i)
            require(lines[n - 1].endswith(raw), f"{rule.label} {path}: wrong source line")
            start = 1 + len(lines[n - 1]) - len(raw)
            prefix = max((p for p in targets if p == path[:len(p)]), key=len)
            name = targets[prefix]
            line, = [k for k, s in enumerate(code, 1) if re.match(rf"    fn {name}\b", s)]
            step = {"path": path, "line": n, "upstream": n + offset,
                    "columns": (start, start + len(raw)), "text": raw,
                    "generated": {"file": file.name, "line": line, "name": f"{namespace}::{name}"}}
            if fix := edits.get((rule.key, i)):
                step.update(corrected=fix.after, reason=fix.reason)
            steps.append(step)
        rules.append({"name": rule.name, "clause": rule.clause, "production": rule.production,
                      "header": rule.header, "steps": steps})
    return generated, {"revision": draft.REVISION, "source": SNAPSHOT.name, "rules": rules}


def explain(index, name=None):
    lines = []
    for rule in index["rules"]:
        if name is not None and name != rule["name"]:
            continue
        lines.append(f"{rule['name']} from tc39/ecma262@{index['revision']}")
        for step in rule["steps"]:
            pos = f"{index['source']}:{step['line']}  spec.html:{step['upstream']}"
            lines.append(f"{pos}  {address(step['path'])}  {step['text'].strip()[3:]}")
            if "corrected" in step:
                lines.extend([f"  + {step['corrected'].strip()[3:]}", f"    {step['reason']}"])
            out = step["generated"]
            lines.append(f"  {out['file']}:{out['line']}  {out['name']}")
    require(lines, f"unknown operation {name}")
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--draft", type=Path, help="spec.html at the draft pin")
    parser.add_argument("--write", action="store_true")
    report = parser.add_mutually_exclusive_group()
    report.add_argument("--show", nargs="?", const="", metavar="RULE",
                        help="follow one operation or all numbered steps to their definitions")
    report.add_argument("--source-map", action="store_true", help="print the step index as JSON")
    args = parser.parse_args()
    raw = args.draft.read_bytes() if args.draft else None
    text = snapshot(raw)
    generated, index = translate(text)
    if raw is not None:
        lines = raw.decode().splitlines()
        for rule in index["rules"]:
            for step in rule["steps"]:
                require(lines[step["upstream"] - 1].endswith(step["text"]), "wrong spec.html location")
    trace = explain(index, args.show or None) if args.show is not None else None
    for path, contents in {SNAPSHOT: text, **generated}.items():
        if args.write:
            path.write_text(contents, encoding="utf-8")
        else:
            require(path.read_bytes() == contents.encode(), f"{path.name} is stale, review and regenerate with --write")
    if trace:
        print(trace)
    elif args.source_map:
        print(json.dumps(index, ensure_ascii=False, indent=2))
    else:
        print(f"Checked declarations, registration, block exit, the promise shorthand, DisposeResources and the record shapes at {draft.REVISION}.")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError) as error:
        sys.exit(str(error))
