#!/usr/bin/env python3
"""Translate registration, method selection and resource disposal at the draft pin."""
import argparse
from dataclasses import dataclass
from pathlib import Path
import re
import sys

import draft
import registration
from references import Reader
from source import DIRECTORY, PARAMETER, clauses, numbered, read_algorithms, rows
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
                   "69d7a46b3545ea04254ac733e9325b755ac5287495a962647503994d45502aaa")}
OUTPUT = DIRECTORY / "disposal.hthr"


def excerpt(text, revision):
    notice = f"<!-- Excerpts from tc39/ecma262@{revision}, spec.html. © Ecma International. See LICENSE-ECMA. -->"
    ids = (RECORD, *HEADERS, INSTANCE, *registration.IDS)
    parts = clauses(text, ids)
    return "\n\n".join([notice, *(parts[k] for k in ids)]) + "\n"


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


def locations(rule, path, code, namespace, default, targets):
    lines = code.splitlines()
    print(f"{rule.name} from tc39/ecma262@{draft.REVISION}")
    for i, (address, step) in enumerate(numbered(rule)):
        name = next((fn for prefix, fn in targets.items() if address[:len(prefix)] == prefix), default)
        line, = [n for n, s in enumerate(lines, 1) if re.match(rf"    fn {name}\b", s)]
        print(f"{SNAPSHOT.name}:{rule.line(i)}  {'.'.join(map(str, address))}  {step.strip()[3:]}")
        print(f"  {path.name}:{line}  {namespace}::{name}")


def show(text, code, addition):
    rule, = read_algorithms(text, headers=HEADERS, productions={})
    locations(rule, OUTPUT, code, "Disposal", "dispose", {
        (4, 5, 3, 1, 4): "fields", (4, 5, 3, 1, 5): "fields",
        (4, 5, 3): "save", (4, 5): "invoke", (4,): "step", (5,): "finish", (7,): "finish",
    })
    add, get, reject = registration.rules(text)
    locations(add, registration.OUTPUT, addition, "Registration", "prepare", {(4,): "add", (5,): "add"})
    locations(get, registration.OUTPUT, addition, "Registration", "get", {(8,): "wrap", (10,): "adapter"})
    locations(reject, registration.OUTPUT, addition, "Registration", "if_abrupt", {})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--draft", type=Path, help="spec.html at the draft pin")
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--show", action="store_true", help="follow numbered steps to the generated definitions")
    args = parser.parse_args()
    text = snapshot(args.draft.read_bytes() if args.draft else None)
    code = render(plan(text))
    addition = registration.render(registration.plan(text))
    for path, contents in ((SNAPSHOT, text), (OUTPUT, code), (registration.OUTPUT, addition)):
        if args.write:
            path.write_text(contents, encoding="utf-8")
        else:
            require(path.read_bytes() == contents.encode(), f"{path.name} is stale, review and regenerate with --write")
    if args.show:
        show(text, code, addition)
    else:
        print(f"Checked registration, the promise shorthand, DisposeResources and the record shapes at {draft.REVISION}.")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError) as error:
        sys.exit(str(error))
