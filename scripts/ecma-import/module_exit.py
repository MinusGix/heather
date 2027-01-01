#!/usr/bin/env python3
"""Compare module exit with the closed, unmerged tc39/ecma262#4007."""
import argparse
from dataclasses import dataclass
import hashlib
from pathlib import Path
import re
import sys

import draft
import draft_steps
from references import Reader, bit
from source import DIRECTORY, clauses, read_algorithms
from structured import require
from tc39_proposal import BASE, MODULE, read_pin

NEW = "sec-newmoduleenvironment"
EXECUTE = "sec-source-text-module-record-execute-module"
HEADERS = {
    NEW: "NewModuleEnvironment ( _outerEnv_: a Global Environment Record, ): a Module Environment Record",
    EXECUTE: ("ExecuteModule ( optional _capability_: a PromiseCapability Record, ): "
              "either a normal completion containing ~unused~ or a throw completion"),
}
ORIGINS = {NEW: 11687, EXECUTE: 29022}
PR_ORIGINS = {NEW: 11900, EXECUTE: 29235}
SNAPSHOT = DIRECTORY / "module-exit-draft.html"
PROPOSAL = DIRECTORY / "module-exit-4007.html"
OUTPUT = DIRECTORY / "module_exit.hthr"
PINS = {
    SNAPSHOT: (draft.REVISION, draft.SPEC_SHA256,
               "f2e170718daed807ace60b71f843b24947975e996c7e534f4f4929dc575aff24"),
    PROPOSAL: (MODULE.head, "94bcbfcbd898e12086ba055a49605dccedfaa97be26256bd8fff1527849527e2",
               "1f43bc2e816cc0fa7b04925dcf300bf828c87604194ccf87c09174f58c3420b6"),
}
BASE_SHA = "33a1a469b5ef0e85670f4765bbe2935d1146a98b165f20e7c5a9a094cc831a06"
BASE_EXCERPT = "3a3781ef6883a02331d7d2428fb57ddfb8a9e8934c96bec8dec860617bf548ec"


def excerpt(text, revision):
    notice = f"<!-- Excerpts from tc39/ecma262@{revision}, spec.html. © Ecma International. See LICENSE-ECMA. -->"
    parts = clauses(text, HEADERS)
    return "\n\n".join([notice, *(parts[k] for k in HEADERS)]) + "\n"


def snapshot(raw=None):
    return read_pin(PINS, SNAPSHOT, raw, excerpt)


def proposal(text):
    # After replacing just the notice, these two clauses must exactly
    # match the base. Reconstruct the head and verify its independent pin.
    before = excerpt(text, BASE)
    require(hashlib.sha256(before.encode()).hexdigest() == BASE_EXCERPT, "module clauses differ from #4007 base")
    after = excerpt(MODULE.compare(text), MODULE.head)
    require(hashlib.sha256(after.encode()).hexdigest() == PINS[PROPOSAL][2], "unexpected #4007 comparison")
    return after


def check_patch(base, head):
    require(hashlib.sha256(base).hexdigest() == BASE_SHA, f"expected spec.html at tc39/ecma262@{BASE}")
    read_pin(PINS, PROPOSAL, head, excerpt)
    require(MODULE.compare(base.decode()).encode() == head, "patch disagrees with the PR revisions")


def rules(text):
    opening = clauses(text, HEADERS)[NEW].strip().splitlines()[0]
    require(opening == f'<emu-clause id="{NEW}" type="abstract operation">', "expected NewModuleEnvironment")
    return read_algorithms(text, headers=HEADERS, productions={}, receivers={EXECUTE: "a Source Text Module Record"})


def environment(rule):
    r = Reader(rule)
    env = r.bind("a new Module Environment Record containing no bindings")
    r.expect(f'Set {env}.[[OuterEnv]] to {r.names["_outerEnv_"]}.')
    r.expect(f"Set {env}.[[DisposableResourceStack]] to a new empty List.")
    r.expect(f"Return {env}.")
    r.finish()


@dataclass(frozen=True)
class Plan:
    sync: str
    launch: str


def execute(rule):
    r = Reader(rule)
    m, cap = rule.receiver, r.names["_capability_"]
    r.expect(f"Assert: {m} has been linked and declarations in its module environment have been instantiated.")
    ctx = r.bind(f"{m}.[[Context]]")
    sync, = r.match(re.escape(f"If {m}.[[HasTLA]] is ") + r"(\*(?:true|false)\*), then")
    outer = r.bound.copy()
    r.expect(f"Assert: {cap} is not present.", 1)
    env = r.bind(f"{m}.[[Environment]]", 1)
    r.expect("Suspend the running execution context.", 1)
    r.expect(f"Push {ctx} onto the execution context stack; {ctx} is now the running execution context.", 1)
    evaluation = f"Completion(Evaluation of {m}.[[ECMAScriptCode]])"
    result = r.bind(evaluation, 1)
    r.expect(f"Set {result} to Completion(DisposeResources({env}.[[DisposableResourceStack]], {result})).", 1)
    r.expect(f"Suspend {ctx} and remove it from the execution context stack.", 1)
    r.expect("Resume the context that is now on the top of the execution context stack as the running execution context.", 1)
    r.expect(f"If {result} is an abrupt completion, then", 1)
    r.expect(f"Return ? {result}.", 2)
    r.expect("Else,")
    r.bound = outer
    r.expect(f"Assert: {cap} is a PromiseCapability Record.", 1)
    if r.index < len(r.lines) and r.lines[r.index].startswith("  1. Let "):
        code = r.bind_between("Let ", f" be a new Abstract Closure with no parameters that captures {m} "
                              "and performs the following steps when called:", 1)
        r.bound = {m}
        pending = r.bind(evaluation, 2)
        r.expect(f"Return ? DisposeResources({m}.[[Environment]].[[DisposableResourceStack]], {pending}).", 2)
        launch = "UseCleanupClosure"
    else:
        code = f"{m}.[[ECMAScriptCode]]"
        launch = "UseParseNode"
    r.expect(f"Perform AsyncBlockStart({cap}, {code}, {ctx}).", 1)
    r.expect("Return ~unused~.")
    r.finish()
    return Plan(bit(sync), launch)


def lower(text):
    env, method = rules(text)
    environment(env)
    return execute(method)


def render(original, candidate):
    require(original.sync == candidate.sync, "#4007 must preserve the HasTLA test")
    guard = {"false": "! m.has_tla", "true": "m.has_tla"}[original.sync]
    return f"""// Translated from tc39/ecma262@{draft.REVISION}, spec.html.
// © Ecma International. See LICENSE-ECMA. Regenerate with scripts/ecma-import/module_exit.py --write.
import self::module_exit_inputs;

namespace Module {{
    fn new_environment(outer: ℕ) → Environment<Registration::Stack> {{
        Environment::mk(DeclarativeEnvironment::mk(Some(outer), λ _ => None), λ _ => None, [])
    }}

    // The revised launch uses only the spec.html hunk from the closed,
    // unmerged tc39/ecma262#4007. Both paths use the pinned draft for
    // registration, disposal and async control.
    fn as_written → Launch {{ {original.launch} }}

    fn proposed → Launch {{ {candidate.launch} }}

    // The environment handle belongs to the module. Read its resource
    // stack after Evaluation, including on an abrupt completion.
    fn cleanup<S, F>(g: Runtime<S, F>, p: Async::Protocol, m: Linked<S, F>) → Async::Run<S, F> {{
        λ k => m.body(λ c t => Async::clean(g.cleanup, p, g.read(m.environment, t), c, k, t))
    }}

    fn launch<S, F>(rule: Launch, g: Runtime<S, F>, p: Async::Protocol, m: Linked<S, F>) → Async::Body<S, F> {{
        match rule {{
            UseParseNode => Parsed(m.body),
            UseCleanupClosure => Closure(λ _ => cleanup(g, p, m)),
        }}
    }}

    fn asynchronous<S, F>(
        rule: Launch,
        g: Runtime<S, F>,
        p: Async::Protocol,
        m: Linked<S, F>,
        cap: Async::Capability,
        s: S,
    ) → Report<S, F> {{
        let first := Async::start(g.cleanup.rt, cap, launch(rule, g, p, m), m.context, s);
        let result: Option<Result<Declaration::Token, Value>> := match first.result {{
            Some(Unused) => Some(Ok(Unused)),
            _ => None,
        }};
        Report::mk(first.transfer, result)
    }}

    fn exit<S, F>(f: Async::Frames<S, F>) → Async::Code<S, F> {{
        λ c t => match c.effect {{
            Normal(_) => Some(λ saved => Completed(Async::normal(Some(UnusedReply)), f.enter(saved, t))),
            Throwing(e) =>
                Some(λ saved => Completed(Statement::Record::mk(Throwing(Language(e)), c.target), f.enter(saved, t))),
            _ => None,
        }}
    }}

    fn outcome<S, F>(t: Async::Turn<S, F>) → Option<Result<Declaration::Token, Value>> {{
        match t {{
            Completed(c, _) => match c.effect {{
                Normal(Some(UnusedReply)) => Some(Ok(Unused)),
                Throwing(Language(e)) => Some(Err(e)),
                _ => None,
            }},
            _ => None,
        }}
    }}

    fn synchronous<S, F>(g: Runtime<S, F>, p: Async::Protocol, m: Linked<S, F>, s: S) → Report<S, F> {{
        let f := g.cleanup.rt.frames;
        let parent := f.current(s);
        let t: Async::Turn<S, F> := match cleanup(g, p, m, exit(f), f.enter(m.context, s)) {{
            None => FailedPremise,
            Some(back) => back(parent),
        }};
        Report::mk(t, outcome(t))
    }}

    fn execute<S, F>(
        rule: Launch,
        g: Runtime<S, F>,
        p: Async::Protocol,
        m: Linked<S, F>,
        cap: Option<Async::Capability>,
        s: S,
    ) → Report<S, F> {{
        if {guard} {{
            match cap {{
                None => synchronous(g, p, m, s),
                Some(_) => invalid,
            }}
        }} else {{
            match cap {{
                Some(c) => asynchronous(rule, g, p, m, c, s),
                None => invalid,
            }}
        }}
    }}
}}
"""


def translate(text):
    revised = proposal(text)
    original, candidate = lower(text), lower(revised)
    files = {OUTPUT: render(original, candidate), PROPOSAL: revised}

    def mapping(path, source, origins, plan):
        def target(rule):
            if rule.clause == NEW:
                return OUTPUT, "Module", {(): "new_environment"}
            paths = {(): "execute", **{(3, i): "synchronous" for i in range(2, 9)},
                     (3, 5): "cleanup", (3, 6): "cleanup", (3, 9): "outcome", (3, 9, 1): "exit",
                     (4, 2): "as_written"}
            if plan.launch == "UseCleanupClosure":
                paths.update({(4, 2): "proposed", (4, 2, 1): "cleanup", (4, 2, 2): "cleanup", (4, 3): "asynchronous"})
            return OUTPUT, "Module", paths

        return draft_steps.index(source, path, PINS[path][0], origins, rules(source), {}, files, target)

    return files, mapping(SNAPSHOT, text, ORIGINS, original), mapping(PROPOSAL, revised, PR_ORIGINS, candidate)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    draft_steps.arguments(parser)
    parser.add_argument("--proposal", action="store_true", help="show #4007's version in the source index")
    parser.add_argument("--check-pr", type=Path, nargs=2, metavar=("BASE", "HEAD"),
                        help="check the complete spec.html on both sides of #4007")
    args = parser.parse_args()
    raw = args.draft.read_bytes() if args.draft else None
    text = snapshot(raw)
    files, original, candidate = translate(text)
    if args.check_pr:
        base, head = (p.read_bytes() for p in args.check_pr)
        check_patch(base, head)
        draft_steps.check_locations(head, candidate)
    if args.proposal:
        draft_steps.check_locations(raw, original)
    summary = (f"Checked NewModuleEnvironment and ExecuteModule at {draft.REVISION} "
               "and the unmerged #4007 comparison.")
    draft_steps.report(args, None if args.proposal else raw, SNAPSHOT, text, files,
                       candidate if args.proposal else original, summary)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError) as error:
        sys.exit(str(error))
