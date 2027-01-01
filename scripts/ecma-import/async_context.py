#!/usr/bin/env python3
"""Translate the control transfers between Await and AsyncBlockStart."""
import argparse
from dataclasses import dataclass, replace
import re
import sys

import async_emit
import draft
import draft_steps
import generator_resume
from references import Reader
from source import DIRECTORY, PARAMETER, Correction, clauses, correct, locate_edits, read_algorithms
from structured import require
from tc39_proposal import read_pin

NORMAL = "sec-normalcompletion"
THROW = "sec-throwcompletion"
RESUME = generator_resume.DRAFT_ID
CALLER = "sec-runcallercontext"
EVALUATE = "sec-async-function-definitions-runtime-semantics-evaluation"
BRAND = "sec-ispromise"
PROMISE = "sec-promise-resolve"
START = "sec-asyncblockstart"
AWAIT = "await"

ORIGINS = {NORMAL: 4060, THROW: 4075, RESUME: 12172, CALLER: 12193, EVALUATE: 25816,
           BRAND: 50654, PROMISE: 51177, START: 52474, AWAIT: 52512}
SNAPSHOT = DIRECTORY / "async-draft.html"
PINS = {SNAPSHOT: (draft.REVISION, draft.SPEC_SHA256,
                   "b1e78cab7d2cb0c5a9a6821e12fa12543f34c2a6c83d25cde8d977c89c35b9b6")}
OUTPUT = DIRECTORY / "async_context.hthr"
RESOLUTION = DIRECTORY / "promise_resolve.hthr"
VALUE = "an ECMAScript language value"
EMPTY = VALUE + " or ~empty~"
HEADERS = {
    NORMAL: "NormalCompletion ( _value_: any value except a Completion Record, ): a normal completion",
    THROW: f"ThrowCompletion ( _value_: {VALUE}, ): a throw completion",
    RESUME: generator_resume.DRAFT_HEADER,
    CALLER: f"RunCallerContext ( _value_: {EMPTY}, ): a Completion Record",
    BRAND: f"IsPromise ( _arg_: {VALUE}, ): a Boolean",
    PROMISE: (f"PromiseResolve ( _ctor_: an Object, _resolution_: {VALUE}, ): "
              "either a normal completion containing an Object or a throw completion"),
    START: ("AsyncBlockStart ( _promiseCapability_: a PromiseCapability Record, "
            "_asyncBody_: a Parse Node or an Abstract Closure with no parameters, "
            "_asyncContext_: an execution context, ): ~unused~"),
    AWAIT: f"Await ( _arg_: {VALUE}, ): either a normal completion containing either {EMPTY}, or a throw completion",
}
COVER = "UnaryExpression : CoverAwaitExpressionAndAwaitUsingDeclarationHead"
EXPRESSION = "AwaitExpression : `await` UnaryExpression"
PRODUCTIONS = {EVALUATE: {
    "AsyncFunctionExpression : `async` `function` BindingIdentifier? `(` FormalParameters `)` `{` AsyncFunctionBody `}`": None,
    COVER: "Evaluation",
    EXPRESSION: "Evaluation",
}}


def excerpt(text, revision):
    notice = f"<!-- Excerpts from tc39/ecma262@{revision}, spec.html. © Ecma International. See LICENSE-ECMA. -->"
    parts = clauses(text, ORIGINS)
    return "\n\n".join([notice, *(parts[k] for k in ORIGINS)]) + "\n"


def snapshot(raw=None):
    return read_pin(PINS, SNAPSHOT, raw, excerpt)


def rules(text):
    for key, body in clauses(text, HEADERS).items():
        require(re.fullmatch(rf'<emu-clause id="{key}" (?:oldids="[^"]+" )?type="abstract operation">',
                             body.strip().splitlines()[0]), f"{key}: expected an abstract operation")
    return read_algorithms(text, headers=HEADERS, productions=PRODUCTIONS,
                           syntax={EVALUATE: "Runtime Semantics: Evaluation"})


# The local experiment changes two contracts at once. Check the original
# step and the original parameter domain before permitting either edit.
WIDEN = VALUE + ", ~empty~, or ~unused~"
REASON = "tc39/ecma262#3435 (local experiment): match the normal result expected by AsyncBlockStart."
EDIT = Correction(AWAIT, "", "1. Return ? RunCallerContext(~empty~).",
                  "1. Return ? RunCallerContext(~unused~).", REASON, path=(8,))


def amend(original):
    revised = correct(original, (EDIT,))
    caller, = [r for r in revised if r.clause == CALLER]
    require(caller.header.count(EMPTY) == 1, "expected the original RunCallerContext parameter type")
    new = replace(caller, header=caller.header.replace(EMPTY, WIDEN))
    return [new if r is caller else r for r in revised]


def completion(rule, tag):
    r = Reader(rule)
    r.expect("Return Completion Record { [[Type]]: ~" + tag + "~, [[Value]]: " + r.names["_value_"]
             + ", [[Target]]: ~empty~ }.")
    r.finish()


def remove(r, ctx, depth):
    r.expect(f"Remove {ctx} from the execution context stack and restore the execution context "
             "that is at the top of the execution context stack as the running execution context.", depth)


def caller(rule):
    r = Reader(rule)
    value = r.names["_value_"]
    domain = rule.header.partition(f"{value}: ")[2].removesuffix(", ): a Completion Record")
    require(domain in (EMPTY, WIDEN), "unknown RunCallerContext argument type")
    saved = r.bind("the running execution context")
    remove(r, saved, 0)
    parent = r.bind("the running execution context")
    r.expect(f"Resume {parent}, passing NormalCompletion({value}).")
    r.expect(f"NOTE: The above step transfers control to {parent} and pauses. The only way for it to un-pause "
             f"and have control proceed to the subsequent steps in this algorithm is for {saved} to be resumed "
             "again, which might never happen.")
    r.expect(f"Assert: {saved} is the running execution context.")
    result = r.bind(f"the Completion Record with which {saved} was just resumed")
    r.expect(f"Return Completion({result}).")
    r.finish()
    return domain == WIDEN


def resolve(brand, rule):
    r = Reader(brand)
    arg = r.names["_arg_"]
    r.expect(f"If {arg} is not an Object, return *false*.")
    r.expect(f"If {arg} does not have a [[PromiseState]] internal slot, return *false*.")
    r.expect("Return *true*.")
    r.finish()

    r = Reader(rule)
    ctor, x = r.names["_ctor_"], r.names["_resolution_"]
    r.expect(f"If IsPromise({x}) is *true*, then")
    found, key = r.match(r"Let (" + PARAMETER.pattern + r") be \? Get\(" + re.escape(x)
                         + r', \*"([A-Za-z]+)"\*\)\.', 1)
    require(found not in r.bound, "shadowed constructor")
    r.expect(f"If SameValue({found}, {ctor}) is *true*, return {x}.", 1)
    cap = r.bind(f"? NewPromiseCapability({ctor})")
    r.expect(f"Perform ? Call({cap}.[[Resolve]], *undefined*, « {x} »).")
    r.expect(f"Return {cap}.[[Promise]].")
    r.finish()
    return key


def reaction(r, ctx):
    # The parameter is local to one of the two unary closures.
    closure, param = r.match(r"Let (" + PARAMETER.pattern + r") be a new Abstract Closure with parameters \(("
                             + PARAMETER.pattern + r")\)" + re.escape(f" that captures {ctx} and performs the "
                                                                    "following steps when called:"))
    require(closure not in r.bound and param != ctx, "shadowed reaction binding")
    r.bound.add(closure)
    kind, = r.match(re.escape(f"Perform Completion(RunSuspendedContext({ctx}, ")
                    + r"(Normal|Throw)" + re.escape(f"Completion({param})))."), 1)
    r.expect("NOTE: The Completion Record returned by RunSuspendedContext is intentionally ignored.", 1)
    r.expect("Return NormalCompletion(*undefined*).", 1)
    fun = r.bind(f'CreateBuiltinFunction({closure}, 1, *""*, « »)')
    return fun, kind


def wait(rule):
    r = Reader(rule)
    ctx = r.bind("the running execution context")
    promise = r.bind(f'? PromiseResolve(%Promise%, {r.names["_arg_"]})')
    a, b = reaction(r, ctx), reaction(r, ctx)
    actions = dict([a, b])
    first, second = r.match(re.escape(f"Perform PerformPromiseThen({promise}, ")
                            + "(" + PARAMETER.pattern + "), (" + PARAMETER.pattern + r")\)\.")
    require({first, second} == actions.keys(), "expected both reaction functions")
    signal, = r.match(r"Return \? RunCallerContext\((~empty~|~unused~|\*undefined\*)\)\.")
    r.finish()
    return (actions[first], actions[second]), signal


def evaluation(cover, rule):
    r = Reader(cover)
    expr = r.bind("the |AwaitExpression| that is covered by |CoverAwaitExpressionAndAwaitUsingDeclarationHead|")
    r.expect(f"Return ? Evaluation of {expr}.")
    r.finish()
    r = Reader(rule)
    ref = r.bind("? Evaluation of |UnaryExpression|")
    value = r.bind(f"? GetValue({ref})")
    r.expect(f"Return ? Await({value}).")
    r.finish()


def settlement(r, cap, argument, *, user_code=False):
    start, end = ('<emu-meta effects="user-code">', "</emu-meta>") if user_code else ("", "")
    field, = r.match(re.escape(f"Perform ! {start}Call({cap}.[[") + "(Resolve|Reject)"
                     + re.escape(f"]], *undefined*, « {argument} »){end}."), 2)
    return field.lower()


def start(rule):
    r = Reader(rule)
    cap, body, ctx = (r.names[n] for n in ("_promiseCapability_", "_asyncBody_", "_asyncContext_"))
    closure = r.bind_between("Let ", " be a new Abstract Closure with no parameters that captures "
                             f"{cap} and {body} and performs the following steps when called:")
    outer = r.bound.copy()
    r.bound = {cap, body}
    active = r.bind("the running execution context", 1)
    r.expect(f"If {body} is a Parse Node, then", 1)
    result = r.bind(f"Completion(Evaluation of {body})", 2)
    r.expect("Else,", 1)
    r.expect(f"Assert: {body} is an Abstract Closure with no parameters.", 2)
    r.expect(f"Let {result} be Completion({body}()).", 2)
    r.expect("Assert: If we return here, the async function either threw an exception or performed an implicit "
             "or explicit return; all awaiting is done.", 1)
    remove(r, active, 1)
    r.expect(f"If {result} is a normal completion, then", 1)
    normal = settlement(r, cap, "*undefined*")
    r.expect(f"Else if {result} is a return completion, then", 1)
    returned = settlement(r, cap, f"{result}.[[Value]]", user_code=True)
    r.expect("Else,", 1)
    r.expect(f"Assert: {result} is a throw completion.", 2)
    thrown = settlement(r, cap, f"{result}.[[Value]]")
    parent = r.bind("the running execution context", 1)
    anchor = "step-asyncblockstart-return-undefined"
    r.expect(f'[id="{anchor}"] Resume {parent}, passing NormalCompletion(~unused~).', 1)
    r.expect("Assert: This step is never reached.", 1)
    r.bound = outer
    r.expect(f"Set the code evaluation state of {ctx} such that when evaluation is resumed for that execution "
             f"context, {closure} will be called with no arguments.")
    result = r.bind(f"! RunSuspendedContext({ctx}, NormalCompletion(~empty~))")
    r.expect(f"Assert: {result} is ~unused~.")
    r.expect(f"NOTE: The possible sources of {result} values are Await or, if the async function doesn't await "
             f'anything, step <emu-xref href="#{anchor}"></emu-xref> above.')
    r.expect("Return ~unused~.")
    r.finish()
    return normal, returned, thrown


@dataclass(frozen=True)
class Plan:
    key: str
    actions: tuple[str, str]
    settlement: tuple[str, str, str]
    accepts_unused: bool
    signal: str


def lower(text, rules):
    ops = {r.clause: r for r in rules if not r.production}
    forms = {r.production: r for r in rules if r.production}
    completion(ops[NORMAL], "normal")
    completion(ops[THROW], "throw")
    generator_resume.require_helper(text)
    evaluation(forms[COVER], forms[EXPRESSION])
    actions, signal = wait(ops[AWAIT])
    return Plan(resolve(ops[BRAND], ops[PROMISE]), actions, start(ops[START]), caller(ops[CALLER]), signal)


# Longest matching prefix, including the nested closure bodies.
TARGETS = {
    NORMAL: {(): "normal"},
    THROW: {(): "thrown"},
    RESUME: {(): "suspended"},
    CALLER: {(): "caller", (6,): "resume_handler", (7,): "resume_handler", (8,): "resume_handler"},
    BRAND: {(): "is_promise"},
    PROMISE: {(): "promise_resolve", **{(i,): "fresh" for i in (2, 3, 4)}},
    START: {(): "start", (1,): "closure", (1, 4): "settle", (1, 5): "notify",
            **{(1, i): "settle" for i in (6, 7, 8)}, **{(1, i): "notify" for i in (9, 10, 11)},
            (4,): "check"},
    AWAIT: {(): "wait", **{(i,): "handlers" for i in (3, 4, 5, 6)},
            **{(i, 1): "resume_handler" for i in (3, 5)}, **{(i, 2): "callback" for i in (3, 5)},
            **{(i, 3): "callback" for i in (3, 5)}},
}


def translate(text, amended=False):
    original = rules(text)
    revised = amend(original)
    plan = lower(text, original)
    other = lower(text, revised)
    require(replace(plan, accepts_unused=other.accepts_unused, signal=other.signal) == other,
            "the local correction may only change the transfer marker and domain")
    generated = {RESOLUTION: async_emit.promise(plan), OUTPUT: async_emit.context(plan, other)}

    def target(rule):
        file = RESOLUTION if rule.clause in (BRAND, PROMISE) else OUTPUT
        if rule.clause == EVALUATE:
            return file, "Async", {(): {COVER: "cover", EXPRESSION: "expression"}[rule.production]}
        paths = TARGETS[rule.clause]
        if rule.clause == AWAIT:
            paths = {**paths, (8,): "amended" if amended else "draft"}
        return file, "Async", paths

    edits = locate_edits(original, (EDIT,)) if amended else {}
    index = draft_steps.index(text, SNAPSHOT, draft.REVISION, ORIGINS, original, edits, generated, target)
    if amended:
        caller, = [r for r in index["rules"] if r["clause"] == CALLER]
        rule, = [r for r in revised if r.clause == CALLER]
        caller["signature"] = {"after": rule.header, "reason": REASON}
    return generated, index


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    draft_steps.arguments(parser)
    parser.add_argument("--amended", action="store_true", help="show both local edits for #3435 in the index")
    args = parser.parse_args()
    raw = args.draft.read_bytes() if args.draft else None
    text = snapshot(raw)
    files, index = translate(text, args.amended)
    summary = (f"Checked {len(index['rules'])} rules for async control transfer and promise resolution "
               f"at {draft.REVISION} and the separate local experiment for #3435.")
    draft_steps.report(args, raw, SNAPSHOT, text, files, index, summary)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError) as error:
        sys.exit(str(error))
