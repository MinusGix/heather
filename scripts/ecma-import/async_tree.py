#!/usr/bin/env python3
"""Compare the pinned async rules with an independent ESMeta extraction."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from textwrap import dedent

import async_context as source
from probe_results import OUT, check_bundle
from structured import evaluation_production, require, unwrap
import tree_patterns as t

LANGUAGE = "an ECMAScript language value"
CONTEXT = "an Execution Context"
RUNNING = t.node("ReferenceExpression", ref=t.node("RunningExecutionContext"))
UNDEFINED = t.node("UndefinedLiteral")
EMPTY = t.node("EnumLiteral", name="empty")
UNUSED = t.node("EnumLiteral", name="unused")


def head(name, result, *args):
    params = [t.node("Param", name=x, ty=ty, kind=t.node("Normal")) for x, ty in args]
    return t.node("AbstractOperationHead", isHostDefined=False, name=name, params=params, retTy=result)


# ESMeta normalizes several types including the arity of the closure.
# The ecmarkup reader checks the original signature and arity separately.
HEADS = {
    "NormalCompletion": head("NormalCompletion", "a normal completiona Recordeither an ECMAScript language value, "
                             "an Abstract Closure, a math value, a grammar symbol, a Parse Node, or an enum value",
                             ("value", "any value except a Completion Record")),
    "ThrowCompletion": head("ThrowCompletion", "a throw completion", ("value", LANGUAGE)),
    "RunSuspendedContext": head("RunSuspendedContext", "either a normal completion containing either an ECMAScript "
                                "language value or ~unused~, or an abrupt completion", ("context", CONTEXT),
                                ("completionRecord", "completion record")),
    "RunCallerContext": head("RunCallerContext", "completion record", ("value", LANGUAGE + " or ~empty~")),
    "IsPromise": head("IsPromise", "a Boolean", ("arg", LANGUAGE)),
    "PromiseResolve": head("PromiseResolve", "either a normal completion containing an Object or a throw completion",
                           ("ctor", "an Object"), ("resolution", LANGUAGE)),
    "AsyncBlockStart": head("AsyncBlockStart", "~unused~", ("promiseCapability", "a Promise Capability Record"),
                            ("asyncBody", "an Abstract Closure or a Parse Node"), ("asyncContext", CONTEXT)),
    "Await": head("Await", "either a normal completion containing either an ECMAScript language value or ~empty~, "
                  "or a throw completion", ("arg", LANGUAGE)),
}


def literal(text):
    return t.node("StringLiteral", s=text, form=t.node("SyntaxLiteral"))


def items(*args):
    return t.node("ListExpression", form=t.node("LiteralSyntax", entries=list(args)))


def remove(name):
    return t.node("RemoveContextStep", context=t.variable(name), restoreTarget=t.node("StackTop"))


def assertion(condition):
    return t.node("AssertStep", cond=condition)


def prose(text, check=False):
    expr = t.node("YetExpression", str=text, block=None)
    if check:
        return assertion(t.node("ExpressionCondition", expr=expr))
    return t.node("YetStep", expr=expr)


def record(name):
    fields = [[t.field("Type"), t.node("EnumLiteral", name=name)],
              [t.field("Value"), t.read("value")], [t.field("Target"), EMPTY]]
    return t.steps(t.returns(t.node("RecordExpression", tname="Completion Record", fields=fields,
                                    form=t.node("SyntaxLiteral", prefix=None))))


def suspended():
    return t.steps(
        t.let("callerContext", RUNNING),
        t.node("SuspendStep", variable=t.variable("callerContext"), remove=False),
        t.node("PushContextStep", ref=t.variable("context")),
        prose('<emu-meta effects="user-code">Resume the suspended evaluation of _context_</emu-meta> passing '
              '_completionRecord_ as the result of the operation that suspended it. Let _result_ be the Completion '
              'Record passed by the resumed computation.'),
        prose("When we reach this step, _context_ has already been removed from the execution context stack "
              "and _callerContext_ is the running execution context again", True),
        t.returns(t.op("Completion", t.read("result"))))


def caller():
    return t.steps(
        t.let("genContext", RUNNING), remove("genContext"), t.let("callerContext", RUNNING),
        prose("Resume _callerContext_, passing NormalCompletion(_value_)."),
        t.node("NoteStep", note="The above step transfers control to _callerContext_ and pauses. The only way "
               "for it to un-pause and have control proceed to the subsequent steps in this algorithm is for "
               "_genContext_ to be resumed again, which might never happen."),
        assertion(t.pair(t.read("genContext"), RUNNING)),
        prose("Let _result_ be the Completion Record with which _genContext_ was just resumed."),
        t.returns(t.op("Completion", t.read("result"))))


def typed(var, ty, negative=False):
    return t.node("TypeCheckCondition", expr=t.read(var), negation=negative, ty=[ty])


def brand():
    missing = t.node("HasFieldCondition", ref=t.variable("arg"), negation=True, field=[t.field("PromiseState")],
                     form=t.node("InternalSlot"), tyOpt=None)
    return t.steps(t.guard(typed("arg", "an Object", True), t.returns(t.FALSE)),
                   t.guard(missing, t.returns(t.FALSE)), t.returns(t.TRUE))


def perform(expr):
    return t.node("PerformStep", expr=expr)


def resolve():
    x, ctor = t.read("resolution"), t.read("ctor")
    reuse = t.pair(t.op("SameValue", t.read("resolutionCtor"), ctor), t.TRUE)
    lookup = t.steps(t.let("resolutionCtor", t.op("? Get", x, literal("constructor"))),
                     t.guard(reuse, t.returns(x)))
    return t.steps(t.guard(t.pair(t.op("IsPromise", x), t.TRUE), lookup),
                   t.let("promiseCapability", t.op("? NewPromiseCapability", ctor)),
                   perform(t.op("? Call", t.read("promiseCapability", "Resolve"), UNDEFINED, items(x))),
                   t.returns(t.read("promiseCapability", "Promise")))


def closure(params, captures, body):
    return t.node("AbstractClosureExpression", params=list(map(t.variable, params)),
                  captured=list(map(t.variable, captures)), body=body)


def evaluation(var):
    return t.node("InvokeSyntaxDirectedOperationExpression", base=t.read(var), name="Evaluation", args=[],
                  prefix=None, tag=t.node("None"))


def settle(label, arg, effect=False):
    target = t.Choice(label, tuple((t.read("promiseCapability", name), name.lower()) for name in ("Resolve", "Reject")))
    call = t.node("InvokeAbstractOperationExpression", name="Call", args=[target, UNDEFINED, items(arg)],
                  tag=t.node("AfterCall", c="effects") if effect else t.node("None"))
    return perform(t.abrupt("!", call))


def start():
    result, arg = t.read("result"), t.read("result", "Value")
    invoke = t.node("InvokeAbstractClosureExpression", ref=t.variable("asyncBody"), args=[])
    body = t.guard(
        typed("asyncBody", "a Parse Node"),
        t.steps(t.let("result", t.op("Completion", evaluation("asyncBody")))),
        t.steps(assertion(typed("asyncBody", "an Abstract Closure")), t.let("result", t.op("Completion", invoke))))
    other = t.guard(t.predicate(result, "Return"), t.steps(settle("explicit", arg, True)),
                    t.steps(assertion(t.predicate(result, "Throw")), settle("failure", arg)))
    send = t.guard(t.predicate(result, "Normal"), t.steps(settle("implicit", UNDEFINED)), other)
    send["IfStep"]["elseConfig"]["ElseConfig"]["comma"] = False  # Else if
    anchor = "step-asyncblockstart-return-undefined"
    code = t.steps(
        t.let("acAsyncContext", RUNNING), body,
        prose("If we return here, the async function either threw an exception or performed an implicit or "
              "explicit return; all awaiting is done", True),
        remove("acAsyncContext"), send, t.let("callerContext", RUNNING),
        prose("Resume _callerContext_, passing NormalCompletion(~unused~)."),
        prose("This step is never reached", True), anchors={6: anchor})
    return t.steps(
        t.let("closure", closure([], ["promiseCapability", "asyncBody"], code)),
        t.node("SetEvaluationStateStep", context=t.variable("asyncContext"), func=t.variable("closure"), args=[]),
        t.let("result", t.op("! RunSuspendedContext", t.read("asyncContext"), t.op("NormalCompletion", EMPTY))),
        assertion(t.pair(result, UNUSED)),
        t.node("NoteStep", note="The possible sources of _result_ values are Await or, if the async function doesn't "
               f'await anything, step <emu-xref href="#{anchor}"></emu-xref> above.'),
        t.returns(UNUSED))


def reaction(name, v, handler):
    message = t.Choice(handler, tuple((t.op(tag + "Completion", t.read(v)), tag)
                                      for tag in ("Normal", "Throw")))
    body = t.steps(
        perform(t.op("Completion", t.op("RunSuspendedContext", t.read("asyncContext"), message))),
        t.node("NoteStep", note="The Completion Record returned by RunSuspendedContext is intentionally ignored."),
        t.returns(t.op("NormalCompletion", UNDEFINED)))
    return (t.let(name, closure([v], ["asyncContext"], body)),
            t.let(handler, t.op("CreateBuiltinFunction", t.read(name), t.node("DecimalMathValueLiteral", n=1),
                                literal(""), items())))


def wait():
    intrinsic = t.node("IntrinsicExpression", intr=t.node("Intrinsic", base="Promise", props=[]))
    value = t.Choice("handoff", ((EMPTY, "None"), (UNUSED, "Some(UnusedReply)"),
                                 (UNDEFINED, "Some(Language(Undefined))")))
    return t.steps(
        t.let("asyncContext", RUNNING), t.let("promise", t.op("? PromiseResolve", intrinsic, t.read("arg"))),
        *reaction("fulfilledClosure", "value", "onFulfilled"), *reaction("rejectedClosure", "reason", "onRejected"),
        perform(t.op("PerformPromiseThen", t.read("promise"), t.read("onFulfilled"), t.read("onRejected"))),
        t.returns(t.op("? RunCallerContext", value)))


def cover():
    def nt(symbol):
        return t.node("NonterminalLiteral", ordinal=None, name=symbol, flags=[], hasArticle=False)
    return t.steps(t.let("expr", t.node("CoveredByExpression", code=nt("CoverAwaitExpressionAndAwaitUsingDeclarationHead"),
                                        rule=nt("AwaitExpression"))),
                   t.returns(t.abrupt("?", evaluation("expr"))))


def expression():
    return t.steps(t.let("exprRef", t.abrupt("?", t.syntax("UnaryExpression"))),
                   t.let("value", t.op("? GetValue", t.read("exprRef"))),
                   t.returns(t.op("? Await", t.read("value"))))


FORMS = {
    source.COVER: ("UnaryExpression[8,0].Evaluation",
                   "UnaryExpression : [+Await] CoverAwaitExpressionAndAwaitUsingDeclarationHead #awaitusingcover", cover),
    source.EXPRESSION: ("AwaitExpression[0,0].Evaluation", "AwaitExpression : `await` UnaryExpression", expression),
}
PATTERNS = {"NormalCompletion": lambda: record("normal"), "ThrowCompletion": lambda: record("throw"),
            "RunSuspendedContext": suspended, "RunCallerContext": caller,
            "IsPromise": brand, "PromiseResolve": resolve, "AsyncBlockStart": start, "Await": wait}


def extract(rule, obj, grammar):
    require(tuple(dedent(obj["code"]).strip().splitlines()) == rule.steps, f"ESMeta read a different {rule.name}")
    if rule.production:
        _, production, pattern = FORMS[rule.production]
        require(evaluation_production(obj["head"], grammar) == production,
                f"expected {production} in the extracted grammar")
    else:
        t.project(obj["head"], HEADS[rule.name])
        pattern = PATTERNS[rule.name]
    return t.project(obj["body"], pattern())


def equations(found):
    # Use the tags from the JSON handlers and calls directly. No ecmarkup
    # lowering or corrected protocol is used to generate the equations.
    def deliver(label, var):
        return {"Normal": f"normal(Some({var}))", "Throw": f"thrown({var})"}[found[label]]

    return f"""import async_context;
namespace Async {{
    theorem tree_normal<A>(x: Option<A>): normal(x) = Statement::Record::mk(Normal(x), None) {{ Refl() }}

    theorem tree_throw(x: Value): thrown(x) = Statement::Record::mk(Throwing(x), None) {{ Refl() }}

    theorem tree_brand<S>(p: Promises<S>, x: Value, s: S):
        is_promise(p, x, s) = match x {{ Object(id) => p.state_slot(id, s), _ => false, }}
    {{ Refl() }}

    theorem tree_alloc<S>(p: Promises<S>, id: ℕ, x: Value):
        fresh(p, id, x) = p.create(id).bind(λ c =>
            p.vm.call(Object(c.resolve), Undefined, Some([x])).bind(λ _ => Eval::pure(c.promise)))
    {{ Refl() }}

    theorem tree_key: ctor_key = StringKey(JSString::ascii("constructor")) {{ Refl() }}

    theorem tree_resolve<S>(p: Promises<S>, ctor, id: ℕ, s: S):
        promise_resolve(p, ctor, Object(id)).run(s) = if is_promise(p, Object(id), s) {{
            p.vm.ops.get_object(id, ctor_key).bind(λ c =>
                if c.same_value(Object(ctor)) {{ Eval::pure(id) }} else {{ fresh(p, ctor, Object(id)) }}).run(s)
        }} else {{ fresh(p, ctor, Object(id)).run(s) }}
    {{ Refl() }}

    theorem tree_protocol: draft = Protocol::mk(false, {found['handoff']}) {{ Refl() }}

    theorem tree_switch<S, F>(f: Frames<S, F>, ctx: F, k: Code<S, F>, c: Statement::Record<Value>, s: S):
        suspended(f, ctx, k, c, s) = match k(c, f.enter(ctx, s)) {{
            None => FailedPremise,
            Some(back) => back(f.current(s)),
        }}
    {{ Refl() }}

    theorem tree_parent<S, F>(f: Frames<S, F>, id: ℕ, h: Handlers<F>, k: Code<S, F>, s: S):
        caller(f, draft, draft.signal, id, h, k, s) = Some(λ parent =>
            Waiting(normal({found['handoff']}), f.enter(parent, s), id, h, resume_handler(f, h, k)))
    {{ Refl() }}

    theorem tree_handlers<F>(rt: Builtin::Runtime, ctx: F):
        handlers(rt, ctx) = Handlers::mk(
            Arg::anonymous(rt, Handler::mk(ctx, λ x => {deliver('onFulfilled', 'x')}), 1),
            Arg::anonymous(rt, Handler::mk(ctx, λ y => {deliver('onRejected', 'y')}), 1))
    {{ Refl() }}

    theorem tree_wait<S, F>(rt: Runtime<S, F>, x: Value, k: Code<S, F>, s: S):
        wait(rt, draft, x, k, s) = match promise_resolve(rt.promises, rt.promises.intrinsic, x).run(s) {{
            (Err(e), t) => k(thrown(e), t),
            (Ok(id), t) => {{
                let h := handlers(rt.builtins, rt.frames.current(s));
                caller(rt.frames, draft, {found['handoff']}, id, h, k, rt.register(id, h, t))
            }},
        }}
    {{ Refl() }}

    theorem tree_settle<S, F>(rt: Runtime<S, F>, cap: Capability, c: Statement::Record<Value>, s: S):
        settle(rt, cap, c, s) = match c.effect {{
            Normal(_) => Some(notify(rt, cap.{found['implicit']}, Undefined, s)),
            Returning(x) => Some(notify(rt, cap.{found['explicit']}, x, s)),
            Throwing(e) => Some(notify(rt, cap.{found['failure']}, e, s)),
            _ => None,
        }}
    {{ Refl() }}

    theorem tree_notify<S, F>(rt: Runtime<S, F>, id: ℕ, x: Value, s: S, f: F):
        notify(rt, id, x, s, f) = match rt.promises.vm.call(Object(id), Undefined, Some([x])).run(rt.frames.enter(f, s)) {{
            (Err(_), _) => FailedPremise,
            (Ok(_), t) => Completed(normal(Some(UnusedReply)), rt.frames.enter(f, t)),
        }}
    {{ Refl() }}

    theorem tree_start<S, F>(rt: Runtime<S, F>, cap: Capability, b: Body<S, F>, ctx: F, s: S):
        let k := settle(rt, cap);
        let t := suspended(rt.frames, ctx, λ _ => match b {{
            Parsed(eval) => eval(k), Closure(call) => call((), k),
        }}, normal(None), s);
        start(rt, cap, b, ctx, s) = Step::mk(t, returned(t))
    {{ Refl() }}

    theorem tree_cover<S, F, C>(node: C, child: C → Run<S, F>): cover(node, child) = child(node) {{ Refl() }}

    theorem tree_expr<S, F>(rt: Runtime<S, F>, a: Declaration::Expression<S, F → Turn<S, F>>, k: Code<S, F>):
        expression(rt, draft, a, k) = a(λ ref => Declaration::propagate(rt.promises.vm.ops.get_value(ref),
            λ item => wait(rt, draft, item.value, k), k), k)
    {{ Refl() }}
}}
"""


def compare(directory, replay):
    grammar = (directory / "grammar").read_text()
    found = {}
    rules = source.rules(source.snapshot())
    for rule in rules:
        name = FORMS[rule.production][0] if rule.production else rule.name
        obj = unwrap(json.loads((directory / "algos-json" / (name + ".json")).read_text()), "Algorithm")
        found.update(extract(rule, obj, grammar))
    OUT.mkdir(exist_ok=True, parents=True)
    path = OUT / "async_tree.hthr"
    path.write_text(equations(found), encoding="utf-8")
    check_bundle(path, replay)
    print(f"Compared {len(rules)} original rules and {sum(len(r.steps) for r in rules)} steps. "
          "Seven YetExpression nodes use exact prose. The local changes for #3435 are separate.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="logs/extract for the draft pin")
    parser.add_argument("--replay", action="store_true", help="also replay in both Rust kernels")
    args = parser.parse_args()
    try:
        compare(args.directory, args.replay)
    except (OSError, ValueError, KeyError, subprocess.SubprocessError) as error:
        sys.exit(str(error))


if __name__ == "__main__":
    main()
