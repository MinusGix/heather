#!/usr/bin/env python3
"""Check both ExecuteModule calls against independent ESMeta trees."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from textwrap import dedent

import async_tree as control
import module_exit
from probe_results import OUT, check_bundle
from structured import require, unwrap
import tree_patterns as t

METHOD = "Record[SourceTextModuleRecord].ExecuteModule"


def header():
    return t.node("ConcreteMethodHead", concMethodName="ExecuteModule",
                  receiver=t.node("Param", name="module", ty="a Source Text Module Record", kind=t.node("Normal")),
                  params=[t.node("Param", name="capability", ty="a Promise Capability Record", kind=t.node("Optional"))],
                  retTy="either a normal completion containing ~unused~ or a throw completion")


def environment():
    empty = t.node("RecordExpression", tname="Module Environment Record", fields=[],
                   form=t.node("TextWithNoElement", prefix="a new", postfix="containing no bindings"))
    stack = t.node("ListExpression", form=t.node("EmptyList", isNewUsed=True, typeDesc=None))
    return t.steps(t.let("envRecord", empty), t.assign("envRecord", t.read("outerEnv"), "OuterEnv"),
                   t.assign("envRecord", stack, "DisposableResourceStack"), t.returns(t.read("envRecord")))


def evaluate():
    code = t.node("InvokeSyntaxDirectedOperationExpression", base=t.read("module", "ECMAScriptCode"),
                  name="Evaluation", args=[], prefix=None, tag=t.node("None"))
    return t.let("result", t.op("Completion", code))


def synchronous():
    pending = t.read("result")
    call = t.op("DisposeResources", t.read("env", "DisposableResourceStack"), pending)
    return t.steps(
        control.assertion(t.predicate(t.read("capability"), "Present", True)),
        t.let("env", t.read("module", "Environment")),
        t.node("SuspendStep", variable=None, remove=False),
        t.node("PushContextStep", ref=t.variable("moduleContext")),
        evaluate(), t.assign("result", t.op("Completion", call)),
        t.node("SuspendStep", variable=t.variable("moduleContext"), remove=True),
        t.node("ResumeTopContextStep"),
        t.guard(t.predicate(pending, "Abrupt"), t.steps(t.returns(t.abrupt("?", pending)))))


def asynchronous(closure):
    steps = [control.assertion(control.typed("capability", "a Promise Capability Record"))]
    if closure:
        field = t.node("Access", base=t.ref("module", "Environment"), name="DisposableResourceStack",
                       kind=t.node("Field"), form=t.node("Dot"))
        call = t.op("? DisposeResources", t.node("ReferenceExpression", ref=field), t.read("result"))
        body = t.steps(evaluate(), t.returns(call))
        steps.append(t.let("closure", control.closure([], ["module"], body)))
        arg = t.read("closure")
    else:
        arg = t.read("module", "ECMAScriptCode")
    return t.steps(*steps, control.perform(t.op("AsyncBlockStart", t.read("capability"), arg, t.read("moduleContext"))))


def execute(closure):
    guard = t.pair(t.read("module", "HasTLA"), t.bit("sync"))
    return t.steps(
        control.prose("_module_ has been linked and declarations in its module environment have been instantiated", True),
        t.let("moduleContext", t.read("module", "Context")),
        t.guard(guard, synchronous(), asynchronous(closure)),
        t.returns(control.UNUSED))


def plan(obj):
    t.project(obj["head"], header())
    # Both alternatives are closed, disjoint patterns. Check the
    # exact argument and, if present, the closure's capture list.
    try:
        result = t.project(obj["body"], execute(False))
        return result["sync"], "UseParseNode"
    except ValueError:
        result = t.project(obj["body"], execute(True))
        return result["sync"], "UseCleanupClosure"


def read(directory, text):
    def algorithm(name, rule):
        file = directory / "algos-json" / (name + ".json")
        obj = unwrap(json.loads(file.read_text()), "Algorithm")
        require(tuple(dedent(obj["code"]).strip().splitlines()) == rule.steps, f"ESMeta read a different {name}")
        return obj

    new, method = module_exit.rules(text)
    env = algorithm("NewModuleEnvironment", new)
    t.project(env["head"], control.head("NewModuleEnvironment", "a Module Environment Record",
                                       ("outerEnv", "a Global Environment Record")))
    t.project(env["body"], environment())
    return plan(algorithm(METHOD, method))


def equations(label, branch):
    sync, call = branch
    guard = {"true": "m.has_tla", "false": "! m.has_tla"}[sync]
    code = {"UseParseNode": "Parsed(m.body)", "UseCleanupClosure": "Closure(λ _ => cleanup(g, p, m))"}[call]
    return f"""
    theorem tree_{label}_arg<S, F>(g: Runtime<S, F>, p: Async::Protocol, m: Linked<S, F>):
        launch({label}, g, p, m) = {code}
    {{ Refl() }}

    theorem tree_{label}_exit<S, F>(
        g: Runtime<S, F>, p: Async::Protocol, m: Linked<S, F>, cap: Option<Async::Capability>, s: S,
    ): execute({label}, g, p, m, cap, s) = if {guard} {{
        match cap {{
            None => synchronous(g, p, m, s),
            Some(_) => invalid,
        }}
    }} else {{
        match cap {{
            Some(c) => asynchronous({label}, g, p, m, c, s),
            None => invalid,
        }}
    }} {{ Refl() }}
"""


COMMON = """import module_exit;
namespace Module {
    theorem tree_new(outer: ℕ):
        new_environment(outer) = Environment::mk(DeclarativeEnvironment::new(Some(outer)), λ _ => None, [])
    { Refl() }

    theorem tree_cleanup<S, F>(
        g: Runtime<S, F>, p: Async::Protocol, m: Linked<S, F>, k: Async::Code<S, F>, s: S,
    ): cleanup(g, p, m, k, s) = m.body(λ c t => Disposal::interpret(
        Async::driver(g.cleanup, p), Disposal::dispose(g.read(m.environment, t), c), k, t), s)
    { Refl() }

    theorem tree_restore<S, F>(f: Async::Frames<S, F>, e: Value, t: S):
        exit(f, Async::thrown(e), t) = Some(λ caller =>
            Completed(Statement::Record::mk(Throwing(Language(e)), None), f.enter(caller, t)))
    { Refl() }

    theorem tree_normal<S, F>(t: S):
        let turn: Async::Turn<S, F> := Completed(Async::normal(Some(UnusedReply)), t);
        outcome(turn) = Some(Ok(Unused))
    { Refl() }

    theorem tree_throw<S, F>(e: Value, t: S):
        let turn: Async::Turn<S, F> := Completed(Statement::Record::mk(Throwing(Language(e)), None), t);
        outcome(turn) = Some(Err(e))
    { Refl() }

    theorem tree_sync<S, F>(g: Runtime<S, F>, p: Async::Protocol, m: Linked<S, F>, s: S):
        let f := g.cleanup.rt.frames;
        synchronous(g, p, m, s).transfer = match cleanup(g, p, m, exit(f), f.enter(m.context, s)) {
            None => FailedPremise,
            Some(k) => k(f.current(s)),
        }
    { Refl() }

    theorem tree_async<S, F>(
        rule: Launch, g: Runtime<S, F>, p: Async::Protocol, m: Linked<S, F>, c: Async::Capability, s: S,
    ): asynchronous(rule, g, p, m, c, s).transfer =
        Async::start(g.cleanup.rt, c, launch(rule, g, p, m), m.context, s).transfer
    { Refl() }

    theorem tree_sync_result<S, F>(g: Runtime<S, F>, p: Async::Protocol, m: Linked<S, F>, s: S):
        synchronous(g, p, m, s).result = outcome(synchronous(g, p, m, s).transfer)
    { Refl() }

    theorem tree_async_result<S, F>(
        rule: Launch, g: Runtime<S, F>, p: Async::Protocol, m: Linked<S, F>, c: Async::Capability, s: S,
    ): asynchronous(rule, g, p, m, c, s).result =
        match Async::start(g.cleanup.rt, c, launch(rule, g, p, m), m.context, s).result {
            Some(Unused) => Some(Ok(Unused)),
            _ => None,
        }
    { Refl() }
"""


def compare(directory, proposal, replay):
    text = module_exit.snapshot()
    proof = COMMON + equations("as_written", read(directory, text))
    if proposal:
        proof += equations("proposed", read(proposal, module_exit.proposal(text)))
    OUT.mkdir(exist_ok=True, parents=True)
    file = OUT / "module_exit_tree.hthr"
    file.write_text(proof + "}\n", encoding="utf-8")
    check_bundle(file, replay)
    print("Checked the 21 draft steps." + (" Checked the 24 steps on the #4007 head." if proposal else ""))
    print("The assertion about linking and instantiation uses exact prose in each tree.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="logs/extract for the draft pin")
    parser.add_argument("--proposal", type=Path, help="logs/extract at the #4007 head")
    parser.add_argument("--replay", action="store_true", help="also replay in both Rust kernels")
    args = parser.parse_args()
    try:
        compare(args.directory, args.proposal, args.replay)
    except (OSError, ValueError, KeyError, subprocess.SubprocessError) as error:
        sys.exit(str(error))


if __name__ == "__main__":
    main()
