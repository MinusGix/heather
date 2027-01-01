#!/usr/bin/env python3
"""Compare registration and disposal with an independent JSON extraction."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
from textwrap import dedent

import disposal
import draft
import registration
import registration_tree
import resource_declaration
import resource_declaration_tree
import statement_schema as schema
import statement_tree
from probe_results import OUT, check_bundle
from source import read_algorithms
from structured import evaluation_production, require, unwrap
import tree_patterns as t


def header():
    result = ("either a normal completion containing either an ECMAScript language value or ~empty~, "
              "or an abrupt completion")
    params = [t.node("Param", name=name, ty=ty, kind=t.node("Normal")) for name, ty in (
        ("disposableResourceStack", "a List of Disposable Resource Records"),
        ("completion", result),
    )]
    return t.node("AbstractOperationHead", isHostDefined=False, name="DisposeResources", params=params, retTy=result)


def hidden(label, value):
    def literal(name):
        return t.node("StringLiteral", s=name, form=t.node("SyntaxLiteral"))

    key = t.Choice(label, tuple((literal(k), k) for k in ("error", "suppressed")))
    call = t.op("CreateNonEnumerableDataPropertyOrThrow", t.read("error"), key, t.read(value))
    return t.node("PerformStep", expr=call)


def tree():
    """Every node is structured, including both checks of [[Type]]."""
    result, pending = t.read("result"), t.read("outputCompletion")
    value = t.read("result", "Value")
    wrap = t.steps(
        t.assign("result", value),
        t.let("suppressed", t.read("outputCompletion", "Value")),
        t.let("error", t.node("ErrorObjectLiteral", name="SuppressedError")),
        hidden("first", "result"),
        hidden("second", "suppressed"),
        t.assign("outputCompletion", t.op("ThrowCompletion", t.read("error"))),
    )
    save = t.guard(t.predicate(pending, "Throw"), wrap, t.steps(t.assign("outputCompletion", result)))
    sync = t.pair(t.read("kind"), t.node("EnumLiteral", name="sync-dispose"))
    asynchronous = t.pair(t.read("kind"), t.node("EnumLiteral", name="async-dispose"))
    call = t.steps(
        t.let("result", t.op("Completion", t.op("Call", t.read("method"), t.read("value")))),
        t.guard(t.compound(t.predicate(result, "Normal"), "And", asynchronous), t.steps(
            t.assign("result", t.op("Completion", t.op("Await", value))),
            t.assign("hasAwaited", t.bit("settled")),
        )),
        t.guard(t.predicate(result, "Throw"), t.steps(save)),
    )
    absent = t.steps(
        t.node("AssertStep", cond=asynchronous),
        t.assign("needsAwait", t.bit("absent")),
        t.node("NoteStep", note="This indicates that either *undefined* or *null* was the initialized value of an "
               "`await using` declaration or was passed to `AsyncDisposableStack.prototype.use`."),
    )
    undefined = t.node("UndefinedLiteral")
    barrier = t.node("PerformStep", expr=t.op("! Await", undefined))
    due = t.compound(t.pair(t.read("needsAwait"), t.TRUE), "And", t.pair(t.read("hasAwaited"), t.FALSE))
    body = t.steps(
        t.let("value", t.read("resource", "ResourceValue")),
        t.let("kind", t.read("resource", "Kind")),
        t.let("method", t.read("resource", "DisposeMethod")),
        t.guard(t.compound(sync, "And", due), t.steps(barrier, t.assign("needsAwait", t.bit("reset")))),
        t.guard(t.pair(t.read("method"), undefined, negative=True), call, absent),
    )
    return t.steps(
        t.let("needsAwait", t.bit("need")),
        t.let("hasAwaited", t.bit("wait")),
        t.let("outputCompletion", t.read("completion")),
        t.node("ForEachStep", ty=None, variable=t.variable("resource"), expr=t.read("disposableResourceStack"),
               forward=False, body=body),
        t.guard(due, t.steps(barrier)),
        t.node("NoteStep", note="At this point _disposableResourceStack_ will never be used again. The contents "
               "of _disposableResourceStack_ can be discarded in implementations, such as by garbage collection."),
        t.returns(t.abrupt("?", pending)),
    )


def equations(head, body):
    t.project(head, header())
    bits = t.project(body, tree())
    return f"""

// Equations recovered from ESMeta's structured DisposeResources.
namespace Disposal {{
    theorem initial<M>(xs: List<Resource<M>>, c: Completion):
        dispose(xs, c) = walk(xs.rev(), Progress::mk({bits['need']}, {bits['wait']}, c))
    {{ Refl() }}

    theorem iteration<M>(x: Resource<M>, xs: List<Resource<M>>, p: Progress):
        walk([x, ..xs], p) = step(walk(xs), x, p)
    {{ Refl() }}

    theorem final<M>(p: Progress):
        walk<M>([], p) =
            if p.needs && ! p.awaited {{ AwaitUndefined(ExitDisposal(p.output)) }} else {{ ExitDisposal(p.output) }}
    {{ Refl() }}

    theorem absent_method<M>(k: Rest<M>, p: Progress):
        step(k, EmptyAsync, p) = k(p with {{ needs = {bits['absent']} }})
    {{ Refl() }}

    theorem synchronous<M>(k: Rest<M>, p: Progress, obj: Option<ℕ>, m: M):
        step(k, Registered(SyncDispose, obj, m), p) =
            if p.needs && ! p.awaited {{
                AwaitUndefined(invoke(k, p with {{ needs = {bits['reset']} }}, SyncDispose, m, obj))
            }} else {{
                invoke(k, p, SyncDispose, m, obj)
            }}
    {{ Refl() }}

    theorem asynchronous<M>(k: Rest<M>, p: Progress, obj: Option<ℕ>, m: M):
        step(k, Registered(AsyncDispose, obj, m), p) = invoke(k, p, AsyncDispose, m, obj)
    {{ Refl() }}

    fn Responds<M>(p: Program<M>, m: M, obj: Option<ℕ>, expect: Result<Value, Value> → Program<M>) → Sort {{
        let value := match obj {{
            Some(id) => Object(id),
            None => Undefined,
        }};
        match p {{
            InvokeDispose(n, v, next) => n = m ∧ v = value ∧ ∀ r: Result<Value, Value>, next(r) = expect(r),
            _ => False,
        }}
    }}

    theorem direct<M>(k: Rest<M>, p: Progress, obj: Option<ℕ>, m: M):
        Responds(invoke(k, p, SyncDispose, m, obj), m, obj, save(k, p))
    {{
        ⟨Refl(), match obj {{ _ => Refl(), }}, λ r => match r {{ _ => Refl(), }}⟩
    }}

    theorem after_call<M>(k: Rest<M>, p: Progress, obj: Option<ℕ>, m: M):
        Responds(invoke(k, p, AsyncDispose, m, obj), m, obj, λ r => match r {{
            Ok(v) => AwaitDispose(v, λ result => save(k, p with {{ awaited = {bits['settled']} }}, result)),
            Err(x) => save(k, p, Err(x)),
        }})
    {{
        ⟨Refl(), match obj {{ _ => Refl(), }}, λ r => match r {{ _ => Refl(), }}⟩
    }}

    theorem success<M>(k: Rest<M>, p: Progress, v: Value): save(k, p, Ok(v)) = k(p) {{ Refl() }}

    theorem throwing<M>(k: Rest<M>, p: Progress, x: Value):
        save(k, p, Err(x)) = match p.output.effect {{
            Throwing(y) => Suppress(Fields::mk(StringKey(JSString::ascii("{bits['first']}")), x,
                StringKey(JSString::ascii("{bits['second']}")), y),
                λ id => k(p with {{ output = Statement::Record::mk(Throwing(Object(id)), None) }})),
            _ => k(p with {{ output = Statement::Record::mk(Throwing(x), None) }}),
        }}
    {{
        rw(save);
        match p.output.effect {{ _ => Refl(), }}
    }}
}}
"""


def environment():
    record = t.node("RecordExpression", tname="Declarative Environment Record", fields=[],
                    form=t.node("TextWithNoElement", prefix="a new", postfix="containing no bindings"))
    empty = t.node("ListExpression", form=t.node("EmptyList", isNewUsed=True, typeDesc=None))
    return t.steps(t.let("envRecord", record), t.assign("envRecord", t.read("outerEnv"), "OuterEnv"),
                   t.assign("envRecord", empty, "DisposableResourceStack"), t.returns(t.read("envRecord")))


def block_equations(env, body, grammar):
    arg = ("outerEnv", "an Environment Record or *null*", "Normal")
    t.project(env["head"], registration_tree.header("NewDeclarativeEnvironment", [arg],
                                                  "a Declarative Environment Record"))
    t.project(env["body"], environment())
    require(evaluation_production(body["head"], grammar) == schema.NONEMPTY, "wrong draft block target")
    t.project(body["body"], statement_tree.block(resources=True))
    return """
namespace Statement {
    theorem draft_tree_entry<S>(q: Chunk<S>, s: Running<S, Registration::Stack>):
        let t := resource_level(q, s);
        t = enter(q, [], s) ∧ t.slots(s.next) = []
    {
        ⟨Refl(), { rw(resource_level, enter, install, same_self); Refl() }⟩
    }

    theorem draft_tree_block<S, R>(
        q: Chunk<S>, d: Disposal::Driver<Registration::Method, Running<S, Registration::Stack>, R>,
        body: Items → Run<Running<S, Registration::Stack>, R>,
        k: Next<Running<S, Registration::Stack>, R>, s: Running<S, Registration::Stack>,
    ):
        resource_block(q, d, body, k, s) =
            body(q.items, λ c t => Disposal::interpret(d, Disposal::dispose(t.slots(s.next), c),
                λ result u => k(result, u with { lexical = s.lexical }), t), enter(q, [], s))
    {
        Refl()
    }
}
"""


def definitions(text, corrections):
    # ESMeta read the unedited source. When an edit is active, include the
    # original definitions in one module, importing only their inputs.
    if not corrections:
        return "import registration;\nimport disposal;\nimport resource_blocks;\nimport resource_declarations;\n"
    raw, _ = disposal.translate(text, ())
    modules = {path.stem for path in raw}
    imports = {}
    blocks = []
    for code in raw.values():
        def dependency(match):
            name = match[1]
            if name not in modules:
                imports[name] = f"import {name};\n"
            return ""

        blocks.append(re.sub(r"^import self::(\w+);\n", dependency, code, flags=re.M))
    return "".join(imports.values()) + "\n" + "\n".join(blocks)


def compare(directory, replay):
    summary = (directory / "summary").read_text()
    require(re.match(rf"^- version: {draft.REVISION}(?:\s|$)", summary), "expected ESMeta logs for the draft pin")
    text = disposal.snapshot()
    generated, _ = disposal.translate(text)
    for path, code in generated.items():
        require(code == path.read_text(), f"regenerate {path.name}")
    rule, = read_algorithms(text, headers=disposal.HEADERS, productions={})

    def algorithm(source, file=None):
        data = (directory / "algos-json" / ((file or source.name) + ".json")).read_text()
        obj = unwrap(json.loads(data), "Algorithm")
        require(tuple(dedent(obj["code"]).strip().splitlines()) == source.steps,
                f"ESMeta read a different {source.name}")
        return obj

    obj = algorithm(rule)
    sources = registration.rules(text)
    proof = definitions(text, disposal.CORRECTIONS) + equations(obj["head"], obj["body"])
    proof += registration_tree.equations(*map(algorithm, sources))
    env, body = disposal.block_rules(text)
    tree = algorithm(body, "Block[0,1].Evaluation")
    grammar = (directory / "grammar").read_text()
    proof += block_equations(algorithm(env), tree, grammar)
    targets = resource_declaration_tree.targets(grammar)
    declarations = resource_declaration.rules(text)
    for decl in declarations:
        alt = targets[decl.production]
        proof += resource_declaration_tree.witness(decl, alt, algorithm(decl, alt.target))
    OUT.mkdir(exist_ok=True, parents=True)
    path = OUT / "disposal_tree.hthr"
    path.write_text(proof, encoding="utf-8")
    check_bundle(path, replay)
    if disposal.CORRECTIONS:
        print("Compared the unedited draft only. See disposal.py --show for the separate corrections.")
    print("BindingList uses exact prose at its derived child. The remaining declaration steps are structured.")
    for operation in (rule, *sources, env, body, *declarations):
        print(f"{operation.name}: header, {len(operation.steps)} steps and interaction equations agree.")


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
