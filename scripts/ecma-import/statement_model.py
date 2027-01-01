"""Block, handler and cleanup retain their whole completion across suspensions."""
from dataclasses import dataclass, field

from iterator_model import Saved, check_links
from references import Reader
import declaration_model
import statement_schema as schema


@dataclass(frozen=True)
class Plan:
    name: str
    code: str
    after: dict = field(default_factory=dict)
    before: dict = field(default_factory=dict)
    unwrap: dict = field(default_factory=dict)


UPDATE = """namespace Statement {
    fn Record::update_empty<A>(c: Record<A>, value: Option<A>) → Record<A> {
        match c.effect {
            Normal(None) => c with { effect = Normal(value) },
            Breaking(None) => c with { effect = Breaking(value) },
            Continuing(None) => c with { effect = Continuing(value) },
            _ => c,
        }
    }
}"""


def update(rule):
    r = Reader(rule)
    c = r.names["_completionRecord_"]
    v = r.names["_value_"]
    # The assertion is enforced by the two non-optional payloads of Effect.
    r.expect(f"Assert: If {c} is either a return completion or a throw completion, "
             f"then {c}.[[Value]] is not ~empty~.")
    r.expect(f"If {c}.[[Value]] is not ~empty~, return ? {c}.")
    r.expect(f"Return Completion Record {{ [[Type]]: {c}.[[Type]], [[Value]]: {v}, [[Target]]: {c}.[[Target]] }}.")
    r.finish()
    plan = Plan("Record::update_empty", UPDATE, unwrap={2: Saved(c, (0,))})
    check_links(rule, plan, parameter="_completionRecord_")
    return plan


def empty(rule):
    r = Reader(rule)
    module = rule.name == "empty_module"
    r.expect("Return *undefined*." if module else "Return ~empty~.")
    r.finish()
    value = "Some(Undefined)" if module else "None"
    return Plan(rule.name, f"""namespace Statement {{
    fn {rule.name}<S, R> → Run<S, R> {{ λ k s => k(Record::mk(Normal({value}), None), s) }}
}}""")


def sequence(rule):
    r = Reader(rule)
    module = rule.clause == schema.MODULE
    prefix, item = ("ModuleItemList", "ModuleItem") if module else ("StatementList", "StatementListItem")
    left = r.bind(f"? Evaluation of |{prefix}|")
    after = {r.index: {left: "Value|Empty"}}
    right = r.bind(f"Completion(Evaluation of |{item}|)")
    after[r.index] = {right: "Completion"}
    r.expect(f"Return ? UpdateEmpty({right}, {left}).")
    r.finish()
    # Both grammars select this same three-step program. The
    # independent tree equation expands it at each production.
    code = """namespace Statement {
    fn module_sequence<S, R> → Run<S, R> → Run<S, R> → Run<S, R> { sequence }
}""" if module else """namespace Statement {
    fn sequence<S, R>(prefix, item: Run<S, R>) → Run<S, R> {
        λ k s => prefix(
            λ prior t => match prior.effect {
                Normal(x) => item(λ c u => k(c.update_empty(x), u), t),
                _ => k(prior, t),
            },
            s,
        )
    }
}"""
    plan = Plan(rule.name, code, after)
    check_links(rule, plan)
    return plan


def module_body(rule):
    r = Reader(rule)
    result = r.bind("Completion(Evaluation of |ModuleItemList|)")
    after = {r.index: {result: "Completion"}}
    saved = Saved(result, (r.index,))
    r.expect(f"If {result} is a normal completion and {result}.[[Value]] is ~empty~, then")
    r.expect("Return *undefined*.", 1)
    r.expect(f"Return ? {result}.")
    r.finish()
    plan = Plan(rule.name, """namespace Statement {
    fn module_body<S, R>(items: Run<S, R>) → Run<S, R> {
        λ k s => items(
            λ c t => match c.effect {
                Normal(None) => k(Record::mk(Normal(Some(Undefined)), None), t),
                _ => k(c, t),
            },
            s,
        )
    }
}""", after, unwrap={r.index: saved})
    check_links(rule, plan)
    return plan


BLOCK = """namespace Statement {
    fn enter<S, A>(chunk: Chunk<S>, initial: A, s: Running<S, A>) → Running<S, A> {
        let outer := Some(s.lexical);
        let env := DeclarativeEnvironment::new(outer);
        let ctx := BlockInit::Context::mk(chunk.web, s.next, s.private_env, chunk.instantiate);
        let code := BlockInit::Code::Statements(chunk.items);
        let made := BlockInit::instantiate(ctx, code, BlockInit::State::mk(env, s.objects));
        have ok := BlockInit::start(ctx, chunk.code, code, outer, s.objects, chunk.accepted);
        install(s, extract(made, ok), initial)
    }

    fn block<S, A, R>(chunk: Chunk<S>, initial: A, body: Items → Run<Running<S, A>, R>) → Run<Running<S, A>, R> {
        λ k s => {
            let old := s.lexical;
            let t := enter(chunk, initial, s);
            body(chunk.items, λ c u => k(c, u with { lexical = old }), t)
        }
    }
}"""


RESOURCES = """namespace Statement {
    fn resource_level<S>(q: Chunk<S>, s: Running<S, Registration::Stack>) → Running<S, Registration::Stack> {
        enter(q, [], s)
    }

    fn resource_block<S, R>(
        q: Chunk<S>,
        d: Disposal::Driver<Registration::Method, Running<S, Registration::Stack>, R>,
        body: Items → Run<Running<S, Registration::Stack>, R>,
    ) → Run<Running<S, Registration::Stack>, R> {
        λ k s => {
            let old := s.lexical;
            let t := resource_level(q, s);
            let finish := λ (c: Record<Value>) (u: Running<S, Registration::Stack>) =>
                Disposal::interpret(d, Disposal::dispose(u.slots(t.lexical), c), λ r v => k(r, v with { lexical = old }), u);
            body(q.items, finish, t)
        }
    }
}"""


def block(rule, *, resources=False):
    if rule.key != (schema.BLOCK, schema.NONEMPTY):
        raise ValueError("expected a nonempty block")
    r = Reader(rule)
    current = "the running execution context's LexicalEnvironment"
    old = r.bind(current)
    after = {r.index: {old: "Environment"}}
    env = r.bind(f"NewDeclarativeEnvironment({old})")
    after[r.index] = {env: "DeclarativeEnvironment"}
    r.expect(f"Perform BlockDeclarationInstantiation(|StatementList|, {env}).")
    r.expect(f"Set {current} to {env}.")
    value = r.bind("Completion(Evaluation of |StatementList|)")
    after[r.index] = {value: "Completion"}
    if resources:
        r.expect(f"Set {value} to Completion(DisposeResources({env}.[[DisposableResourceStack]], {value})).")
        after[r.index] = {value: "Completion"}
    result = r.index
    r.expect(f"Set {current} to {old}.")
    r.expect(f"Return ? {value}.")
    r.finish()
    plan = Plan(rule.name, RESOURCES if resources else BLOCK, after, unwrap={r.index: Saved(value, (result,))})
    check_links(rule, plan)
    return plan


def read(rule, *, earlier=False):
    if rule.clause == schema.BOUND:
        return Plan("initialize_bound_name", *declaration_model.initialize(rule, earlier=earlier))
    if rule.key == (schema.UPDATE, ""):
        return update(rule)
    if rule.production not in schema.PRODUCTIONS.get(rule.clause, {}):
        raise ValueError("expected a statement or UpdateEmpty")
    if rule.clause == schema.EXPORT:
        return Plan(rule.name, *declaration_model.export(rule))
    if rule.clause == schema.REFERENCE:
        return Plan(rule.name, declaration_model.reference(rule))
    if rule.clause == schema.LEXICAL:
        return Plan(rule.name, *declaration_model.read(rule))
    if rule.name in ("empty_block", "empty_statement", "empty_module", "import_declaration"):
        return empty(rule)
    if rule.production == schema.NONEMPTY:
        return block(rule)
    if rule.name in ("sequence", "module_sequence"):
        return sequence(rule)
    if rule.name == "module_body":
        return module_body(rule)
    if rule.clause != schema.TRY:
        raise ValueError(f"unsupported statement {rule.production}")
    handler = " Catch" in rule.production
    cleanup = rule.production.endswith(" Finally")
    r = Reader(rule)
    prior = r.bind("Completion(Evaluation of |Block|)")
    after, before = {r.index: {prior: "Completion"}}, {}
    if handler:
        caught = r.bind_between(f"If {prior} is a throw completion, let ",
                                f" be Completion(CatchClauseEvaluation of |Catch| with argument {prior}.[[Value]]).")
        # Only the throwing arm can read a definite language value.
        before[r.index] = {prior: "ThrowCompletion"}
        after[r.index] = {prior: "Completion"}
        r.expect(f"Else, let {caught} be {prior}.")
        after[r.index] = {caught: "Completion"}
        prior = caught
    if cleanup:
        final = r.bind("Completion(Evaluation of |Finally|)")
        after[r.index] = {final: "Completion"}
        r.expect(f"If {final} is a normal completion, set {final} to {prior}.")
        prior = final
    r.expect(f"Return ? UpdateEmpty({prior}, *undefined*).")
    r.finish()
    plan = Plan(rule.name, lower(rule.name, handler, cleanup), after, before)
    check_links(rule, plan)
    return plan


def lower(name, handler, cleanup):
    # Build continuations from the last step back to the first. Each
    # receives the state at the point of completion, even on a throw.
    inputs = ["block: Run<S, R>"]
    if handler:
        inputs.append("handle: Value → Run<S, R>")
    if cleanup:
        inputs.append("cleanup: Run<S, R>")
    parts = [
        "namespace Statement {",
        f"    fn {name}<S, R>({', '.join(inputs)}) → Run<S, R> {{",
        "        λ k s => {",
        "            let finish := λ (c: Record<Value>) (t: S) => k(c.update_empty(Some(Undefined)), t);",
    ]
    resume = "finish"
    if cleanup:
        parts.extend([
            "            let clean := λ (c: Record<Value>) (t: S) => cleanup(",
            "                λ f u => match f.effect {",
            "                    Normal(_) => finish(c, u),",
            "                    _ => finish(f, u),",
            "                },",
            "                t,",
            "            );",
        ])
        resume = "clean"
    if handler:
        parts.extend([
            "            let caught := λ (b: Record<Value>) (t: S) => match b.effect {",
            f"                Throwing(x) => handle(x, {resume}, t),",
            f"                _ => {resume}(b, t),",
            "            };",
        ])
        resume = "caught"
    parts.extend([f"            block({resume}, s)", "        }", "    }", "}"])
    return "\n".join(parts)


def compare_resources(rule):
    # The draft also runs DisposeResources on a failed body. The release
    # agrees when no entries remain, for any observation of continuations
    # admitted by release_agrees, including finite suspension traces.
    code = block(rule, resources=True).code
    return code.replace("resource_level", "candidate_level").replace("resource_block", "candidate_block") + """

namespace Statement {
    theorem candidate_block_agrees<S, R>(
        rel: R → R → Sort, refl: ∀ r: R, rel(r, r),
        q: Chunk<S>, d: Disposal::Driver<Registration::Method, Level<S>, R>,
        body: Items → Run<Level<S>, R>, k: Next<Level<S>, R>, s: Level<S>,
        empty: LeavesEmpty(rel, body(q.items), s.next, enter(q, [], s)),
    ): rel(candidate_block(q, d, body, k, s), block(q, [], body, k, s)) {
        release_agrees(rel, refl, q, d, body, k, s, empty)
    }
}"""


def compare(rule, *, earlier=False):
    plan = read(rule, earlier=earlier)
    prefix, _, fn = plan.name.rpartition("::")
    candidate = (prefix + "::" if prefix else "") + "candidate_" + fn
    params = "<A>" if rule.clause == schema.UPDATE else "<S, R>"
    code = plan.code.replace("fn " + plan.name + "<", "fn " + candidate + "<")
    if rule.production == schema.NONEMPTY:
        params = "<S, A, R>"
        code = code.replace("fn enter<", "fn candidate_enter<").replace(":= enter(", ":= candidate_enter(")
    if rule.name == "module_sequence":
        code = code.replace("{ sequence }", "{ candidate_sequence }")
    if rule.clause == schema.EXPORT:
        code = code.replace("initialize_bound_name(", "candidate_initialize_bound_name(")
    if rule.clause == schema.REFERENCE:
        params = "<S>"
    namespace = "Declaration" if rule.clause in schema.DECLARATIONS else "Statement"
    return code.replace("c.update_empty(", "c.candidate_update_empty(") + f"""

namespace {namespace} {{
    theorem {fn}_agrees{params}: {candidate}{params} = {plan.name}{params} {{ Refl() }}
}}"""
