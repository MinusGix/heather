"""Block, handler and cleanup retain their whole completion across suspensions."""
from dataclasses import dataclass, field

from iterator_model import Saved, check_links
from references import Reader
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
    r.expect("Return ~empty~.")
    r.finish()
    return Plan(rule.name, f"""namespace Statement {{
    fn {rule.name}<S, R> → Run<S, R> {{ λ k s => k(Record::mk(Normal(None), None), s) }}
}}""")


def sequence(rule):
    r = Reader(rule)
    left = r.bind("? Evaluation of |StatementList|")
    after = {r.index: {left: "Value|Empty"}}
    right = r.bind("Completion(Evaluation of |StatementListItem|)")
    after[r.index] = {right: "Completion"}
    r.expect(f"Return ? UpdateEmpty({right}, {left}).")
    r.finish()
    plan = Plan(rule.name, """namespace Statement {
    fn sequence<S, R>(prefix, item: Run<S, R>) → Run<S, R> {
        λ k s => prefix(
            λ prior t => match prior.effect {
                Normal(x) => item(λ c u => k(c.update_empty(x), u), t),
                _ => k(prior, t),
            },
            s,
        )
    }
}""", after)
    check_links(rule, plan)
    return plan


def read(rule):
    if rule.key == (schema.UPDATE, ""):
        return update(rule)
    if rule.production not in schema.PRODUCTIONS.get(rule.clause, {}):
        raise ValueError("expected a statement or UpdateEmpty")
    if rule.name in ("empty_block", "empty_statement"):
        return empty(rule)
    if rule.name == "sequence":
        return sequence(rule)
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


def compare(rule):
    plan = read(rule)
    prefix, _, fn = plan.name.rpartition("::")
    candidate = (prefix + "::" if prefix else "") + "candidate_" + fn
    params = "<A>" if rule.clause == schema.UPDATE else "<S, R>"
    code = plan.code.replace("fn " + plan.name + "<", "fn " + candidate + "<")
    return code.replace("c.update_empty(", "c.candidate_update_empty(") + f"""

namespace Statement {{
    theorem {fn}_agrees{params}: {candidate}{params} = {plan.name}{params} {{ Refl() }}
}}"""
