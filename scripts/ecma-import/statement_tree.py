"""Project completion records and try continuations from ESMeta's trees."""
import statement_schema as schema
from structured import evaluation_production, require
from tree_patterns import abrupt, assign, compound, field, guard, let, node, op, pair, predicate, project, read, returns, steps


def update():
    c = read("completionRecord")
    filled = pair(read("completionRecord", "Value"), node("EnumLiteral", name="empty"), True)
    transfer = node("TypeCheckCondition", expr=c, negation=False, ty=["a return completion", "a throw completion"])
    fields = [[field(k), read("value") if k == "Value" else read("completionRecord", k)]
              for k in ("Type", "Value", "Target")]
    return steps(
        node("AssertStep", cond=compound(transfer, "Imply", filled)),
        guard(filled, returns(abrupt("?", c))),
        returns(node("RecordExpression", tname="Completion Record", fields=fields, form=node("SyntaxLiteral", prefix=None))),
    )


def evaluate(symbol, name="Evaluation", *args):
    base = node("NonterminalLiteral", ordinal=None, name=symbol, flags=[], hasArticle=False)
    call = node("InvokeSyntaxDirectedOperationExpression", base=base, name=name, args=list(args),
                prefix=None, tag=node("None"))
    return call


def child(symbol, name="Evaluation", *args):
    return op("Completion", evaluate(symbol, name, *args))


def attempt(catch, cleanup):
    items = [let("B", child("Block"))]
    prior = read("B")
    if catch:
        handler = child("Catch", "CatchClauseEvaluation", read("B", "Value"))
        items.append(guard(predicate(prior, "Throw"), let("C", handler), let("C", prior)))
        prior = read("C")
    if cleanup:
        items.append(let("F", child("Finally")))
        items.append(guard(predicate(read("F"), "Normal"), assign("F", prior)))
        prior = read("F")
    return steps(*items, returns(op("? UpdateEmpty", prior, node("UndefinedLiteral"))))


def matches(rule, candidates, grammar):
    # A block with no statements and a semicolon have the very same
    # algorithm. Match the grammar target even when the body is unique.
    lhs = rule.production.split(" : ")[0]
    found = []
    for name, parsed in candidates:
        head = parsed["head"].get("SyntaxDirectedOperationHead", {})
        if (head.get("methodName") == "Evaluation"
                and head.get("target", {}).get("Target", {}).get("lhsName") == lhs
                and evaluation_production(parsed["head"], grammar) == rule.production):
            found.append((name, parsed))
    return found


def sequence():
    return steps(
        let("sl", abrupt("?", evaluate("StatementList"))),
        let("s", child("StatementListItem")),
        returns(op("? UpdateEmpty", read("s"), read("sl"))),
    )


SEQUENCE = """namespace Statement {
    theorem tree_sequence<S, R>(a, b: Run<S, R>, k: Next<S, R>, s: S):
        sequence(a, b, k, s) = a(λ c t => match c.effect {
            Normal(o) => b(λ d u => k(d.update_empty(o), u), t),
            _ => k(c, t),
        }, s)
    { Refl() }
}"""


def witness(rule, parsed, grammar, prose):
    require(not prose, "unparsed completion steps")
    if rule.clause == schema.UPDATE:
        project(parsed["body"], update())
        return UPDATE
    production = evaluation_production(parsed["head"], grammar)
    require(production == rule.production, "different statement target")
    if production in ("Block : `{` `}`", "EmptyStatement : `;`"):
        project(parsed["body"], steps(returns(node("EnumLiteral", name="empty"))))
        return f"""namespace Statement {{
    theorem tree_{rule.name}<S, R>(k: Next<S, R>, s: S):
        {rule.name}<S, R>(k, s) = k(Record::mk(Normal(None), None), s)
    {{ Refl() }}
}}"""
    if production == "StatementList : StatementList StatementListItem":
        project(parsed["body"], sequence())
        return SEQUENCE
    symbols = production.split(" : ")[1].split()
    require(symbols[:2] == ["`try`", "Block"] and symbols[2:] in (["Catch"], ["Finally"], ["Catch", "Finally"]),
            "unsupported try production")
    catch, cleanup = "Catch" in symbols, "Finally" in symbols
    project(parsed["body"], attempt(catch, cleanup))
    return equation(rule.name, catch, cleanup)


def equation(name, catch, cleanup):
    # Inline the continuation at each branch, including the state
    # produced by Finally even when its normal result is discarded.
    inputs = {"body": "Run<S, R>"}
    if catch:
        inputs["handler"] = "Value → Run<S, R>"
    if cleanup:
        inputs["final"] = "Run<S, R>"
    params = ", ".join(f"{var}: {ty}" for var, ty in inputs.items())
    resume = "λ (c: Record<Value>) (t: S) => k(c.update_empty(Some(Undefined)), t)"
    if cleanup:
        resume = """λ (c: Record<Value>) (t: S) => final(λ f u => match f.effect {
                Normal(_) => k(c.update_empty(Some(Undefined)), u),
                _ => k(f.update_empty(Some(Undefined)), u),
            }, t)"""
    run = "resume"
    if catch:
        run = """λ b t => match b.effect {
                Throwing(x) => handler(x, resume, t),
                _ => resume(b, t),
            }"""
    return f"""namespace Statement {{
    theorem tree_{name}<S, R>({params}, k: Next<S, R>, s: S):
        let resume := {resume};
        {name}({', '.join(inputs)}, k, s) = body({run}, s)
    {{
        Refl()
    }}
}}"""


UPDATE = """namespace Statement {
    fn tree_fill<A>(old, value: Option<A>) → Option<A> {
        match old {
            Some(_) => old,
            None => value,
        }
    }

    theorem tree_update<A>(e: Effect<A>, target: Option<JSString>, value: Option<A>):
        let effect := match e {
            Normal(x) => Normal(tree_fill(x, value)),
            Breaking(x) => Breaking(tree_fill(x, value)),
            Continuing(x) => Continuing(tree_fill(x, value)),
            other => other,
        };
        Record::mk(e, target).update_empty(value) = Record::mk(effect, target)
    {
        match e {
            Normal(x) => match x { _ => Refl() },
            Breaking(x) => match x { _ => Refl() },
            Continuing(x) => match x { _ => Refl() },
            _ => Refl(),
        }
    }
}"""
