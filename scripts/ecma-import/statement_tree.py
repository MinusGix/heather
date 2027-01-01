"""Project completion records and try continuations from ESMeta's trees."""
import declaration_tree
import statement_schema as schema
from tree_patterns import syntax as evaluate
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


def block(*, resources=False):
    lexical = node("Access", base=node("RunningExecutionContext"), name="LexicalEnvironment",
                   kind=node("Component", hasPostfix=False), form=node("Apo", desc=None))
    items = node("NonterminalLiteral", ordinal=None, name="StatementList", flags=[], hasArticle=False)
    env, saved = read("blockEnv"), read("oldEnv")
    close = ()
    if resources:
        stack = read("blockEnv", "DisposableResourceStack")
        call = op("DisposeResources", stack, read("blockValue"))
        close = (assign("blockValue", op("Completion", call)),)
    return steps(
        let("oldEnv", node("ReferenceExpression", ref=lexical)),
        let("blockEnv", op("NewDeclarativeEnvironment", saved)),
        node("PerformStep", expr=op("BlockDeclarationInstantiation", items, env)),
        node("SetStep", ref=lexical, expr=env),
        let("blockValue", child("StatementList")),
        *close,
        node("SetStep", ref=lexical, expr=saved),
        returns(abrupt("?", read("blockValue"))),
    )


BLOCK = """namespace Statement {
    theorem tree_block<S, A, R>(
        q: Chunk<S>, z: A, body: Items → Run<Running<S, A>, R>, k: Next<Running<S, A>, R>, s: Running<S, A>,
        t: BlockInit::State<S>,
        ready: BlockInit::instantiate(
            BlockInit::Context::mk(q.web, s.next, s.private_env, q.instantiate),
            Statements(q.items), BlockInit::State::mk(DeclarativeEnvironment::new(Some(s.lexical)), s.objects)) = Some(t),
    ): block(q, z, body, k, s) =
        body(q.items, λ c u => k(c, u with { lexical = s.lexical }),
            Running::mk(s.next, s.private_env, Succ(s.next),
                λ i => if i == s.next { Some(t.env) } else { s.records(i) },
                λ i => if i == s.next { z } else { s.slots(i) }, t.objects))
    {
        let ctx := BlockInit::Context::mk(q.web, s.next, s.private_env, q.instantiate);
        let ok := BlockInit::start(ctx, q.code, Statements(q.items), Some(s.lexical), s.objects, q.accepted);
        have eq := Option::some_inj(extracted(_, ok).symm.trans(ready));
        cong_fn(λ (x: BlockInit::State<S>) => body(q.items, λ c u => k(c, u with { lexical = s.lexical }),
            Running::mk(s.next, s.private_env, Succ(s.next),
                λ i => if i == s.next { Some(x.env) } else { s.records(i) },
                λ i => if i == s.next { z } else { s.slots(i) }, x.objects)), eq)
    }
}"""


def sequence(prefix="StatementList", item="StatementListItem"):
    return steps(
        let("sl", abrupt("?", evaluate(prefix))),
        let("s", child(item)),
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


def module_body():
    result = read("result")
    empty = pair(read("result", "Value"), node("EnumLiteral", name="empty"))
    return steps(
        let("result", child("ModuleItemList")),
        guard(compound(predicate(result, "Normal"), "And", empty), steps(returns(node("UndefinedLiteral")))),
        returns(abrupt("?", result)),
    )


MODULE = """namespace Statement {
    theorem tree_module_body<S, R>(body: Run<S, R>, k: Next<S, R>, s: S):
        module_body(body, k, s) = body(λ c t => match c.effect {
            Normal(None) => k(Record::mk(Normal(Some(Undefined)), None), t),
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
    if rule.clause == schema.REFERENCE:
        return declaration_tree.reference(rule, parsed["body"])
    if rule.clause == schema.LEXICAL:
        return declaration_tree.witness(rule, parsed["body"])
    if production == "ModuleBody : ModuleItemList":
        project(parsed["body"], module_body())
        return MODULE
    if production == "ModuleItemList : ModuleItemList ModuleItem":
        project(parsed["body"], sequence("ModuleItemList", "ModuleItem"))
        return SEQUENCE.replace("sequence", "module_sequence")
    if production in ("Block : `{` `}`", "EmptyStatement : `;`", "Module : [empty]", "ModuleItem : ImportDeclaration"):
        module = production == "Module : [empty]"
        project(parsed["body"], steps(returns(node("UndefinedLiteral") if module else node("EnumLiteral", name="empty"))))
        value = "Some(Undefined)" if module else "None"
        return f"""namespace Statement {{
    theorem tree_{rule.name}<S, R>(k: Next<S, R>, s: S):
        {rule.name}<S, R>(k, s) = k(Record::mk(Normal({value}), None), s)
    {{ Refl() }}
}}"""
    if production == schema.NONEMPTY:
        project(parsed["body"], block())
        return BLOCK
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
