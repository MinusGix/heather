"""Project the grouped export targets and the two ways to initialize a name."""
import declaration_tree
import scope_grammar
import statement_schema as schema
import tree_patterns as t
from structured import require
from tree_patterns import abrupt, guard, let, node, op, pair, project, read, returns, steps, syntax


def targets():
    # The grammar has been checked by both BoundNames and the scope
    # reader. The two WithClause alternatives share the block for
    # NamedExports. Check each body, even though their raw text agrees.
    groups = {p: [] for p in schema.PRODUCTIONS[schema.EXPORT]}
    for case, alt in scope_grammar.cases("ExportDeclaration", "Evaluation"):
        key = schema.EXPORT_EMPTY if case in (schema.REEXPORT, schema.NAMED) else f"ExportDeclaration : {case}"
        require(key in groups, f"unhandled export production {case}")
        groups[key].append(alt)
    require(all(groups.values()), "missing export production")
    return groups


GROUPS = targets()
HEADS = {alt.target: alt for group in GROUPS.values() for alt in group}


def collect(found, name, obj):
    head = obj["head"].get("SyntaxDirectedOperationHead", {})
    target = (head.get("target") or {}).get("Target", {})
    if name not in HEADS and (head.get("methodName"), target.get("lhsName")) != ("Evaluation", "ExportDeclaration"):
        return
    require(name not in found and name in HEADS, f"unexpected export target {name}")
    alt = HEADS[name]
    expected = node("Target", lhsName=alt.node, idx=alt.index, subIdx=alt.sub)
    project(obj["head"], node("SyntaxDirectedOperationHead", target=expected, methodName=alt.method,
                              isStatic=False, withParams=[], retTy="unknown"))
    found[name] = obj


def initialization():
    name, value, env = map(read, ("name", "value", "environment"))
    method = node("Access", base=t.variable("environment"), name="InitializeBinding",
                  kind=node("Component", hasPostfix=False), form=node("Dot"))
    init = node("InvokeMethodExpression", access=method, args=[name, value], tag=node("None"))
    return steps(
        guard(pair(env, node("UndefinedLiteral"), True),
              steps(declaration_tree.perform(abrupt("!", init)), returns(node("EnumLiteral", name="unused")))),
        let("lhs", op("? ResolveBinding", name)),
        returns(op("? PutValue", read("lhs"), value)),
    )


def initialize(body):
    project(body, initialization())
    return """namespace Declaration {
    theorem tree_initialize_given<S, R>(
        q: Site<S>, name: JSString, v: Value, env: EnvironmentMethods<S>, done: Pass<S, Unit, R>, k: Exit<S, R>, s: S,
    ): initialize_bound_name(q, name, v, Some(env), done, k, s) = match env.initialize_binding(name, v).run(s) {
        (Ok(_), t) => done((), t),
        (Err(_), _) => None,
    } { Refl() }

    theorem tree_initialize_absent<S, R>(
        q: Site<S>, name: JSString, v: Value, done: Pass<S, Unit, R>, k: Exit<S, R>, s: S,
    ): initialize_bound_name(q, name, v, None, done, k, s) =
        match Binding::resolve(q.running(s), name, Omitted, q.code, q.global).run(s) {
            (Ok(ref), t) => propagate(q.ops.put_value(Located(ref), v), done, k, t),
            (Err(e), t) => k(Statement::Record::mk(Throwing(e), None), t),
        }
    { Refl() }
}"""


def string(value):
    return node("StringLiteral", s=value, form=node("SyntaxLiteral"))


def install():
    current = node("Access", base=node("RunningExecutionContext"), name="LexicalEnvironment",
                   kind=node("Component", hasPostfix=False), form=node("Apo", desc=None))
    init = op("? InitializeBoundName", string("*default*"), read("value"), read("env"))
    return let("env", node("ReferenceExpression", ref=current)), declaration_tree.perform(init)


def default():
    expr = "AssignmentExpression"
    nt = node("NonterminalLiteral", ordinal=None, name=expr, flags=[], hasArticle=False)
    named = syntax(expr, "NamedEvaluation", string("default"))
    return steps(
        guard(pair(op("IsAnonymousFunctionDefinition", nt), t.TRUE), steps(let("value", abrupt("?", named))),
              steps(let("rhs", abrupt("?", syntax(expr))), let("value", op("? GetValue", read("rhs"))))),
        *install(), returns(node("EnumLiteral", name="empty")),
    )


def class_export():
    names = syntax("ClassDeclaration", "BoundNames", prefix="the")
    return steps(
        let("value", abrupt("?", syntax("ClassDeclaration", "BindingClassDeclarationEvaluation"))),
        let("className", node("SoleElementExpression", list=names)),
        guard(pair(read("className"), string("*default*")), steps(*install())),
        returns(node("EnumLiteral", name="empty")),
    )


def witness(rule, alt, body, prose):
    require(not prose and alt in GROUPS[rule.production], "unexpected export algorithm")
    if alt.index <= 1:
        project(body, steps(returns(node("EnumLiteral", name="empty"))))
        return f"""namespace Declaration {{
    theorem tree_export_names_{alt.index}_{alt.sub}<S, R>(k: Statement::Next<S, R>, s: S):
        export_names(k, s) = k(Statement::Record::mk(Normal(None), None), s)
    {{ Refl() }}
}}"""
    if alt.index <= 4:
        symbol, = alt.children
        project(body, steps(returns(abrupt("?", syntax(symbol)))))
        return f"""namespace Declaration {{
    theorem tree_{rule.name}<S, R>(child: Statement::Run<S, R>): {rule.name}(child) = child {{ Refl() }}
}}"""
    if alt.index == 5:
        project(body, class_export())
        return """namespace Declaration {
    theorem tree_export_class<S, R>(
        q: Site<S>, d: Names::ClassDeclaration, make: Names::ClassDeclaration → Child<S, ℕ, R>,
        k: Exit<S, R>, s: S,
    ):
        let done := k(Statement::Record::mk(Normal(None), None));
        export_class(q, d, make, k, s) = make(d, λ o t => if Names::class_name(d) == Names::marker {
            insist(q.running(t).head.initialize_binding(Names::marker, Object(o)), λ _ => done, t)
        } else { done(t) }, k, s)
    { Refl() }
}"""
    require(alt.index == 6, "expected default expression")
    project(body, default())
    return """namespace Declaration {
    theorem tree_export_default<S, R>(q: Site<S>, rhs: Initializer<S, R>, k: Exit<S, R>, s: S):
        let finish := λ (v: Value) (t: S) => insist(q.running(t).head.initialize_binding(Names::marker, v),
            λ _ => k(Statement::Record::mk(Normal(None), None)), t);
        export_default(q, rhs, k, s) = match rhs {
            AnonymousFunction(make) => make(JSString::ascii("default"), λ obj => finish(Object(obj)), k, s),
            Ordinary(eval) => eval(λ x => propagate(q.ops.get_value(x), λ r => finish(r.value), k), k, s),
        }
    { match rhs { _ => Refl() } }
}"""
