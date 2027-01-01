"""Read lexical declaration operands, branches and completion markers in ESMeta."""
from structured import require
from tree_patterns import abrupt, guard, let, node, op, pair, project, read, returns, steps, syntax, TRUE


def perform(expr):
    return node("PerformStep", expr=expr)


def initializer():
    return (let("rhs", abrupt("?", syntax("Initializer"))),
            let("value", op("? GetValue", read("rhs"))))


def operand(name):
    flag = op("IsAnonymousFunctionDefinition",
              node("NonterminalLiteral", ordinal=None, name="Initializer", flags=[], hasArticle=False))
    named = syntax("Initializer", "NamedEvaluation", read(name))
    return (let(name, syntax("BindingIdentifier", "StringValue", prefix="the")),
            let("lhs", op("! ResolveBinding", read(name))),
            guard(pair(flag, TRUE), steps(let("value", abrupt("?", named))), steps(*initializer())))


def pattern(env):
    current = node("Access", base=node("RunningExecutionContext"), name="LexicalEnvironment",
                   kind=node("Component", hasPostfix=False), form=node("Apo", desc=None))
    bind = syntax("BindingPattern", "BindingInitialization", read("value"), read(env))
    return (*initializer(), let(env, node("ReferenceExpression", ref=current)), returns(abrupt("?", bind)))


def bare():
    name = syntax("BindingIdentifier", "StringValue")
    return (let("lhs", op("! ResolveBinding", name)),
            perform(op("! InitializeReferencedBinding", read("lhs"), node("UndefinedLiteral"))))


def witness(rule, body):
    empty = returns(node("EnumLiteral", name="empty"))
    prefix = perform(abrupt("?", syntax("BindingList")))
    if rule.name == "lexical_declaration":
        project(body, steps(prefix, empty))
        return """namespace Declaration {
    theorem tree_declaration<S, R>(xs: Step<S, R>, k: Exit<S, R>, s: S):
        lexical_declaration(xs, k, s) = xs(λ _ t => k(Statement::Record::mk(Normal(None), None), t), k, s)
    { Refl() }
}"""
    if rule.name == "comma_binding":
        project(body, steps(prefix, returns(abrupt("?", syntax("LexicalBinding")))))
        return """namespace Declaration {
    theorem tree_comma<S, R>(xs, x: Step<S, R>, pass: Pass<S, Token, R>, k: Exit<S, R>, s: S):
        comma_binding(xs, x, pass, k, s) = xs(λ _ t => x(pass, k, t), k, s)
    { Refl() }
}"""
    if rule.name == "bare_binding":
        project(body, steps(*bare(), empty))
        return """namespace Declaration {
    theorem tree_bare<S, R>(
        q: Site<S>, id: Names::BindingIdentifier, pass: Pass<S, Token, R>, k: Exit<S, R>, s, t: S,
        base: EnvironmentMethods<S>, strict: Bool,
        hit: Binding::resolve(q.running(s), Names::spelling(id), Omitted, q.code, q.global).run(s)
            = (Ok(Binding(base, Names::spelling(id), strict)), t),
    ): bare_binding(q, id, pass, k, s) =
        insist(base.initialize_binding(Names::spelling(id), Undefined), λ _ => pass(Empty), t) {
        rw(bare_binding, insist, hit);
        Refl()
    }
}"""
    if rule.name == "pattern_binding":
        project(body, steps(*pattern("env")))
        return """namespace Declaration {
    theorem tree_pattern<S, R>(q: Site<S>, e: Expression<S, R>, bind: Value → Binding::Chain<S> → Child<S, Unit, R>,
        pass: Pass<S, Token, R>, k: Exit<S, R>, s: S,
    ): pattern_binding(q, e, bind, pass, k, s) = e(λ x t =>
        propagate(q.ops.get_value(x), λ read u => bind(read.value, q.running(u), λ _ => pass(Unused), k, u), k, t), k, s)
    { Refl() }
}"""
    require(rule.name == "value_binding", "unexpected lexical binding")
    project(body, steps(*operand("bindingId"),
                        perform(op("! InitializeReferencedBinding", read("lhs"), read("value"))), empty))
    return """namespace Declaration {
    theorem tree_value<S, R>(
        q: Site<S>, id: Names::BindingIdentifier, rhs: Initializer<S, R>,
        pass: Pass<S, Token, R>, k: Exit<S, R>, s, t: S, base: EnvironmentMethods<S>, strict: Bool,
        hit: Binding::resolve(q.running(s), Names::spelling(id), Omitted, q.code, q.global).run(s)
            = (Ok(Binding(base, Names::spelling(id), strict)), t),
    ):
        let name := Names::spelling(id);
        let put := λ (v: Value) => insist(base.initialize_binding(name, v), λ _ => pass(Empty));
        value_binding(q, id, rhs, pass, k, s) = match rhs {
            AnonymousFunction(make) => make(name, λ obj => put(Object(obj)), k, t),
            Ordinary(eval) => eval(λ x => propagate(q.ops.get_value(x), λ read => put(read.value), k), k, t),
        }
    {
        rw(value_binding, insist, hit);
        match rhs { _ => Refl() }
    }
}"""


def reference(rule, body):
    suffix = ""
    if rule.name == "reference_name":
        arg = syntax("Identifier", "StringValue")
        suffix, value = ", name: JSString", "name"
    else:
        word = rule.production.split(" : ")[1].strip("`")
        require(word in ("yield", "await"), "unsupported identifier reference")
        arg = node("StringLiteral", s=word, form=node("SyntaxLiteral"))
        value = f'JSString::ascii("{word}")'
    project(body, steps(returns(op("? ResolveBinding", arg))))
    return f"""namespace Declaration {{
    theorem tree_{rule.name}<S>(q: Site<S>{suffix}, s: S):
        {rule.name}(q{', name' if suffix else ''}).run(s) =
        Binding::resolve(q.running(s), {value}, Omitted, q.code, q.global).run(s)
    {{ Refl() }}
}}"""
