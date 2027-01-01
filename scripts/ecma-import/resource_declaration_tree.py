"""Check BindingEvaluation targets and method calls against ESMeta."""
import bound_grammar
import declaration_tree as decl
import resource_declaration as schema
import syntax_grammar
from structured import require
from tree_patterns import FALSE, abrupt, guard, let, node, op, pair, project, read, returns, steps, syntax


def targets(grammar):
    syntax_grammar.definitions(enumerate(grammar.splitlines(), 1), schema.SHAPES, schema.heading)
    result = {}
    for symbol in schema.NODES:
        method = "BindingEvaluation" if symbol in ("BindingList", "LexicalBinding") else "Evaluation"
        for _, alt in bound_grammar.variants(symbol, schema.SHAPES[symbol], method):
            key = f"{symbol} : {alt.rhs}"
            require(key not in result, f"duplicate draft production {key}")
            result[key] = alt
    return result


def header(alt):
    target = node("Target", lhsName=alt.node, idx=alt.index, subIdx=alt.sub)
    params, result = [], "unknown"
    if alt.method == "BindingEvaluation":
        params = [node("Param", name="kind", ty="~async-dispose~, ~normal~, or ~sync-dispose~", kind=node("Normal"))]
        result = "either a normal completion containing ~unused~ or an abrupt completion"
    return node("SyntaxDirectedOperationHead", target=target, methodName=alt.method, isStatic=False,
                withParams=params, retTy=result)


def enum(name):
    return node("EnumLiteral", name=name)


def wrapper(kind):
    call = syntax("BindingList", "BindingEvaluation", enum(kind))
    return steps(decl.perform(abrupt("?", call)), returns(enum("empty")))


def binding(name):
    kind = read("kind")
    normal = node("AssertStep", cond=pair(kind, enum("normal")))
    unused = returns(enum("unused"))
    if name == "draft_comma_binding":
        # ESMeta leaves the derived, left-recursive child as prose.
        exact = "Perform ? BindingEvaluation of the derived |BindingList| with argument _kind_."
        first = node("YetStep", expr=node("YetExpression", str=exact, block=None))
        return steps(first, returns(abrupt("?", syntax("LexicalBinding", "BindingEvaluation", kind))))
    if name == "draft_pattern_binding":
        return steps(normal, *decl.pattern("envRecord"))
    if name == "draft_bare_binding":
        return steps(normal, *decl.bare(), unused)
    require(name == "draft_value_binding", "wrong BindingEvaluation production")
    resolved = pair(op("IsUnresolvableReference", read("lhs")), FALSE)
    declarative = node("TypeCheckCondition", expr=read("base"), negation=False, ty=["a Declarative Environment Record"])
    acquire = op("? AddDisposableResource", read("base", "DisposableResourceStack"), read("value"), kind)
    save = steps(node("AssertStep", cond=resolved), let("base", read("lhs", "Base")),
                 node("AssertStep", cond=declarative), decl.perform(acquire))
    write = op("? InitializeReferencedBinding", read("lhs"), read("value"))
    return steps(*decl.operand("name"), guard(pair(kind, enum("normal"), True), save), decl.perform(write), unused)


def witness(rule, alt, obj):
    require(rule.production == f"{alt.node} : {alt.rhs}", "wrong declaration target")
    project(obj["head"], header(alt))
    if alt.method == "Evaluation":
        kind, mode = {
            "LexicalDeclaration": ("normal", "Plain"),
            "UsingDeclaration": ("sync-dispose", "Using(g, SyncDispose)"),
            "AwaitUsingDeclaration": ("async-dispose", "Using(g, AsyncDispose)"),
        }[alt.node]
        project(obj["body"], wrapper(kind))
        ctx, arg = ("", "") if mode == "Plain" else ("g: Registration::Ledger<S>, ", "g, ")
        return f"""
namespace Declaration {{
    theorem tree_{rule.name}<S, R>({ctx}xs: Group<S, R>, k: Exit<S, R>, s: S):
        {rule.name}({arg}xs, k, s) =
        xs({mode}, λ _ t => k(Statement::Record::mk(Normal(None), None), t), k, s)
    {{ Refl() }}
}}
"""
    project(obj["body"], binding(rule.name))
    return EQUATIONS[rule.name]


EQUATIONS = {
    "draft_comma_binding": """
namespace Declaration {
    theorem tree_binding_list<S, R>(xs, x: Group<S, R>, m: Mode<S>, pass: Pass<S, Token, R>, k: Exit<S, R>, s: S):
        draft_comma_binding(xs, x, m, pass, k, s) = xs(m, λ _ t => x(m, pass, k, t), k, s)
    { Refl() }
}
""",
    "draft_bare_binding": """
namespace Declaration {
    theorem tree_draft_bare<S, R>(q: Site<S>, id: Names::BindingIdentifier, pass: Pass<S, Token, R>,
        k: Exit<S, R>, s: S, m: Mode<S>):
        draft_bare_binding(q, id, m, pass, k, s) = match m {
            Plain => insist(Binding::resolve(q.running(s), Names::spelling(id), Omitted, q.code, q.global),
                λ ref t => dispatch(ref, Undefined, λ init => insist(init, λ _ => pass(Unused), t)), s),
            Using(_, _) => None,
        }
    { match m { _ => Refl() } }
}
""",
    "draft_pattern_binding": """
namespace Declaration {
    theorem tree_draft_pattern<S, R>(
        q: Site<S>, e: Expression<S, R>, bind: Value → Binding::Chain<S> → Child<S, Unit, R>,
        pass: Pass<S, Token, R>, k: Exit<S, R>, s: S, m: Mode<S>,
    ): draft_pattern_binding(q, e, bind, m, pass, k, s) = match m {
        Plain => e(λ x t => propagate(q.ops.get_value(x),
            λ result u => bind(result.value, q.running(u), λ _ => pass(Unused), k, u), k, t), k, s),
        Using(_, _) => None,
    }
    { match m { _ => Refl() } }
}
""",
    "draft_value_binding": """
namespace Declaration {
    theorem tree_draft_value<S, R>(
        q: Site<S>, id: Names::BindingIdentifier, rhs: Initializer<S, R>, pass: Pass<S, Token, R>,
        k: Exit<S, R>, s, t: S, m: Mode<S>, base: EnvironmentMethods<S>, strict: Bool,
        hit: Binding::resolve(q.running(s), Names::spelling(id), Omitted, q.code, q.global).run(s)
            = (Ok(Binding(base, Names::spelling(id), strict)), t),
    ):
        let name := Names::spelling(id);
        let write := λ (v: Value) => propagate(base.initialize_binding(name, v), λ _ => pass(Unused), k);
        let put := λ (v: Value) (u: S) => match m {
            Plain => write(v, u),
            Using(g, kind) => match base.declarative {
                None => None,
                Some(h) => {
                    let add := Registration::add(g.ctx, kind, Registration::Input::Initializer(v));
                    propagate(g.at_handle(h, add), λ _ => write(v), k, u)
                },
            },
        };
        draft_value_binding(q, id, rhs, m, pass, k, s) = match rhs {
            AnonymousFunction(make) => make(name, λ obj => put(Object(obj)), k, t),
            Ordinary(eval) => eval(λ x => propagate(q.ops.get_value(x), λ result => put(result.value), k), k, t),
        }
    {
        rw(draft_value_binding, insist, hit);
        match rhs { _ => Refl() }
    }
}
""",
}
