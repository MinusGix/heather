"""Runtime semantics of lexical declarations, including both RHS paths.

Keep the name resolution and GetValue calls in their original order.
The binding of the shared result must be established on both arms.
"""
from references import Reader
import statement_schema as schema

LOOKUP = "StringValue of |BindingIdentifier|"
CURRENT = "the running execution context's LexicalEnvironment"
NORMAL = {"ResolveBinding": "binding_tdz.hthr / LocalRecord::pending",
          "InitializeReferencedBinding": "binding_tdz.hthr / LocalRecord::initialized"}


def operand(r, after, depth=0):
    target = r.bind("? Evaluation of |Initializer|", depth)
    after[r.index] = {target: "Reference|Value"}
    return r.bind(f"? GetValue({target})", depth)


def value(r, after):
    name = r.bind("the " + LOOKUP)
    after[r.index] = {name: "String"}
    ref = r.bind(f"! ResolveBinding({name})")
    after[r.index] = {ref: "Reference"}
    r.expect("If IsAnonymousFunctionDefinition(|Initializer|) is *true*, then")
    result = r.bind(f"? NamedEvaluation of |Initializer| with argument {name}", 1)
    r.expect("Else,")
    r.bound.remove(result)
    if operand(r, after, 1) != result:
        raise ValueError("both initializer paths must bind the same value")
    after[r.index] = {result: "Value"}
    return ref, result


def read(rule):
    if schema.PRODUCTIONS[schema.LEXICAL].get(rule.production) != rule.name:
        raise ValueError("expected a lexical declaration production")
    r = Reader(rule)
    after = {}
    if rule.name == "lexical_declaration":
        r.expect("Perform ? Evaluation of |BindingList|.")
        r.expect("Return ~empty~.")
        code = """namespace Declaration {
    fn lexical_declaration<S, R>(list: Step<S, R>) → Statement::Run<S, Option<R>> {
        λ k => list(λ _ => k(Statement::Record::mk(Normal(None), None)), k)
    }
}"""
    elif rule.name == "comma_binding":
        r.expect("Perform ? Evaluation of |BindingList|.")
        r.expect("Return ? Evaluation of |LexicalBinding|.")
        code = """namespace Declaration {
    fn comma_binding<S, R>(list, last: Step<S, R>) → Step<S, R> {
        λ done exit => list(λ _ => last(done, exit), exit)
    }
}"""
    elif rule.name == "bare_binding":
        ref = r.bind(f"! ResolveBinding({LOOKUP})")
        after[r.index] = {ref: "Reference"}
        r.expect(f"Perform ! InitializeReferencedBinding({ref}, *undefined*).")
        r.expect("Return ~empty~.")
        code = """namespace Declaration {
    fn bare_binding<S, R>(q: Site<S>, id: Names::BindingIdentifier) → Step<S, R> {
        λ done _ s => insist(
            Binding::resolve(q.running(s), Names::spelling(id), Omitted, q.code, q.global),
            λ ref t => dispatch(ref, Undefined, λ init => insist(init, λ _ => done(Empty), t)), s,
        )
    }
}"""
    elif rule.name == "value_binding":
        ref, result = value(r, after)
        r.expect(f"Perform ! InitializeReferencedBinding({ref}, {result}).")
        r.expect("Return ~empty~.")
        code = """namespace Declaration {
    fn value_binding<S, R>(q: Site<S>, id: Names::BindingIdentifier, rhs: Initializer<S, R>) → Step<S, R> {
        let name := Names::spelling(id);
        λ done exit s => insist(
            Binding::resolve(q.running(s), name, Omitted, q.code, q.global),
            λ ref t => {
                let finish := λ (v: Value) (u: S) => dispatch(ref, v, λ init => insist(init, λ _ => done(Empty), u));
                match rhs {
                    AnonymousFunction(make) => make(name, λ obj => finish(Object(obj)), exit, t),
                    Ordinary(eval) => eval(λ target => propagate(
                        q.ops.get_value(target), λ read => finish(read.value), exit,
                    ), exit, t),
                }
            },
            s,
        )
    }
}"""
    elif rule.name == "pattern_binding":
        result = operand(r, after)
        after[r.index] = {result: "Value"}
        env = r.bind(CURRENT)
        after[r.index] = {env: "Environment"}
        r.expect(f"Return ? BindingInitialization of |BindingPattern| with arguments {result} and {env}.")
        code = """namespace Declaration {
    fn pattern_binding<S, R>(
        q: Site<S>,
        eval: Expression<S, R>,
        bind: Value → Binding::Chain<S> → Child<S, Unit, R>,
    ) → Step<S, R> {
        λ done exit => eval(λ target => propagate(q.ops.get_value(target),
            λ read t => bind(read.value, q.running(t), λ _ => done(Unused), exit, t), exit), exit)
    }
}"""
    else:
        raise ValueError(f"unknown declaration {rule.name}")
    r.finish()
    return code, after


def reference(rule):
    r = Reader(rule)
    suffix = ""
    if rule.production == "IdentifierReference : Identifier":
        arg, suffix, value = "StringValue of |Identifier|", ", name: JSString", "name"
    else:
        word = {"reference_yield": "yield", "reference_await": "await"}[rule.name]
        arg, value = f'*"{word}"*', f'JSString::ascii("{word}")'
    r.expect(f"Return ? ResolveBinding({arg}).")
    r.finish()
    return f"""namespace Declaration {{
    fn {rule.name}<S>(q: Site<S>{suffix}) → Eval<S, RefRecord<S, PropertyName<S>>> {{
        Eval::mk(λ s => Binding::resolve(q.running(s), {value}, Omitted, q.code, q.global).run(s))
    }}
}}"""
