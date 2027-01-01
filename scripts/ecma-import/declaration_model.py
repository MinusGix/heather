"""Runtime semantics of lexical declarations, exports and binding initialization.

Keep the name resolution and GetValue calls in their original order.
The binding of the shared result must be established on both arms.
"""
from references import Reader
import statement_schema as schema

LOOKUP = "StringValue of |BindingIdentifier|"
CURRENT = "the running execution context's LexicalEnvironment"
NORMAL = {"ResolveBinding": "binding_tdz.hthr / LocalRecord::pending",
          "InitializeReferencedBinding": "binding_tdz.hthr / LocalRecord::initialized"}


def operand(r, after, depth=0, symbol="Initializer"):
    target = r.bind(f"? Evaluation of |{symbol}|", depth)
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


def initialize(rule, *, earlier=False):
    r = Reader(rule)
    name, value, env = (r.names[k] for k in ("_name_", "_value_", "_environment_"))
    r.expect(f"If {env} is not *undefined*, then")
    before = {r.index + 1: {env: "Environment"}}
    r.expect(f"Perform ! {env}.InitializeBinding({name}, {value}).", 1)
    r.expect("Return ~unused~.", 1)
    # In ES2025 the second branch has an explicit Else. The
    # preceding Return makes the later fallthrough equivalent.
    if earlier:
        r.expect("Else,")
    before[r.index + 1] = {env: "Undefined"}
    ref = r.bind(f"? ResolveBinding({name})", int(earlier))
    after = {r.index: {ref: "Reference"}}
    r.expect(f"Return ? PutValue({ref}, {value}).", int(earlier))
    r.finish()
    return """namespace Declaration {
    fn initialize_bound_name<S, R>(
        q: Site<S>,
        name: JSString,
        value: Value,
        env: Option<EnvironmentMethods<S>>,
    ) → Child<S, Unit, R> {
        λ done exit s => match env {
            Some(base) => insist(base.initialize_binding(name, value), λ _ => done(()), s),
            None => propagate(
                Binding::resolve(q.running(s), name, Omitted, q.code, q.global),
                λ ref => propagate(q.ops.put_value(Located(ref), value), done, exit),
                exit, s,
            ),
        }
    }
}""", after, before


MARKER = r'*"\*default\*"*'


def install(r, value, after, depth):
    env = r.bind(CURRENT, depth)
    after[r.index] = {env: "Environment"}
    r.expect(f"Perform ? InitializeBoundName({MARKER}, {value}, {env}).", depth)


def export(rule):
    if schema.PRODUCTIONS[schema.EXPORT].get(rule.production) != rule.name:
        raise ValueError("expected an export declaration")
    r = Reader(rule)
    after = {}
    if rule.name == "export_names":
        r.expect("Return ~empty~.")
        code = """namespace Declaration {
    fn export_names<S, R> → Statement::Run<S, R> { λ k s => k(Statement::Record::mk(Normal(None), None), s) }
}"""
    elif symbol := schema.FORWARD.get(rule.name):
        r.expect(f"Return ? Evaluation of |{symbol}|.")
        code = f"""namespace Declaration {{
    fn {rule.name}<S, R>(child: Statement::Run<S, R>) → Statement::Run<S, R> {{ child }}
}}"""
    elif rule.name == "export_class":
        value = r.bind("? BindingClassDeclarationEvaluation of |ClassDeclaration|")
        after[r.index] = {value: "Function"}
        name = r.bind("the sole element of the BoundNames of |ClassDeclaration|")
        after[r.index] = {name: "String"}
        r.expect(f"If {name} is {MARKER}, then")
        install(r, value, after, 1)
        r.expect("Return ~empty~.")
        # Names::one_class identifies the sole element of BoundNames.
        code = """namespace Declaration {
    fn export_class<S, R>(
        q: Site<S>,
        decl: Names::ClassDeclaration,
        evaluate: Names::ClassDeclaration → Child<S, ℕ, R>,
    ) → Statement::Run<S, Option<R>> {
        λ k => evaluate(
            decl,
            λ obj t => {
                let done := k(Statement::Record::mk(Normal(None), None));
                if Names::class_name(decl) == Names::marker {
                    initialize_bound_name(q, Names::marker, Object(obj), Some(q.running(t).head), λ _ => done, k, t)
                } else {
                    done(t)
                }
            },
            k,
        )
    }
}"""
    elif rule.name == "export_default":
        r.expect("If IsAnonymousFunctionDefinition(|AssignmentExpression|) is *true*, then")
        value = r.bind('? NamedEvaluation of |AssignmentExpression| with argument *"default"*', 1)
        r.expect("Else,")
        r.bound.remove(value)
        if operand(r, after, 1, "AssignmentExpression") != value:
            raise ValueError("both default paths must bind the same value")
        after[r.index] = {value: "Value"}
        install(r, value, after, 0)
        r.expect("Return ~empty~.")
        code = """namespace Declaration {
    fn export_default<S, R>(q: Site<S>, rhs: Initializer<S, R>) → Statement::Run<S, Option<R>> {
        λ k => {
            let finish := λ (v: Value) (t: S) => initialize_bound_name(
                q, Names::marker, v, Some(q.running(t).head),
                λ _ => k(Statement::Record::mk(Normal(None), None)), k, t,
            );
            match rhs {
                AnonymousFunction(make) => make(JSString::ascii("default"), λ obj => finish(Object(obj)), k),
                Ordinary(eval) => eval(λ ref => propagate(q.ops.get_value(ref), λ read => finish(read.value), k), k),
            }
        }
    }
}"""
    else:
        raise ValueError(f"unknown export {rule.name}")
    r.finish()
    return code, after
