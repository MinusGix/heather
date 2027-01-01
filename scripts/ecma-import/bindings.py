"""Lower object environment methods and the search for an identifier.

The receiver is part of the method contract. A lookup of @@unscopables
returns a Value. Only in the Object arm may a second Get use it as a base.
"""
from dataclasses import replace
import re
from textwrap import indent

from objects import ATOMS, Term, match_term, resolve
from references import Reader, bit
from source import PARAMETER, parse


OPERATIONS = {
    "HasProperty": ("has_property", ("object", "key"), "bool"),
    "Get": ("get_object", ("object", "key"), "value"),
    "Set": ("set_object", ("object", "key", "value", "bool"), "unit"),
}
HEADS = {
    "HasBinding": ("has_binding", ["host: Host", "unscopables: ℕ", "name: JSString"], "bool"),
    "GetBindingValue": ("get_binding_value", ["name: JSString", "strict: Bool"], "value"),
    "SetMutableBinding": ("set_mutable_binding", ["name: JSString", "v: Value", "strict: Bool"], "unit"),
}
ROLES = {"_N_": Term("key", "StringKey(name)"), "_S_": Term("bool", "strict"), "_V_": Term("value", "v")}


def expression(scope, text):
    if text in scope:
        return scope[text]
    if m := re.fullmatch(r"(_\w+_)\.\[\[(BindingObject|IsWithEnvironment)\]\]", text):
        record = resolve(scope, m[1]).as_type("environment")
        if m[2] == "BindingObject":
            return Term("object", record + ".binding_object")
        return Term("bool", record + ".is_with")
    if m := re.fullmatch(r"\? (\w+)\(([^()]*)\)", text):
        if m[1] not in OPERATIONS:
            raise ValueError(f"unsupported operation {m[1]}")
        operation, params, result = OPERATIONS[m[1]]
        args = m[2].split(", ")
        if len(args) != len(params):
            raise ValueError(f"expected {len(params)} arguments to {m[1]}")
        actual = [expression(scope, arg).as_type(ty) for arg, ty in zip(args, params)]
        return Term(result, f"ops.{operation}({', '.join(actual)})", True)
    if m := re.fullmatch(r"ToBoolean\((.+)\)", text):
        host = resolve(scope, "host").as_type("host")
        inner = expression(scope, m[1])
        if inner.effect and inner.kind == "value":
            return Term("bool", f"{inner.code}.map({host}.to_boolean)", True)
        return Term("bool", f"{host}.to_boolean({inner.as_type('value')})")
    raise ValueError(f"unsupported binding expression {text!r}")


def guard(scope, text):
    tests = []
    for item in text.split(" and "):
        m = re.fullmatch(r"(.+) is (\*true\*|\*false\*)", item)
        if not m:
            raise ValueError(f"unsupported test {item!r}")
        subject = expression(scope, m[1]).as_type("bool")
        tests.append(subject if bit(m[2]) == "true" else "! " + subject)
    return " && ".join(tests)


def block(steps, scope, result, tail=None):
    """A branch that falls through resumes in the enclosing scope."""
    if not steps:
        if tail is None:
            raise ValueError("expected a return")
        return tail
    step, *rest = steps
    text = step.text
    try:
        if step.branch:
            no = block(rest, scope, result, tail)
            if m := re.fullmatch(r"(_\w+_) is an Object", text):
                subject = resolve(scope, m[1]).as_type("value")
                yes = block(step.branch, scope | {m[1]: Term("object", "id")}, result, no)
                return match_term(subject, ("Object(id)", yes), ("_", no))
            test = guard(scope, text)
            yes = block(step.branch, scope, result, no)
            if "\n" not in yes and not no.startswith("<- "):
                return f"if {test} {{\n    return {yes};\n}}\n{no}"
            return f"if {test} {{\n{indent(yes, '    ')}\n}} else {{\n{indent(no, '    ')}\n}}"
        if m := re.fullmatch(r"Let (" + PARAMETER.pattern + r") be (.+)", text):
            if m[1] in scope:
                raise ValueError(f"duplicate binding {m[1]}")
            term = expression(scope, m[2])
            local = {"object": "obj", "value": "hidden", "bool": "found"}.get(term.kind)
            if term.kind == "bool" and m[2].startswith("ToBoolean("):
                local = "blocked"
            if local is None or any(t.code == local for t in scope.values()):
                raise ValueError(f"unsupported or duplicate local {local}")
            op = "<-" if term.effect else ":="
            after = block(rest, scope | {m[1]: replace(term, code=local, effect=False)}, result, tail)
            return f"let {local} {op} {term.code};\n{after}"
        if text.startswith("Perform "):
            term = expression(scope, text.removeprefix("Perform "))
            if not term.effect:
                raise ValueError("expected an effect")
            return f"<- {term.code};\n" + block(rest, scope, result, tail)
        if rest:
            raise ValueError(f"unexpected step or unreachable continuation after {text}")
        if m := re.fullmatch(r"Throw a \*(ReferenceError|TypeError)\* exception", text):
            return f"ops.error({m[1]})"
        if text.startswith("Return "):
            answer = expression(scope, text.removeprefix("Return "))
            if answer.kind != result:
                raise ValueError(f"expected {result}, got {answer.kind}")
            return answer.code if answer.effect else f"Eval::pure({answer.code})"
        raise ValueError(f"unsupported environment step {text!r}")
    except ValueError as error:
        raise ValueError(f"step {step.number}: {error}") from error


def identifier(rule):
    """The recursive call must follow [[OuterEnv]], with name and strictness unchanged."""
    r = Reader(rule)
    env, name, strict = (r.names[p] for p in ("_env_", "_name_", "_strict_"))

    def record(base):
        r.expect("Return the Reference Record { [[Base]]: " + base + ", [[ReferencedName]]: " + name
                 + ", [[Strict]]: " + strict + ", [[ThisValue]]: ~empty~ }.", 1)

    r.expect(f"If {env} is *null*, then")
    record("~unresolvable~")
    exists = r.method(env, "HasBinding", [name], 0, bind=True)
    truth, = r.match("If " + re.escape(exists) + r" is (\*\w+\*), then")
    record(env)
    depth = 0
    if r.lines[r.index:r.index + 1] == ("1. Else,",):
        r.expect("Else,")
        depth = 1
    outer = r.bind(env + ".[[OuterEnv]]", depth)
    r.expect(f"Return ? GetIdentifierReference({outer}, {name}, {strict}).", depth)
    r.finish()
    condition = "found" if bit(truth) == "true" else "! found"
    return f"""fn RefRecord::identifier<S>(
    chain: List<EnvironmentMethods<S>>,
    name: JSString,
    strict: Bool,
    global: S → ℕ,
) → Eval<S, RefRecord<S, PropertyName<S>>> {{
    match chain {{
        [] => Eval::pure(Unresolvable(global, name, strict)),
        [env, .._] with (outer) => {{
            let found <- env.has_binding(name);
            if {condition} {{ Eval::pure(Binding(env, name, strict)) }} else {{ outer }}
        }},
    }}
}}"""


def binding(rule):
    if rule.name == "GetIdentifierReference":
        return identifier(rule)
    if rule.name == "InitializeBinding":
        r = Reader(rule)
        r.method(rule.receiver, "SetMutableBinding", [r.names["_N_"], r.names["_V_"], "*false*"], 0, perform=True)
        r.expect("Return ~unused~.")
        r.finish()
        return """fn ObjectEnvironment::initialize_binding<S>(
    env: ObjectEnvironment,
    ops: PropertyOps<S>,
    name: JSString,
    value: Value,
) → Eval<S, Unit> {
    <- env.set_mutable_binding(ops, name, value, false);
    Eval::pure(())
}"""
    if rule.name == "DeleteBinding":
        r = Reader(rule)
        obj = r.bind(rule.receiver + ".[[BindingObject]]")
        r.method(obj, "[[Delete]]", [r.names["_N_"]], 0)
        r.finish()
        return """fn ObjectEnvironment::delete_binding<S>(env: ObjectEnvironment, delete: Deletion<S>, name: JSString) → Eval<S, Bool> {
    delete(env.binding_object, StringKey(name))
}"""
    name, fields, result = HEADS[rule.name]
    scope = ATOMS | {actual: ROLES[role] for actual, role in rule.parameters}
    scope[rule.receiver] = Term("environment", "env")
    scope["~unused~"] = Term("unit", "()")
    if rule.name == "HasBinding":
        scope.update({"host": Term("host", "host"), "%Symbol.unscopables%": Term("key", "SymbolKey(unscopables)")})
    args = ",\n    ".join(["env: ObjectEnvironment", "ops: PropertyOps<S>", *fields])
    body = block(parse(rule), scope, result)
    return (f"fn ObjectEnvironment::{name}<S>(\n    {args},\n) → Eval<S, {result.title()}> {{\n"
            + indent(body, "    ") + "\n}")


def access(rule):
    """Both operations depend on a genuine environment at their call site."""
    r = Reader(rule)
    if rule.name == "ResolveBinding":
        name, env = r.names["_name_"], r.names["_env_"]
        r.expect(f"If {env} is not present or {env} is *undefined*, then")
        r.expect(f"Set {env} to the running execution context's LexicalEnvironment.", 1)
        r.expect(f"Assert: {env} is an Environment Record.")
        strict = r.bind("IsStrict(the syntactic production that is being evaluated)")
        r.expect(f"Return ? GetIdentifierReference({env}, {name}, {strict}).")
        r.finish()
        return """fn Binding::resolve<S>(
    running: Binding::Chain<S>,
    name: JSString,
    start: Binding::Start<S>,
    node: Strict::Code,
    global: S → ℕ,
) → Eval<S, RefRecord<S, PropertyName<S>>> {
    let env := match start {
        Omitted => running,
        ExplicitUndefined => running,
        From(chain) => chain,
    };
    let strict := Strict::is_strict(node);
    RefRecord::identifier(Binding::environments(env), name, strict, global)
}"""
    if rule.name != "InitializeReferencedBinding":
        raise ValueError(f"unsupported binding access {rule.name}")
    ref, value = r.names["_V_"], r.names["_W_"]
    r.expect(f"Assert: IsUnresolvableReference({ref}) is *false*.")
    base = r.bind(ref + ".[[Base]]")
    r.expect(f"Assert: {base} is an Environment Record.")
    r.expect(f"Return ? {base}.InitializeBinding({ref}.[[ReferencedName]], {value}).")
    r.finish()
    return """fn RefRecord::initialize<S, N>(
    ref: RefRecord<S, N>,
    value: Value,
) → ref.is_unresolvable() = false → ref.is_property() = false → Eval<S, Unit> {
    match ref {
        Unresolvable(_, _, _) => λ h _ => false_elim(impossible_tf(h)),
        Binding(base, name, _) => λ _ _ => base.initialize_binding(name, value),
        Public(_) => λ _ h => false_elim(impossible_tf(h)),
        Private(_) => λ _ h => false_elim(impossible_tf(h)),
    }
}"""
