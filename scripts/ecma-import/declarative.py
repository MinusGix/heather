"""Read local binding operations. Assert steps become proof arguments.

Separate the two possible JS exceptions from failed specification premises.
The missing-name branch checks the receiver, order and arguments of both !
calls. The generated body must also prove their premises in Heather.
"""
from dataclasses import dataclass
import re

from references import Reader, bit
from source import NEW_DECLARATIVE


@dataclass(frozen=True)
class Write:
    missing: str
    deletable: str
    strict: str
    uninitialized: str
    immutable: str


def exception(reader, prefix, depth=0):
    name, = reader.match(re.escape(prefix) + r"a \*(TypeError|ReferenceError)\* exception\.", depth)
    return name


def boolean(reader, prefix="", suffix=".", depth=0):
    value, = reader.match(re.escape(prefix) + r"(\*(?:true|false)\*)" + re.escape(suffix), depth)
    return bit(value)


def assignment(reader, env, name):
    strict, value = reader.names["_S_"], reader.names["_V_"]
    binding = f"the binding for {name} in {env}"
    reader.expect(f'[id="step-setmutablebinding-missing-binding"] If {env} does not have a binding for {name}, then')
    guard = f"If {strict} is *true*, throw "
    missing = exception(reader, guard, 1)
    deletable = boolean(reader, f"Perform ! {env}.CreateMutableBinding({name}, ", ").", 1)
    reader.expect(f"Perform ! {env}.InitializeBinding({name}, {value}).", 1)
    reader.expect("Return ~unused~.", 1)
    force = boolean(reader, f"If {binding} is a strict binding, set {strict} to ")
    reader.expect(f"If {binding} has not yet been initialized, then")
    waiting = exception(reader, "Throw ", 1)
    reader.expect(f"Else if {binding} is a mutable binding, then")
    reader.expect(f"Change its bound value to {value}.", 1)
    reader.expect("Else,")
    reader.expect("Assert: This is an attempt to change the value of an immutable binding.", 1)
    fixed = exception(reader, guard, 1)
    reader.expect("Return ~unused~.")
    return Write(missing, deletable, force, waiting, fixed)


def new_record(reader, stack):
    local = reader.bind("a new Declarative Environment Record containing no bindings")
    reader.expect(f"Set {local}.[[OuterEnv]] to {reader.names['_E_']}.")
    if stack:
        reader.expect(f"Set {local}.[[DisposableResourceStack]] to a new empty List.")
    reader.expect(f"Return {local}.")


def read(rule, *, stack=False):
    r = Reader(rule)
    env, name = rule.receiver, r.names.get("_N_")
    op = rule.header.partition(" (")[0]
    plan = None
    if rule.clause == NEW_DECLARATIVE:
        new_record(r, stack)
    elif op in ("HasThisBinding", "HasSuperBinding"):
        r.expect("Return *false*.")
    elif op == "WithBaseObject":
        r.expect("Return *undefined*.")
    elif op == "HasBinding":
        plan = boolean(r, f"If {env} has a binding for {name}, return "), boolean(r, "Return ")
    elif op in ("CreateMutableBinding", "CreateImmutableBinding"):
        r.expect(f"Assert: {env} does not already have a binding for {name}.")
        if op == "CreateMutableBinding":
            kind, flag = "a mutable", r.names["_D_"]
            effect = "newly created binding may be deleted by a subsequent DeleteBinding call"
        else:
            kind, flag = "an immutable", r.names["_S_"]
            effect = "newly created binding is a strict binding"
        plan = boolean(r, f"Create {kind} binding in {env} for {name} and "
                       f"record that it is uninitialized. If {flag} is ", f", record that the {effect}.")
        r.expect("Return ~unused~.")
    elif op == "InitializeBinding":
        r.expect(f"Assert: {env} must have an uninitialized binding for {name}.")
        r.expect(f"Set the bound value for {name} in {env} to {r.names['_V_']}.")
        r.expect(f"<emu-not-ref>Record</emu-not-ref> that the binding for {name} in {env} has been initialized.")
        r.expect("Return ~unused~.")
    elif op == "SetMutableBinding":
        plan = assignment(r, env, name)
    elif op in ("GetBindingValue", "DeleteBinding"):
        r.expect(f"Assert: {env} has a binding for {name}.")
        binding = f"the binding for {name} in {env}"
        if op == "GetBindingValue":
            plan = exception(r, f"If {binding} is an uninitialized binding, throw ")
            r.expect(f"Return the value currently bound to {name} in {env}.")
        else:
            denied = boolean(r, f"If {binding} cannot be deleted, return ")
            r.expect(f"Remove the binding for {name} from {env}.")
            plan = denied, boolean(r, "Return ")
    else:
        raise ValueError(f"unsupported declarative operation {op}")
    r.finish()
    return plan


def create(kind, flag, polarity):
    mode = kind + "(" + ("" if polarity == "true" else "! ") + flag + ")"
    return f"""fn DeclarativeEnvironment::create_{kind.lower()}_binding(
    env: DeclarativeEnvironment,
    name: JSString,
    {flag}: Bool,
    vacant: env.entries(name) = None,
) → DeclarativeEnvironment {{
    env.replace_entry(name, Some(LocalBinding::mk({mode}, None)))
}}"""


def set_value(p):
    return f"""fn DeclarativeEnvironment::set_mutable_binding(
    env: DeclarativeEnvironment,
    name: JSString,
    v: Value,
    strict: Bool,
) → Result<DeclarativeEnvironment, Allocation> {{
    env.visit(
        name,
        λ found => {{
            if strict {{
                Err({p.missing})
            }} else {{
                let fresh := env.create_mutable_binding(name, {p.deletable}, found);
                Ok(fresh.initialize_binding(name, v, Mutable({p.deletable}), env.stored(name, _)))
            }}
        }},
        λ cell _ => {{
            let checked := if cell.mode.strict() {{ {p.strict} }} else {{ strict }};
            match cell.value {{
                None => Err({p.uninitialized}),
                Some(_) => match cell.mode {{
                    Mutable(_) => Ok(env.replace_entry(name, Some(LocalBinding::mk(cell.mode, Some(v))))),
                    Immutable(_) => if checked {{ Err({p.immutable}) }} else {{ Ok(env) }},
                }},
            }}
        }},
    )
}}"""


def emit(rule):
    plan = read(rule)
    op = rule.header.partition(" (")[0]
    if rule.clause == NEW_DECLARATIVE:
        return """fn DeclarativeEnvironment::new(outer: Option<ℕ>) → DeclarativeEnvironment {
    DeclarativeEnvironment::mk(outer, λ _ => None)
}"""
    if op == "HasBinding":
        present, absent = plan
        return f"""fn DeclarativeEnvironment::has_binding(env: DeclarativeEnvironment, name: JSString) → Bool {{
    match env.entries(name) {{
        Some(_) => {present},
        None => {absent},
    }}
}}"""
    if op == "CreateMutableBinding":
        return create("Mutable", "deletable", plan)
    if op == "CreateImmutableBinding":
        return create("Immutable", "strict", plan)
    if op == "InitializeBinding":
        return """fn DeclarativeEnvironment::initialize_binding(
    env: DeclarativeEnvironment,
    name: JSString,
    v: Value,
    mode: BindingMode,
    waiting: env.entries(name) = Some(LocalBinding::mk(mode, None)),
) → DeclarativeEnvironment {
    env.replace_entry(name, Some(LocalBinding::mk(mode, Some(v))))
}"""
    if op == "SetMutableBinding":
        return set_value(plan)
    if op == "GetBindingValue":
        return f"""fn DeclarativeEnvironment::get_binding_value(
    env: DeclarativeEnvironment,
    name: JSString,
    strict: Bool,
    cell: LocalBinding,
    found: env.entries(name) = Some(cell),
) → Result<Value, Allocation> {{
    match cell.value {{
        None => Err({plan}),
        Some(v) => Ok(v),
    }}
}}"""
    if op == "DeleteBinding":
        denied, removed = plan
        return f"""fn DeclarativeEnvironment::delete_binding(
    env: DeclarativeEnvironment,
    name: JSString,
    cell: LocalBinding,
    found: env.entries(name) = Some(cell),
) → Bool × DeclarativeEnvironment {{
    if ! cell.mode.deletable() {{
        ({denied}, env)
    }} else {{
        ({removed}, env.replace_entry(name, None))
    }}
}}"""
    if op in ("HasThisBinding", "HasSuperBinding"):
        kind = "this" if op == "HasThisBinding" else "super"
        return f"fn DeclarativeEnvironment::has_{kind}_binding(env: DeclarativeEnvironment) → Bool {{ false }}"
    if op == "WithBaseObject":
        return "fn DeclarativeEnvironment::with_base_object(env: DeclarativeEnvironment) → Value { Undefined }"
    raise ValueError(f"unsupported declarative operation {op}")


def compare_stack(rule):
    """Compare the new field without identifying two different record types."""
    read(rule, stack=True)
    return """// NewDeclarativeEnvironment. The extra slot is an empty List for
// any type of DisposableResource Record. This says nothing about disposal.
fn candidate_declarative_stack<R>(outer: Option<ℕ>) → DeclarativeEnvironment × List<R> {
    (DeclarativeEnvironment::mk(outer, λ _ => None), [])
}

theorem candidate_declarative_stack_agrees<R>(outer: Option<ℕ>):
    candidate_declarative_stack<R>(outer) = (DeclarativeEnvironment::new(outer), [])
{
    Refl()
}"""
