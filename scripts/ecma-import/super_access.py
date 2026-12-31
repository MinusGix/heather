"""Translate the two SuperProperty forms and the lookup of this and super.

The outer end of the environment chain must bind this. A MethodScope
additionally requires the selected frame to have a super binding. The
index expression may still throw or change the prototype of the home object.
"""
import re

from references import DELAY, Reader, bit
from source import MAKE_SUPER, SUPER


def status(r, receiver, test, *, final):
    """The 2025 edition of the two Has methods uses an inline otherwise."""
    guard = re.escape(f"If {receiver}.{test}, return ")
    if final:
        value, other = r.match(guard + r"(\*\w+\*)(?:\.|; otherwise, return (\*\w+\*)\.)")
        if not other:
            other, = r.match(r"Return (\*\w+\*)\.")
        return bit(value), bit(other)
    value, = r.match(guard + r"(\*\w+\*)\.")
    return bit(value)


def binding(rule, r):
    env = rule.receiver
    lexical = "[[ThisBindingStatus]] is ~lexical~"
    if rule.name == "HasThisBinding":
        absent, present = status(r, env, lexical, final=True)
        return f"""fn FunctionEnvironment::has_this_binding(env: FunctionEnvironment) → Bool {{
    match env.binding {{
        None => {absent},
        Some(_) => {present},
    }}
}}"""
    if rule.name == "HasSuperBinding":
        arrow = status(r, env, lexical, final=False)
        absent, present = status(r, env, "[[FunctionObject]].[[HomeObject]] is *undefined*", final=True)
        return f"""fn FunctionEnvironment::has_super_binding(env: FunctionEnvironment) → Bool {{
    match env.binding {{
        None => {arrow},
        Some(_) => match env.home {{
            None => {absent},
            Some(_) => {present},
        }},
    }}
}}"""
    r.expect(f"Assert: {env}.[[ThisBindingStatus]] is not ~lexical~.")
    error, = r.match(re.escape(f"If {env}.[[ThisBindingStatus]] is ~uninitialized~, throw a ")
                     + r"\*(TypeError|ReferenceError)\* exception\.")
    r.expect(f"Return {env}.[[ThisValue]].")
    return f"""fn FunctionEnvironment::get_this_binding<S>(
    env: FunctionEnvironment,
    ops: PropertyOps<S>,
    present: env.binding.is_some(),
) → Eval<S, Value> {{
    match env.binding.get(Bool::is_true_of_eq(env.binding.is_some(), present)) {{
        Uninitialized => ops.error({error}),
        Initialized(v) => Eval::pure(v),
    }}
}}"""


def search(r):
    env = r.bind("the running execution context's LexicalEnvironment")
    r.expect('[id="step-getthisenvironment-loop"] Repeat,')
    exists = r.bind(f"{env}.HasThisBinding()", 1)
    r.expect(f"If {exists} is *true*, return {env}.", 1)
    outer = r.bind(f"{env}.[[OuterEnv]]", 1)
    r.expect(f"Assert: {outer} is not *null*.", 1)
    r.expect(f"Set {env} to {outer}.", 1)
    # With no more inner frames the guard is known true by the last
    # parameter. Only the false branch takes a step down the list.
    return """fn ThisPath::get_this_environment<E>(path: ThisPath<E>, has: E → Bool, end: ∥has(path.outermost)∥) → E {
    match path.inner {
        [] => path.outermost,
        [env, .._] with (outer) => if has(env) { env } else { outer },
    }
}"""


def get_base(r):
    home = r.bind(r.names["_envRec_"] + ".[[FunctionObject]].[[HomeObject]]")
    r.expect(f"If {home} is *undefined*, return *undefined*.")
    r.expect(f"Assert: {home} is an ordinary object.")
    r.expect(f"Return ! {home}.[[GetPrototypeOf]]().")
    # The callback is a read of an ordinary prototype. No abrupt result.
    return """fn FunctionEnvironment::get_super_base(env: FunctionEnvironment, parent: ℕ → Option<ℕ>) → Value {
    match env.home {
        None => Undefined,
        Some(id) => match parent(id) {
            None => Null,
            Some(obj) => Object(obj),
        },
    }
}"""


def make(r):
    receiver, key, strict = (r.names[k] for k in ("_actualThis_", "_propertyKey_", "_strict_"))
    env = r.bind("GetThisEnvironment()")
    r.expect(f"Assert: {env}.HasSuperBinding() is *true*.")
    r.expect(f"Assert: {env} is a Function Environment Record.")
    base = r.bind(f"GetSuperBase({env})")
    r.expect("Return the Reference Record { [[Base]]: " + base + ", [[ReferencedName]]: " + key
             + ", [[Strict]]: " + strict + ", [[ThisValue]]: " + receiver + " }.")
    return """fn SuperContext::make<S>(
    ctx: SuperContext<S>,
    receiver: Value,
    key: PropertyName<S>,
    strict: Bool,
    state: S,
) → Property<PropertyName<S>> {
    let env := ctx.scope(state).current();
    let base := env.get_super_base(ctx.parent(state));
    Property::mk(base, key, strict, Some(receiver))
}"""


def property_access(r, computed):
    env = r.bind("GetThisEnvironment()")
    receiver = r.bind(f"? {env}.GetThisBinding()")
    if computed:
        ref = r.bind("? Evaluation of |Expression|")
        name = r.bind(f"? GetValue({ref})")
        method = "computed"
        extra = "index: Operand<S>,\n    code: Strict::Code,\n    convert: Value → Eval<S, PropertyKey>,"
        steps = "    let ref <- index;\n    let v <- ref.get_value();\n"
        key = "PropertyName::of_value(v, convert)"
    else:
        name = r.bind("the StringValue of |IdentifierName|")
        method = "named"
        extra = "name: JSString,\n    code: Strict::Code,"
        steps = ""
        key = "Key(StringKey(name))"
    strict = r.bind("IsStrict(this |SuperProperty|)")
    if computed:
        r.expect(DELAY.replace("`a[b]", "`super[b]").format(value=name))
    r.expect(f"Return MakeSuperPropertyReference({receiver}, {name}, {strict}).")
    return f"""fn SuperContext::{method}<S>(
    ctx: SuperContext<S>,
    ops: PropertyOps<S>,
    {extra}
) → Eval<S, Property<PropertyName<S>>> {{
    let receiver <- ctx.this_value(ops);
{steps}    let strict := Strict::is_strict(code);
    Eval::mk(λ s => (Ok(ctx.make(receiver, {key}, strict, s)), s))
}}"""


def super_access(rule):
    r = Reader(rule)
    if rule.clause == SUPER:
        code = property_access(r, rule.name == "super[]")
    elif rule.clause == MAKE_SUPER:
        code = make(r)
    elif rule.name == "GetThisEnvironment":
        code = search(r)
    elif rule.name == "GetSuperBase":
        code = get_base(r)
    else:
        code = binding(rule, r)
    r.finish()
    return code
