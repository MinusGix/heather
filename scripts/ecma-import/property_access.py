"""Read a property production as a base read followed by one of three suffixes.

PrivateIdentifier denotes a spelling. Resolve it in the state after the
base (or the right operand of in) has been evaluated and read.
"""
import re

from private_ops import ERROR
from references import COMPUTED, NAMED, Reader, bit
from source import MAKE_PRIVATE, MEMBER, PARAMETER, RELATIONAL, RESOLVE


def resolve(r):
    env = r.names["_privateEnv_"]
    ident = r.names["_identifier_"]
    names = r.bind(f"{env}.[[Names]]")
    name, = r.match(rf"For each Private Name ({PARAMETER.pattern}) of {names}, do")
    if name in r.bound:
        raise ValueError("expected a fresh loop variable")
    r.expect(f"If {name}.[[Description]] is {ident}, then", 1)
    r.expect(f"Return {name}.", 2)
    outer = r.bind(f"{env}.[[OuterPrivateEnvironment]]")
    r.expect(f"Assert: {outer} is not *null*.")
    r.expect(f"Return ResolvePrivateIdentifier({outer}, {ident}).")
    return """fn PrivateName::local(names: List<PrivateName>, spelling: JSString) → Option<PrivateName> {
    match names {
        [] => None,
        [name, .._] with (rest) => if name.description == spelling { Some(name) } else { rest },
    }
}

fn PrivateName::search(frames: List<List<PrivateName>>, spelling: JSString) → Option<PrivateName> {
    match frames {
        [] => None,
        [names, .._] with (outer) => match PrivateName::local(names, spelling) {
            Some(name) => Some(name),
            None => outer,
        },
    }
}

fn PrivateName::resolve(
    frames: List<List<PrivateName>>,
    spelling: JSString,
    visible: ∥PrivateName::search(frames, spelling).is_some()∥,
) → PrivateName {
    PrivateName::search(frames, spelling).here(visible)
}"""


def current_name(r, ident):
    env = r.bind("the running execution context's PrivateEnvironment")
    r.expect(f"Assert: {env} is not *null*.")
    return r.bind(f"ResolvePrivateIdentifier({env}, {ident})")


def make(r):
    base = r.names["_baseValue_"]
    name = current_name(r, r.names["_privateIdentifier_"])
    strict, = r.match(re.escape("Return the Reference Record { [[Base]]: " + base + ", [[ReferencedName]]: " + name)
                      + r", \[\[Strict\]\]: (\*\w+\*), \[\[ThisValue\]\]: ~empty~ \}\.")
    return f"""fn PrivateIdentifier::make<X>(
    id: PrivateIdentifier<PrivateHeap<X>>,
    vm: Calls<PrivateHeap<X>>,
    base: Value,
    state: PrivateHeap<X>,
) → RefRecord<PrivateHeap<X>, PropertyName<PrivateHeap<X>>> {{
    let name := id.resolve(state);
    Private(Property::mk(base, vm.methods(name), {bit(strict)}, None))
}}"""


def read(r, term):
    ref = r.bind(f"? Evaluation of |{term}|")
    return r.bind(f"? GetValue({ref})")


def member(r, rule):
    form = rule.production.split()[0]
    prefix = form.removesuffix("Expression").lower()
    value = read(r, form)
    if rule.name.endswith(".#"):
        field = r.bind("the StringValue of |PrivateIdentifier|")
        r.expect(f"Return MakePrivateReference({value}, {field}).")
        return f"""fn PrivateIdentifier::{prefix}_private<X>(
    id: PrivateIdentifier<PrivateHeap<X>>,
    vm: Calls<PrivateHeap<X>>,
    base: Operand<PrivateHeap<X>>,
) → Eval<PrivateHeap<X>, RefRecord<PrivateHeap<X>, PropertyName<PrivateHeap<X>>>> {{
    let ref <- base;
    let value <- ref.get_value();
    Eval::mk(λ s => (Ok(id.make(vm, value, s)), s))
}}"""
    strict = r.bind(f"IsStrict(this |{form}|)")
    if rule.name.endswith("[]"):
        r.expect(f"Return ? {COMPUTED}({value}, |Expression|, {strict}).")
        return f"""fn RefRecord::{prefix}_computed<S>(
    base, index: Operand<S>,
    code: Strict::Code,
    convert: Value → Eval<S, PropertyKey>,
) → Eval<S, RefRecord<S, PropertyName<S>>> {{
    let ref <- base;
    let value <- ref.get_value();
    let strict := Strict::is_strict(code);
    RefRecord::computed(value, index, strict, convert)
}}"""
    r.expect(f"Return {NAMED}({value}, |IdentifierName|, {strict}).")
    parameters = "base: Operand<S>, name: JSString, code: Strict::Code"
    function = f"fn RefRecord::{prefix}_named<S>"
    result = "Eval<S, RefRecord<S, PropertyName<S>>>"
    if len(f"{function}({parameters}) → {result} {{") > 120:
        parameters = "\n    " + parameters.replace(", ", ",\n    ") + ",\n"
    return f"""{function}({parameters}) → {result} {{
    let ref <- base;
    let value <- ref.get_value();
    let strict := Strict::is_strict(code);
    Eval::pure(RefRecord::named(value, name, strict))
}}"""


def membership(r, private):
    left = r.bind("the StringValue of |PrivateIdentifier|") if private else read(r, "RelationalExpression")
    right = read(r, "ShiftExpression")
    error, = r.match(re.escape(f"If {right} is not an Object, throw ") + ERROR)
    if not private:
        r.expect(f"Return ? HasProperty({right}, ? ToPropertyKey({left})).")
        return f"""fn Calls::contains<S>(vm: Calls<S>, symbol: ℕ, digits: DecimalFormat, left, right: Operand<S>) → Eval<S, Bool> {{
    let a <- left;
    let name <- a.get_value();
    let b <- right;
    let value <- b.get_value();
    match value {{
        Object(obj) => {{
            let key <- vm.to_property_key(symbol, digits, name);
            vm.ops.has_property(obj, key)
        }},
        _ => vm.ops.error({error}),
    }}
}}"""
    name = current_name(r, left)
    negated, first = r.match(re.escape(f"If PrivateElementFind({right}, {name}) is ")
                             + r"(not )?~empty~, return (\*\w+\*)\.")
    last, = r.match(r"Return (\*\w+\*)\.")
    empty, found = (last, first) if negated else (first, last)
    return f"""fn PrivateIdentifier::has<X>(
    id: PrivateIdentifier<PrivateHeap<X>>,
    ops: PropertyOps<PrivateHeap<X>>,
    right: Operand<PrivateHeap<X>>,
) → Eval<PrivateHeap<X>, Bool> {{
    let ref <- right;
    let value <- ref.get_value();
    match value {{
        Object(obj) => {{
            apply Eval::mk;
            λ s => {{
                let name := id.resolve(s);
                let present := match PrivateElement::find(s.extra.elements(obj), name) {{
                    None => {bit(empty)},
                    Some(_) => {bit(found)},
                }};
                (Ok(present), s)
            }}
        }},
        _ => ops.error({error}),
    }}
}}"""


def property_access(rule):
    r = Reader(rule)
    if rule.clause == RESOLVE:
        result = resolve(r)
    elif rule.clause == MAKE_PRIVATE:
        result = make(r)
    elif rule.clause == MEMBER:
        result = member(r, rule)
    elif rule.clause == RELATIONAL:
        result = membership(r, rule.name == "#in")
    else:
        raise ValueError("unexpected property access production")
    r.finish()
    return result
