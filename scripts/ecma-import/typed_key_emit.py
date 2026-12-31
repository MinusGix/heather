"""Compile canonical indexing and ordinary delegation over one ViewHeap."""
from typed_key import FIELDS
from source import ORDINARY_OWN, INDEX_OWN, INDEX_DEFINE, INDEX_DELETE, CANONICAL, INDEX_GET, INDEX_HAS, INDEX_SET


def signature(key):
    if key == CANONICAL:
        return ("JSString", "numeric_index", "text: JSString, policy: NumericText::Policy, digits: DecimalFormat",
                "text, policy, digits", "Option<JSNumber>")
    if key == ORDINARY_OWN:
        return ("OrdinarySlots", "get_own", "slots: OrdinarySlots<S>, id: ℕ, key: PropertyKey, s: S",
                "slots, id, key, s", "Option<OwnProperty>")
    if key == INDEX_DEFINE:
        params = ("\n    t: TypedTarget<S>,\n    key: PropertyKey,\n    desc: PropertyDescriptor,\n"
                  "    store: PropertyStore<ViewHeap<S>>,\n    nan: Interchange::Choices,\n")
        return "TypedTarget", "define", params, "t, key, desc, store, nan", "Eval<ViewHeap<S>, Option<Bool>>"
    if key in (INDEX_OWN, INDEX_DELETE):
        params = "\n    t: TypedTarget<S>,\n    key: PropertyKey,\n    slots: OrdinarySlots<ViewHeap<S>>,\n"
        name, result = ("get_own", "Option<OwnProperty>") if key == INDEX_OWN else ("delete", "Bool")
        return "TypedTarget", name, params, "t, key, slots", f"Eval<ViewHeap<S>, Option<{result}>>"
    base = "t: TypedTarget<S>, key: PropertyKey"
    if key == INDEX_HAS:
        return "TypedTarget", "has", base, "t, key", "Eval<ViewHeap<S>, Option<Bool>>"
    if key == INDEX_GET:
        return "TypedTarget", "get", base + ", receiver: Value", "t, key, receiver", "Eval<ViewHeap<S>, Option<Value>>"
    if key == INDEX_SET:
        params = "\n    t: TypedTarget<S>,\n    key: PropertyKey,\n    value, receiver: Value,\n    nan: Interchange::Choices,\n"
        return "TypedTarget", "set", params, "t, key, value, receiver, nan", "Eval<ViewHeap<S>, Option<Bool>>"
    raise ValueError(f"unknown integer-indexed operation {key}")


def copy_fields(plan):
    names = dict(zip(FIELDS, ("v", "w", "g", "p", "e", "c"), strict=True))
    value, write, get, put, enum, conf = [names[k] for k in plan.source]
    return f"""match slots.lookup(id, key, s) {{
        None => None,
        Some(DataProperty(v, w, e, c)) => Some(DataProperty({value}, {write}, {enum}, {conf})),
        Some(AccessorProperty(g, p, e, c)) => Some(AccessorProperty({get}, {put}, {enum}, {conf})),
    }}"""


def element_definition(plan, prefix):
    tests = []
    for field, test, result in plan.limits:
        negate = "" if test == "true" else "! "
        if field == "Accessor":
            cond = negate + "d.is_accessor()"
        else:
            value = "d." + field.lower() + ("()" if field == "Writable" else "")
            cond = f"{value}.is_some() && {negate}{value}.unwrap_or(false)"
        tests.append(f"if {cond} {{\n        Some({result})\n    }} else ")
    test, reply = plan.valid
    other = "false" if test == "true" else "true"
    return f"""fn PropertyDescriptor::{prefix}element_return(d: PropertyDescriptor) → Option<Bool> {{
    {''.join(tests)}{{
        None
    }}
}}

fn TypedTarget::{prefix}define_element<S>(
    t: TypedTarget<S>,
    n: JSNumber,
    desc: PropertyDescriptor,
    nan: Interchange::Choices,
) → Eval<ViewHeap<S>, Option<Bool>> {{
    let valid <- t.m.valid_index(t.view, n);
    match valid {{
        None => Eval::pure(None),
        Some({test}) => Eval::pure(Some({reply})),
        Some({other}) => match desc.{prefix}element_return() {{
            Some(b) => Eval::pure(Some(b)),
            None => match desc.value() {{
                None => Eval::pure(Some({plan.success})),
                Some(v) => {{
                    t.m.{plan.indexed}(t.symbol, t.policy, t.view, n, v, nan).map(λ done => done.map(λ _ => {plan.success}))
                }},
            }},
        }},
    }}
}}

"""


def body(key, plan, prefix):
    if key == ORDINARY_OWN:
        return copy_fields(plan)
    if key == CANONICAL:
        return f"""if text == JSString::ascii("-0") {{
        Some(JSNumber::zero({plan.negative}))
    }} else {{
        let n := text.to_number(policy);
        if PNumber(n).to_string(digits) == text {{ Some(n) }} else {{ None }}
    }}"""

    dispatch = """let index := match key {
        StringKey(text) => text.numeric_index(t.policy, t.digits),
        SymbolKey(_) => None,
    };"""
    if key == INDEX_OWN:
        flags = f"{plan.writable}, {plan.enumerable}, {plan.configurable}"
        return f"""{dispatch}
    match index {{
        None => Eval::mk(λ s => (Ok(Some(slots.{plan.ordinary}(t.id, key, s))), s)),
        Some(n) => {{
            t.m.{plan.indexed}(t.view, n).map(λ read => read.map(λ v => match v {{
                Undefined => None,
                _ => Some(DataProperty(v, {flags})),
            }}))
        }},
    }}"""
    if key == INDEX_DEFINE:
        return f"""{dispatch}
    match index {{
        None => store.ops().{plan.ordinary}(t.id, key, desc).map(λ b => Some(b)),
        Some(n) => t.{prefix}define_element(n, desc, nan),
    }}"""
    if key == INDEX_DELETE:
        yes, no = (plan.result, plan.other) if plan.test == "true" else (plan.other, plan.result)
        return f"""{dispatch}
    match index {{
        None => slots.methods(t.ordinary).{plan.ordinary}(t.id, key, slots.remove).map(λ b => Some(b)),
        Some(n) => t.m.{plan.indexed}(t.view, n).map(λ valid => valid.map(λ b => if b {{ {yes} }} else {{ {no} }})),
    }}"""
    if key in (INDEX_GET, INDEX_HAS):
        extra, var = (", receiver", "v") if key == INDEX_GET else ("", "b")
        return f"""{dispatch}
    match index {{
        None => t.ordinary.{plan.ordinary}(t.id, key{extra}, t.prototype).map(λ {var} => Some({var})),
        Some(n) => t.m.{plan.indexed}(t.view, n),
    }}"""

    negate = "" if plan.same == "true" else "! "
    other = "true" if plan.valid == "false" else "false"
    return f"""{dispatch}
    let ordinary := t.ordinary.{plan.ordinary}(t.id, key, value, receiver, t.prototype).map(λ b => Some(b));
    match index {{
        None => ordinary,
        Some(n) => {{
            if {negate}Object(t.id).same_value(receiver) {{
                t.m.{plan.indexed}(t.symbol, t.policy, t.view, n, value, nan).map(λ done => done.map(λ _ => {plan.success}))
            }} else {{
                let valid <- t.m.valid_index(t.view, n);
                match valid {{
                    None => Eval::pure(None),
                    Some({plan.valid}) => Eval::pure(Some({plan.result})),
                    Some({other}) => ordinary,
                }}
            }}
        }},
    }}"""


def definition(key, plan, prefix=""):
    owner, name, params, _, result = signature(key)
    generic = "" if key == CANONICAL else "<S>"
    extra = element_definition(plan, prefix) if key == INDEX_DEFINE else ""
    return extra + f"""fn {owner}::{prefix}{name}{generic}({params}) → {result} {{
    {body(key, plan, prefix)}
}}"""


def compare(rule, plan):
    owner, name, params, args, _ = signature(rule.clause)
    candidate = definition(rule.clause, plan, "candidate_")
    generic = "" if rule.clause == CANONICAL else "<S>"
    return f"""// {rule.label}
{candidate}

theorem {owner}::compare_{name}{generic}({params}):
    {owner}::candidate_{name}({args}) = {owner}::{name}({args})
{{
    Refl()
}}"""
