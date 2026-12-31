"""Compile canonical indexing and ordinary delegation over one ViewHeap."""
from source import CANONICAL, INDEX_GET, INDEX_HAS, INDEX_SET


def signature(key):
    if key == CANONICAL:
        return ("JSString", "numeric_index", "text: JSString, policy: NumericText::Policy, digits: DecimalFormat",
                "text, policy, digits", "Option<JSNumber>")
    base = "t: TypedTarget<S>, key: PropertyKey"
    if key == INDEX_HAS:
        return "TypedTarget", "has", base, "t, key", "Eval<ViewHeap<S>, Option<Bool>>"
    if key == INDEX_GET:
        return "TypedTarget", "get", base + ", receiver: Value", "t, key, receiver", "Eval<ViewHeap<S>, Option<Value>>"
    if key == INDEX_SET:
        params = "\n    t: TypedTarget<S>,\n    key: PropertyKey,\n    value, receiver: Value,\n    nan: Interchange::Choices,\n"
        return "TypedTarget", "set", params, "t, key, value, receiver, nan", "Eval<ViewHeap<S>, Option<Bool>>"
    raise ValueError(f"unknown integer-indexed operation {key}")


def body(key, plan):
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
    return f"""fn {owner}::{prefix}{name}{generic}({params}) → {result} {{
    {body(key, plan)}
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
