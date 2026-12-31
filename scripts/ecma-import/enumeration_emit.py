"""Lower checked enumeration steps. Entry arrays are built before the next lookup."""
from entries_emit import ARRAY, FACTORY, METHODS
from source import ENUMERABLE, OBJECT_ENTRIES, OBJECT_KEYS, OBJECT_VALUES


KINDS = {"key": "EnumKeys", "value": "EnumValues", "key+value": "EnumEntries"}
API = {OBJECT_ENTRIES: "entries", OBJECT_KEYS: "keys", OBJECT_VALUES: "values"}
COLLECT = "Eval<JSArray::Heap<X>, Option<List<Value>>>"
ITEM = "Eval<JSArray::Heap<X>, Enumeration::Item>"


def signature(clause):
    if clause == ENUMERABLE:
        return "enumerable", (FACTORY, METHODS, "obj: ℕ", "kind: EnumerationKind"), COLLECT
    return API[clause], (FACTORY, METHODS, "input: Value"), ARRAY


def definition(clause, plan, prefix=""):
    name, params, result = signature(clause)
    args = ",\n    ".join(params)
    head = f"fn JSArray::{prefix}{name}<X>(\n    {args},\n) → {result}"
    if clause != ENUMERABLE:
        return f"""{head} {{
    let obj <- factory.vm.ops.to_object(input);
    let list <- JSArray::enumerable(factory, methods, obj, {KINDS[plan.kind]});
    match list {{
        None => Eval::pure(None),
        Some(values) => JSArray::from_list(factory, values),
    }}
}}"""
    key = "key.symbol()" if plan.key_type == "Symbol" else "! key.symbol()"
    pair = "[v, key.value()]" if plan.value_first else "[key.value(), v]"
    keys = "keys.rev()" if plan.reverse else "keys"
    return f"""fn Enumeration::{prefix}selected<X>(
    {FACTORY},
    obj: ℕ,
    kind: EnumerationKind,
    key: PropertyKey,
) → {ITEM} {{
    match kind {{
        {KINDS[plan.names]} => Eval::pure(EmitValue(key.value())),
        {KINDS[plan.values]} => factory.vm.ops.get_object(obj, key).map(λ v => EmitValue(v)),
        {KINDS[plan.entries]} => {{
            let v <- factory.vm.ops.get_object(obj, key);
            let pair <- JSArray::from_list(factory, {pair});
            match pair {{
                None => Eval::pure(UnbuiltEntry),
                Some(id) => Eval::pure(EmitValue(Object(id))),
            }}
        }},
    }}
}}

fn Enumeration::{prefix}visit<X>(
    {FACTORY},
    {METHODS},
    obj: ℕ,
    kind: EnumerationKind,
    key: PropertyKey,
) → {ITEM} {{
    if {key} {{
        let desc <- methods.lookup(obj, key);
        match desc {{
            None => Eval::pure(SkipKey),
            Some(p) => if p.enumerable() == {plan.enumerable} {{
                Enumeration::{prefix}selected(factory, obj, kind, key)
            }} else {{
                Eval::pure(SkipKey)
            }},
        }}
    }} else {{
        Eval::pure(SkipKey)
    }}
}}

{head} {{
    let keys <- methods.keys(obj);
    Enumeration::collect({keys}, Enumeration::{prefix}visit(factory, methods, obj, kind))
}}"""


def compare(rule, plan):
    name, params, _ = signature(rule.clause)
    args = ", ".join(p.split(":")[0] for p in params)
    return f"""// {rule.label}
{definition(rule.clause, plan, "candidate_")}

theorem JSArray::compare_{name}<X>({', '.join(params)}):
    JSArray::candidate_{name}({args}) = JSArray::{name}({args})
{{
    Refl()
}}"""
