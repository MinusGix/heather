"""Lower the checked list loops, filters and public own-key calls."""
from source import ARRAY_FROM_LIST, GET_KEYS, OWN_NAMES, OWN_SYMBOLS, REFLECT_KEYS


KINDS = {"string": "KeepStrings", "symbol": "KeepSymbols"}
FACTORY = "factory: JSArray::Factory<X>"
METHODS = "methods: OwnMethods<JSArray::Heap<X>>"
ARRAY = "Eval<JSArray::Heap<X>, Option<ℕ>>"
SIGNATURES = {
    ARRAY_FROM_LIST: ("JSArray", "from_list", "X", (FACTORY, "elements: List<Value>"), ARRAY),
    GET_KEYS: ("OwnMethods", "get_keys", "S", ("methods: OwnMethods<S>", "ops: PropertyOps<S>", "input: Value",
                                            "kind: KeyKind"), "Eval<S, List<PropertyKey>>"),
    OWN_NAMES: ("JSArray", "names", "X", (FACTORY, METHODS, "input: Value"), ARRAY),
    OWN_SYMBOLS: ("JSArray", "symbols", "X", (FACTORY, METHODS, "input: Value"), ARRAY),
    REFLECT_KEYS: ("JSArray", "own_keys", "X", (FACTORY, METHODS, "target: Value"), ARRAY),
}


def selected(plan, tag):
    # Repeating a tag admits both types for one call and neither for the
    # other. Retain that meaning in comparisons with a changed edition.
    return {(True, True): "true", (False, False): "false",
            (True, False): "key.symbol()", (False, True): "! key.symbol()"}[plan.symbol == tag, plan.string == tag]


def definition(clause, plan, prefix=""):
    ns, name, ty, params, result = SIGNATURES[clause]
    args = ", ".join(params) if clause == ARRAY_FROM_LIST else "\n    " + ",\n    ".join(params) + ",\n"
    head = f"fn {ns}::{prefix}{name}<{ty}>({args}) → {result}"
    if clause == ARRAY_FROM_LIST:
        order = ".rev()" if plan.reverse else ""
        return f"""fn JSArray::{prefix}fill<X>(
    factory: JSArray::Factory<X>,
    id: ℕ,
    elements: List<Value>,
) → ℕ → Eval<JSArray::Heap<X>, Option<ℕ>> {{
    match elements {{
        [] => λ _ => Eval::pure(Some(id)),
        [v, .._] with (next) => λ n => {{
            let name <- factory.vm.to_string(factory.symbol, DecimalKey::extend(factory.digits), Number(JSArray::num(n)));
            let done <- JSArray::write_element(factory, id, StringKey(name), v);
            match done {{
                None => Eval::pure(None),
                Some(_) => next(Succ(n)),
            }}
        }},
    }}
}}

{head} {{
    let id <- JSArray::create(factory.vm.ops, factory.prototype, 0, None);
    JSArray::{prefix}fill(factory, id, elements{order}, 0)
}}"""
    if clause == GET_KEYS:
        return f"""fn KeyKind::{prefix}keep(kind: KeyKind, key: PropertyKey) → Bool {{
    match kind {{
        KeepSymbols => {selected(plan, "symbol")},
        KeepStrings => {selected(plan, "string")},
    }}
}}

{head} {{
    let obj <- ops.to_object(input);
    let keys <- methods.keys(obj);
    Eval::pure(keys.filter(kind.{prefix}keep))
}}"""
    if clause == REFLECT_KEYS:
        return f"""{head} {{
    match target {{
        Object(id) => {{
            let keys <- methods.keys(id);
            JSArray::from_list(factory, keys.map(PropertyKey::value))
        }},
        _ => factory.vm.ops.error({plan.error}),
    }}
}}"""
    return f"""{head} {{
    let keys <- methods.get_keys(factory.vm.ops, input, {KINDS[plan.tag]});
    JSArray::from_list(factory, keys.map(PropertyKey::value))
}}"""


def compare(rule, plan):
    ns, name, ty, params, _ = SIGNATURES[rule.clause]
    args = ", ".join(p.split(":")[0] for p in params)
    return f"""// {rule.label}
{definition(rule.clause, plan, "candidate_")}

theorem {ns}::compare_{name}<{ty}>({', '.join(params)}):
    {ns}::candidate_{name}({args}) = {ns}::{name}({args})
{{
    Refl()
}}"""
