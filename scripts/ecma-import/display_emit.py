"""Generate descriptor creation, lookup and own-property predicates."""
from source import FROM_DESCRIPTOR, LOOKUP_OBJECT, LOOKUP_REFLECT
from source import HAS_OWN, OBJECT_HAS_OWN, PROTO_HAS_OWN, IS_ENUMERABLE, OWN_TESTS
from structured import require
from write_emit import key


def signature(clause):
    if clause == HAS_OWN:
        params = ("method: OwnLookup<S>", "obj: ℕ", "k: PropertyKey")
        return "OwnLookup", "has_own_property", params, "method, obj, k"
    if clause in OWN_TESTS:
        params = ("vm: Calls<S>", "symbol: ℕ", "digits: DecimalFormat", "target, input: Value", "method: OwnLookup<S>")
        names = {OBJECT_HAS_OWN: "object_has_own", PROTO_HAS_OWN: "prototype_has_own_property",
                 IS_ENUMERABLE: "property_is_enumerable"}
        return "Calls", names[clause], params, "vm, symbol, digits, target, input, method"
    if clause == FROM_DESCRIPTOR:
        params = ("factory: DescriptorFactory<S>", "ops: PropertyOps<S>", "input: Option<PropertyDescriptor>")
        return "DescriptorFactory", "from_property_descriptor", params, "factory, ops, input"
    require(clause in (LOOKUP_OBJECT, LOOKUP_REFLECT), "unknown descriptor operation")
    owner = "object" if clause == LOOKUP_OBJECT else "reflect"
    params = ("vm: Calls<S>", "symbol: ℕ", "digits: DecimalFormat", "target, input: Value",
              "method: OwnLookup<S>", "factory: DescriptorFactory<S>")
    return "Calls", owner + "_get_own_property_descriptor", params, "vm, symbol, digits, target, input, method, factory"


def own_test(plan):
    calls = {"ToObject": "let obj <- vm.ops.to_object(target);",
             "ToPropertyKey": "let k <- vm.to_property_key(symbol, digits, input);"}
    lines = [calls[op] for op in plan.conversions]
    if plan.result == "invoke":
        lines.append("OwnLookup::has_own_property(method, obj, k)")
    else:
        hit = {"present": "Some(_) => Eval::pure(true),", "enumerable": "Some(p) => Eval::pure(p.enumerable()),"}
        lines.extend(["let desc <- method(obj, k);", "match desc {", "    None => Eval::pure(false),",
                      "    " + hit[plan.result], "}"])
    return "\n    ".join(lines)


def definition(clause, plan, prefix=""):
    ns, name, params, _ = signature(clause)
    args = ", ".join(params) if clause == HAS_OWN else "\n    " + ",\n    ".join(params) + ",\n"
    ty = "Bool" if clause in OWN_TESTS else "Value"
    head = f"fn {ns}::{prefix}{name}<S>({args}) → Eval<S, {ty}>"
    if clause in OWN_TESTS:
        return f"{head} {{\n    {own_test(plan)}\n}}"
    if clause == FROM_DESCRIPTOR:
        order = ", ".join(key(k.lower()) for k in plan.fields)
        return f"""fn PropertyDescriptor::{prefix}entries(d: PropertyDescriptor) → List<DescriptorEntry> {{
    DescriptorEntry::collect(d, [{order}])
}}

fn DescriptorFactory::{prefix}build_descriptor<S>(
    factory: DescriptorFactory<S>,
    ops: PropertyOps<S>,
    items: List<DescriptorEntry>,
) → Eval<S, Value> {{
    let obj <- factory.create(Some(factory.proto), None);
    <- Eval::for_each(items, λ e => factory.ordinary.create_or_throw(ops, obj, e.name.key(), e.value));
    Eval::pure(Object(obj))
}}

{head} {{
    match input {{
        None => Eval::pure(Undefined),
        Some(d) => factory.{prefix}build_descriptor(ops, d.{prefix}entries()),
    }}
}}"""
    steps = ("let k <- vm.to_property_key(symbol, digits, input);",
             "let desc <- method(obj, k);",
             "factory.from_property_descriptor(vm.ops, desc.map(OwnProperty::describe))")
    if clause == LOOKUP_OBJECT:
        require(not plan.reject, "Object.getOwnPropertyDescriptor boxes primitives")
        body = "\n    ".join(steps)
        return f"""{head} {{
    let obj <- vm.ops.to_object(target);
    {body}
}}"""
    require(plan.reject, "Reflect.getOwnPropertyDescriptor requires an Object")
    body = "\n            ".join(steps)
    return f"""{head} {{
    match target {{
        Object(obj) => {{
            {body}
        }},
        _ => vm.ops.error({plan.reject}),
    }}
}}"""


def compare(rule, plan):
    owner, name, params, args = signature(rule.clause)
    return f"""// {rule.label}
{definition(rule.clause, plan, "candidate_")}

theorem {owner}::compare_{name}<S>({', '.join(params)}):
    {owner}::candidate_{name}({args}) = {owner}::{name}({args})
{{
    Refl()
}}"""
