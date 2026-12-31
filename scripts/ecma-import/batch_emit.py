"""Lower descriptor loops to a private gather or to individual object writes."""
from source import COLLECT_DESCRIPTORS, DEFINE_PROPERTIES, GET_DESCRIPTORS, OBJECT_CREATE
from structured import require


def signature(clause):
    if clause == GET_DESCRIPTORS:
        params = ("vm: Calls<S>", "input: Value", "own: OwnMethods<S>", "factory: DescriptorFactory<S>")
        return "object_get_own_property_descriptors", params, "vm, input, own, factory"
    names = {COLLECT_DESCRIPTORS: "define_properties", DEFINE_PROPERTIES: "object_define_properties",
             OBJECT_CREATE: "object_create"}
    target = "obj: ℕ" if clause == COLLECT_DESCRIPTORS else "target: Value"
    params = ("vm: Calls<S>", "host: Host", target, "input: Value", "own: OwnMethods<S>",
              "method: DefineMethod<S, Bool>")
    if clause == OBJECT_CREATE:
        params += ("create: Option<ℕ> → Option<List<SlotName>> → Eval<S, ℕ>",)
    return names[clause], params, ", ".join(x.split(":")[0] for x in params)


def definition(clause, plan, prefix=""):
    name, params, _ = signature(clause)
    args = ",\n    ".join(params)
    head = f"fn Calls::{prefix}{name}<S>(\n    {args},\n) → Eval<S, Value>"
    if clause == GET_DESCRIPTORS:
        write = "factory.ordinary.create_or_throw(vm.ops, target, key, value)"
        arms = ("Eval::pure(())", write)
        absent, present = arms if plan.skip_absent else reversed(arms)
        return f"""fn OwnMethods::{prefix}copy_descriptor<S>(
    own: OwnMethods<S>,
    vm: Calls<S>,
    factory: DescriptorFactory<S>,
    obj, target: ℕ,
    key: PropertyKey,
) → Eval<S, Unit> {{
    let desc <- own.lookup(obj, key);
    let value <- factory.from_property_descriptor(vm.ops, desc.map(OwnProperty::describe));
    match value {{
        Undefined => {absent},
        _ => {present},
    }}
}}

{head} {{
    let obj <- vm.ops.to_object(input);
    let keys <- own.keys(obj);
    let target <- factory.create(Some(factory.proto), None);
    <- Eval::for_each(keys, own.{prefix}copy_descriptor(vm, factory, obj, target));
    Eval::pure(Object(target))
}}"""
    if clause == COLLECT_DESCRIPTORS:
        return f"""fn OwnMethods::{prefix}read_update<S>(
    own: OwnMethods<S>,
    vm: Calls<S>,
    host: Host,
    props: ℕ,
    key: PropertyKey,
) → Eval<S, Option<PropertyUpdate>> {{
    let desc <- own.lookup(props, key);
    match desc {{
        None => Eval::pure(None),
        Some(p) => if p.enumerable() == {plan.enumerable} {{
            let v <- vm.ops.get_object(props, key);
            let d <- vm.to_property_descriptor(host, v);
            Eval::pure(Some(PropertyUpdate::mk(key, d)))
        }} else {{
            Eval::pure(None)
        }},
    }}
}}

fn OwnMethods::{prefix}prepare<S>(own: OwnMethods<S>, vm: Calls<S>, host: Host, input: Value) → Eval<S, List<PropertyUpdate>> {{
    let props <- vm.ops.to_object(input);
    let keys <- own.keys(props);
    Eval::gather(keys, own.{prefix}read_update(vm, host, props))
}}

{head} {{
    let pending <- own.{prefix}prepare(vm, host, input);
    <- Eval::for_each(pending, λ p => vm.ops.define_property_or_throw(obj, p.key, p.desc, method));
    Eval::pure(Object(obj))
}}"""
    call = "vm.define_properties(host, obj, input, own, method)"
    if clause == DEFINE_PROPERTIES:
        return f"""{head} {{
    match target {{
        Object(obj) => {call},
        _ => vm.ops.error({plan.failure}),
    }}
}}"""
    require(clause == OBJECT_CREATE, "unknown batch operation")
    return f"""{head} {{
    let make: Option<ℕ> → Eval<S, Value> := λ proto => {{
        let obj <- create(proto, None);
        match input {{
            Undefined => Eval::pure(Object(obj)),
            _ => {call},
        }}
    }};
    match target {{
        Object(id) => make(Some(id)),
        Null => make(None),
        _ => vm.ops.error({plan.failure}),
    }}
}}"""


def compare(rule, plan):
    name, params, args = signature(rule.clause)
    return f"""// {rule.label}
{definition(rule.clause, plan, "candidate_")}

theorem Calls::compare_{name}<S>({', '.join(params)}):
    Calls::candidate_{name}({args}) = Calls::{name}({args})
{{
    Refl()
}}"""
