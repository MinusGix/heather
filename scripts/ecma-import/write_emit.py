"""Compile the field reads, final consistency check and both public callers."""
from proof_groups import compare_group
from descriptor_schema import FIELDS
from source import DEFINE_OBJECT, DEFINE_REFLECT, DEFINE_THROW, NON_ENUMERABLE, TO_DESCRIPTOR
from structured import require
from write_model import FLAGS, METHODS


def field(name):
    return {"Get": "getter", "Set": "setter"}.get(name, name.lower())


def key(name):
    return field(name.capitalize()).capitalize() + "Key"


def access(step):
    prop = f"{key(step.name)}, {step.when}"
    if step.field in METHODS:
        rhs = f"method({prop}, {step.failure})"
    else:
        rhs = f"attribute({prop})"
        if step.field in FLAGS:
            rhs += ".map(λ v => v.map(host.to_boolean))"
    return f"let {field(step.field)} <- {rhs};"


def read(plan, prefix):
    reads = "\n    ".join(map(access, plan.steps))
    values = ", ".join(map(field, FIELDS))
    return f"""fn PropertyOps::{prefix}read_attribute<S>(
    ops: PropertyOps<S>,
    obj: ℕ,
    name: DescriptorKey,
    when: Bool,
) → Eval<S, Option<Value>> {{
    let present <- ops.has_property(obj, name.key());
    if present == when {{ ops.get_object(obj, name.key()).map(λ v => Some(v)) }} else {{ Eval::pure(None) }}
}}

fn Calls::{prefix}read_accessor<S>(
    vm: Calls<S>,
    obj: ℕ,
    name: DescriptorKey,
    when: Bool,
    failure: Allocation,
) → Eval<S, Option<Option<ℕ>>> {{
    let field <- vm.ops.{prefix}read_attribute(obj, name, when);
    match field {{
        None => Eval::pure(None),
        Some(v) => {{
            if ! v.is_callable(vm.has_call) && ! (v == Undefined) {{
                return vm.ops.error(failure);
            }}
            let method := match v {{
                Object(id) => Some(id),
                _ => None,
            }};
            Eval::pure(Some(method))
        }},
    }}
}}

fn DescriptorInput::{prefix}checked(d: DescriptorInput) → Option<PropertyDescriptor> {{
    if d.getter.is_some() || d.setter.is_some() {{
        if d.value.is_some() || d.writable.is_some() {{
            return None;
        }}
    }}
    let fields := match (d.value, d.writable, d.getter, d.setter) {{
        (Some(v), w, _, _) => ValueField(v, w),
        (_, Some(w), _, _) => WritableField(w),
        (_, _, Some(g), p) => GetterField(g, p),
        (_, _, _, Some(p)) => SetterField(p),
        _ => GenericFields,
    }};
    Some(PropertyDescriptor::mk(fields, d.enumerable, d.configurable))
}}

fn DescriptorInput::{prefix}scan<S>(host: Host, attribute: FieldRead<S>, method: MethodRead<S>) → Eval<S, DescriptorInput> {{
    {reads}
    Eval::pure(DescriptorInput::mk({values}))
}}

fn Calls::{prefix}read_fields<S>(vm: Calls<S>, host: Host, obj: ℕ) → Eval<S, DescriptorInput> {{
    DescriptorInput::{prefix}scan(host, vm.ops.{prefix}read_attribute(obj), vm.{prefix}read_accessor(obj))
}}

fn Calls::{prefix}to_property_descriptor<S>(vm: Calls<S>, host: Host, input: Value) → Eval<S, PropertyDescriptor> {{
    match input {{
        Object(obj) => {{
            let fields <- vm.{prefix}read_fields(host, obj);
            match fields.{prefix}checked() {{
                None => vm.ops.error({plan.mixed}),
                Some(d) => Eval::pure(d),
            }}
        }},
        _ => vm.ops.error({plan.failure}),
    }}
}}"""


def signature(clause):
    if clause == TO_DESCRIPTOR:
        return "Calls", "to_property_descriptor", "S", ("vm: Calls<S>", "host: Host", "input: Value"), "vm, host, input"
    if clause == DEFINE_THROW:
        params = ("ops: PropertyOps<S>", "obj: ℕ", "key: PropertyKey",
                  "desc: PropertyDescriptor", "method: DefineMethod<S, Bool>")
        return "PropertyOps", "define_property_or_throw", "S", params, "ops, obj, key, desc, method"
    if clause == NON_ENUMERABLE:
        params = ("ops: PropertyOps<S>", "obj: ℕ", "key: PropertyKey", "v: Value", "method: DefineMethod<S, Bool>")
        return "PropertyOps", "create_non_enumerable", "S", params, "ops, obj, key, v, method"
    require(clause in (DEFINE_REFLECT, DEFINE_OBJECT), "unknown public definition")
    reflect = clause == DEFINE_REFLECT
    params = ("vm: Calls<S>", "host: Host", "symbol: ℕ", "digits: DecimalFormat",
              "target, input, attributes: Value", "method: DefineMethod<S, " + ("A" if reflect else "Bool") + ">")
    name = "reflect_define_property" if reflect else "object_define_property"
    return "Calls", name, "S, A" if reflect else "S", params, "vm, host, symbol, digits, target, input, attributes, method"


def definition(clause, plan, prefix=""):
    if clause == TO_DESCRIPTOR:
        return read(plan, prefix)
    owner, name, generic, params, _ = signature(clause)
    parameters = ",\n    ".join(params)
    heading = f"fn {owner}::{prefix}{name}<{generic}>(\n    {parameters},\n)"
    if clause == NON_ENUMERABLE:
        return f"""{heading} → Eval<S, Unit> {{
    let d := DataProperty(v, {plan.writable}, {plan.enumerable}, {plan.configurable}).describe();
    ops.define_property_or_throw(obj, key, d, method)
}}"""
    if clause == DEFINE_THROW:
        return f"""{heading} → Eval<S, Unit> {{
    let success <- method(obj, key, desc);
    if success == {plan.test} {{ ops.error({plan.failure}) }} else {{ Eval::pure(()) }}
}}"""
    if clause == DEFINE_REFLECT:
        require(plan.operation == "[[DefineOwnProperty]]", "expected a Boolean definition")
        result, call = "A", "method(obj, key, desc)"
    else:
        require(plan.operation == "DefinePropertyOrThrow", "expected a throwing definition")
        result = "Value"
        call = "vm.ops.define_property_or_throw(obj, key, desc, method).map(λ _ => target)"
    return f"""{heading} → Eval<S, {result}> {{
    match target {{
        Object(obj) => {{
            let key <- vm.to_property_key(symbol, digits, input);
            let desc <- vm.to_property_descriptor(host, attributes);
            {call}
        }},
        _ => vm.ops.error({plan.failure}),
    }}
}}"""


def compare(rule, plan):
    return compare_group(rule, definition(rule.clause, plan, "candidate_"))
