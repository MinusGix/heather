"""Reconstruct public single-property lookups from the independent ESMeta tree."""
from descriptor_tree import attribute, branch, present, result
from display_emit import signature
from reflect_tree import object_guard
from source import FROM_DESCRIPTOR, LOOKUP_OBJECT, LOOKUP_REFLECT
from structured import block, checked, operation, reference, require, unwrap
from typed_create_tree import local
from typed_key_tree import invoke, pair
from write_tree import KEYS


def insertion(step, desc, obj):
    guard, write = branch(step)
    name = present(guard, desc)
    action, = block(write)
    call = unwrap(unwrap(action, "PerformStep")["expr"], "ReturnIfAbruptExpression")
    op, args = operation(call["expr"])
    target, key, value = args
    require(call["check"] is False and op == "CreateDataPropertyOrThrow" and reference(target) == obj,
            "expected ! CreateDataPropertyOrThrow on the new object")
    literal = unwrap(key, "StringLiteral")
    require(literal["form"] == {"SyntaxLiteral": {}} and literal["s"] in KEYS, "wrong descriptor key")
    require(attribute(unwrap(value, "ReferenceExpression")["ref"], desc) == name
            and name == literal["s"].capitalize(), "mismatched field, key or source")
    return KEYS[literal["s"]]


def display(args, nodes, prose):
    desc, = args
    guard, create, assertion, *fields, done = nodes
    cond, absent = branch(guard)
    left, right = pair(cond)
    require(reference(left) == desc and right == result(absent) == {"UndefinedLiteral": {}},
            "expected early return of undefined")
    obj, expr = local(create)
    op, params = operation(expr)
    parent, = params
    intrinsic = unwrap(unwrap(parent, "IntrinsicExpression")["intr"], "Intrinsic")
    require(desc != obj and op == "OrdinaryObjectCreate" and intrinsic == {"base": "Object", "props": ["prototype"]},
            "wrong prototype or allocator")
    literal = f"_{obj}_ is an extensible ordinary object with no own properties"
    fact = unwrap(unwrap(assertion, "AssertStep")["cond"], "ExpressionCondition")
    require(unwrap(fact["expr"], "YetExpression") == {"str": literal, "block": None} and prose == [literal],
            "expected freshness assertion on the result of OrdinaryObjectCreate")
    order = [insertion(step, desc, obj) for step in fields]
    require(len(order) == len(KEYS) and set(order) == set(KEYS.values()) and reference(result(done)) == obj,
            "wrong field set or return value")
    keys = ", ".join(order)
    return f"""match input {{
        None => Eval::pure(Undefined),
        Some(record) => {{
            let id <- factory.create(Some(factory.proto), None);
            let entries := DescriptorEntry::collect(record, [{keys}]);
            <- Eval::for_each(entries, λ slot =>
                factory.ordinary.create_or_throw(ops, id, slot.name.key(), slot.value));
            Eval::pure(Object(id))
        }},
    }}"""


def lookup(clause, args, nodes):
    target, raw = args
    first, second, access, done = nodes
    if clause == LOOKUP_REFLECT:
        obj = target
        reject = object_guard(first, target)
    else:
        require(clause == LOOKUP_OBJECT, "unknown property lookup")
        obj, expr = local(first)
        invoke(checked(expr), "ToObject", target)
        require(obj not in args, "shadowed input in ToObject")
    key, expression = local(second)
    invoke(checked(expression), "ToPropertyKey", raw)
    desc, expression = local(access)
    require(key != desc and {key, desc}.isdisjoint([*args, obj]), "shadowed lookup argument")
    method = unwrap(checked(expression), "InvokeMethodExpression")
    require(attribute(method["access"], obj) == "GetOwnProperty"
            and method["tag"] == {"AfterCall": {"c": "effects"}}
            and list(map(reference, method["args"])) == [key], "wrong own-property lookup")
    invoke(result(done), "FromPropertyDescriptor", desc)
    lines = ["let key <- vm.to_property_key(symbol, digits, input);",
             "let record <- method(id, key);",
             "factory.from_property_descriptor(vm.ops, record.map(OwnProperty::describe))"]
    if clause == LOOKUP_OBJECT:
        return "\n    ".join(["let id <- vm.ops.to_object(target);", *lines])
    steps = "\n            ".join(lines)
    return f"""match target {{
        Object(id) => {{
            {steps}
        }},
        _ => vm.ops.error({reject}),
    }}"""


def witness(rule, body, prose):
    inputs = [k[1:-1] for k, _ in rule.parameters]
    nodes = block(body)
    if rule.clause == FROM_DESCRIPTOR:
        expr = display(inputs, nodes, prose)
    else:
        require(not prose, "unparsed property lookup step")
        expr = lookup(rule.clause, inputs, nodes)
    owner, name, parameters, args = signature(rule.clause)
    params = ", ".join(parameters)
    return f"""fn ESMeta::{name}<S>({params}) → Eval<S, Value> {{
    {expr}
}}

theorem ESMeta::{name}_agrees<S>({params}):
    {owner}::{name}({args}) = ESMeta::{name}({args})
{{
    Refl()
}}"""
