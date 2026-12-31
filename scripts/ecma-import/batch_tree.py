"""Project the descriptor loops from ESMeta's independent tree."""
from batch_emit import signature
from descriptor_tree import attribute, branch, result
from reflect_tree import object_guard
from source import COLLECT_DESCRIPTORS, DEFINE_PROPERTIES, GET_DESCRIPTORS, OBJECT_CREATE
from structured import block, checked, operation, reference, require, unwrap, variable
from typed_create_tree import local
from typed_key_tree import invoke, pair


def loop(step, collection):
    each = unwrap(step, "ForEachStep")
    require(each["forward"] is True and each["ty"] is None and reference(each["expr"]) == collection,
            "expected forward iteration of the selected list")
    return variable(each["variable"]), block(each["body"])


def method(expr, base, name, *args):
    call = unwrap(checked(expr), "InvokeMethodExpression")
    require(call["tag"] == {"AfterCall": {"c": "effects"}} and attribute(call["access"], base) == name
            and tuple(map(reference, call["args"])) == args, f"expected ? {base}.[[{name}]]{args}")


def and_test(guard):
    condition = unwrap(guard, "CompoundCondition")
    require(condition["op"] == {"And": {}}, "expected conjunction")
    return condition["left"], condition["right"]


def excludes(test, name, literal):
    left, right = pair(test, negative=True)
    require(reference(left) == name and right == {literal: {}}, f"expected exclusion of {literal}")


def field(expr, record):
    return attribute(unwrap(expr, "ReferenceExpression")["ref"], record)


def append(step, pending, key, desc):
    node = unwrap(step, "AppendStep")
    record = unwrap(node["elem"], "RecordExpression")
    require(variable(node["ref"]) == pending and record["tname"] == "Record"
            and record["form"] == {"SyntaxLiteral": {"prefix": "the"}}, "wrong update record or accumulator")
    fields = [(unwrap(k, "FieldLiteral")["name"], reference(v)) for k, v in record["fields"]]
    require(fields == [("Key", key), ("Descriptor", desc)], "wrong key or descriptor in append")


def collect(args, steps):
    target, source = args
    box, snapshot, init, reads, writes, done = steps
    props, first = local(box)
    invoke(checked(first), "ToObject", source)
    keys, second = local(snapshot)
    method(second, props, "OwnPropertyKeys")
    pending, expr = local(init)
    require(unwrap(expr, "ListExpression")["form"] == {"EmptyList": {"isNewUsed": True, "typeDesc": None}},
            "expected a fresh empty list")
    key, (lookup, select) = loop(reads, keys)
    current, lookup_expr = local(lookup)
    method(lookup_expr, props, "GetOwnProperty", key)
    guard, body = branch(select)
    exists, flag = and_test(guard)
    excludes(exists, current, "UndefinedLiteral")
    name, value = pair(flag)
    require(field(name, current) == "Enumerable" and value in ({"TrueLiteral": {}}, {"FalseLiteral": {}}),
            "expected a test of the current Enumerable attribute")
    take = "true" if "TrueLiteral" in value else "false"
    get, convert, push = block(body)
    obj, fetch = local(get)
    invoke(checked(fetch), "Get", props, key)
    desc, read = local(convert)
    invoke(checked(read), "ToPropertyDescriptor", obj)
    append(push, pending, key, desc)
    item, (define,) = loop(writes, pending)
    operation_name, (base, k, d) = operation(checked(unwrap(define, "PerformStep")["expr"]))
    require(operation_name == "DefinePropertyOrThrow" and reference(base) == target
            and field(k, item) == "Key" and field(d, item) == "Descriptor", "wrong definition dispatch")
    binders = [*args, props, keys, pending, key, current, obj, desc, item]
    require(reference(result(done)) == target and len(set(binders)) == len(binders),
            "unexpected result or shadowed binding in property loops")
    return f"""let read: ℕ → PropertyKey → Eval<S, Option<PropertyUpdate>> := λ src k => {{
        let slot <- own.lookup(src, k);
        match slot {{
            None => Eval::pure(None),
            Some(p) => if p.enumerable() == {take} {{
                let raw <- vm.ops.get_object(src, k);
                let record <- vm.to_property_descriptor(host, raw);
                Eval::pure(Some(PropertyUpdate::mk(k, record)))
            }} else {{ Eval::pure(None) }},
        }}
    }};
    let load: Eval<S, List<PropertyUpdate>> := {{
        let src <- vm.ops.to_object(input);
        let ks <- own.keys(src);
        Eval::gather(ks, read(src))
    }};
    let updates <- load;
    <- Eval::for_each(updates, λ entry => vm.ops.define_property_or_throw(obj, entry.key, entry.desc, method));
    Eval::pure(Object(obj))"""


def define(args, steps):
    guard, done = steps
    error = object_guard(guard, args[0])
    invoke(checked(result(done)), "ObjectDefineProperties", *args)
    return f"""match target {{
        Object(id) => vm.define_properties(host, id, input, own, method),
        _ => vm.ops.error({error}),
    }}"""


def create(args, steps):
    proto, source = args
    check, make, choose, done = steps
    guard, fail = branch(check)
    is_object, non_null = and_test(guard)
    test = unwrap(is_object, "TypeCheckCondition")
    require(test["negation"] is True and test["ty"] == ["an Object"] and reference(test["expr"]) == proto,
            "expected a test for an Object prototype")
    excludes(non_null, proto, "NullLiteral")
    error = unwrap(fail, "ThrowStep")["name"]
    require(error in ("TypeError", "RangeError"), "unexpected creation error")
    obj, expr = local(make)
    invoke(expr, "OrdinaryObjectCreate", proto)
    test, then = branch(choose)
    excludes(test, source, "UndefinedLiteral")
    finish, = block(then)
    invoke(checked(result(finish)), "ObjectDefineProperties", obj, source)
    require(obj not in args and reference(result(done)) == obj, "expected return of the fresh object")
    return f"""let allocate: Option<ℕ> → Eval<S, Value> := λ parent => {{
        let fresh <- create(parent, None);
        match input {{
            Undefined => Eval::pure(Object(fresh)),
            _ => vm.define_properties(host, fresh, input, own, method),
        }}
    }};
    match target {{
        Object(id) => allocate(Some(id)),
        Null => allocate(None),
        _ => vm.ops.error({error}),
    }}"""


def descriptors(args, steps):
    source, = args
    box, snapshot, make, loop_step, done = steps
    obj, first = local(box)
    invoke(checked(first), "ToObject", source)
    keys, second = local(snapshot)
    method(second, obj, "OwnPropertyKeys")
    target, expr = local(make)
    op, params = operation(expr)
    parent, = params
    intrinsic = unwrap(unwrap(parent, "IntrinsicExpression")["intr"], "Intrinsic")
    require(op == "OrdinaryObjectCreate" and intrinsic == {"base": "Object", "props": ["prototype"]},
            "expected a new dictionary with Object.prototype")
    key, body = loop(loop_step, keys)
    read, render, test = body
    desc, lookup = local(read)
    method(lookup, obj, "GetOwnProperty", key)
    value, call = local(render)
    invoke(call, "FromPropertyDescriptor", desc)
    require(len({source, obj, keys, target, key, desc, value}) == 7, "shadowed variable in descriptor copy")
    guard, perform = branch(test)
    excludes(guard, value, "UndefinedLiteral")
    write = unwrap(unwrap(perform, "PerformStep")["expr"], "ReturnIfAbruptExpression")
    require(write["check"] is False, "expected an asserted normal property creation")
    invoke(write["expr"], "CreateDataPropertyOrThrow", target, key, value)
    require(reference(result(done)) == target, "expected the dictionary as the result")
    return """let source <- vm.ops.to_object(input);
    let snapshot <- own.keys(source);
    let output <- factory.create(Some(factory.proto), None);
    <- Eval::for_each(snapshot, λ k => {
        let current <- own.lookup(source, k);
        let child <- factory.from_property_descriptor(vm.ops, current.map(OwnProperty::describe));
        match child {
            Undefined => Eval::pure(()),
            _ => factory.ordinary.create_or_throw(vm.ops, output, k, child),
        }
    });
    Eval::pure(Object(output))"""


def witness(rule, body, prose):
    require(not prose, "unparsed step in object property operations")
    args = [name[1:-1] for name, _ in rule.parameters]
    require(len(set(args)) == len(args), "expected distinct inputs")
    handlers = {COLLECT_DESCRIPTORS: collect, DEFINE_PROPERTIES: define, OBJECT_CREATE: create,
                GET_DESCRIPTORS: descriptors}
    expr = handlers[rule.clause](args, block(body))
    name, parameters, inputs = signature(rule.clause)
    params = ", ".join(parameters)
    return f"""fn ESMeta::{name}<S>({params}) → Eval<S, Value> {{
    {expr}
}}

theorem ESMeta::{name}_agrees<S>({params}):
    Calls::{name}({inputs}) = ESMeta::{name}({inputs})
{{
    Refl()
}}"""
