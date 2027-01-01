"""Reconstruct public single-property lookups from the independent ESMeta tree."""
from descriptor_tree import attribute, branch, present, result
from display_emit import signature
from reflect_tree import object_guard
from source import FROM_DESCRIPTOR, LOOKUP_OBJECT, LOOKUP_REFLECT
from source import HAS_OWN, OBJECT_HAS_OWN, PROTO_HAS_OWN, IS_ENUMERABLE, OWN_TESTS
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


def own_record(node, obj, key):
    desc, expression = local(node)
    method = unwrap(checked(expression), "InvokeMethodExpression")
    require(attribute(method["access"], obj) == "GetOwnProperty"
            and method["tag"] == {"AfterCall": {"c": "effects"}}
            and list(map(reference, method["args"])) == [key], "wrong own-property lookup")
    return desc


def own_test(clause, args, body):
    # Keep the order from the tree, independently of the text reader.
    # A step label must stay attached to the conversion it identifies.
    nodes = block(body, anchors=True)
    items = unwrap(unwrap(body, "BlockStep")["block"], "StepBlock")["steps"]
    labels = [unwrap(item, "SubStep")["directive"] for item in items]
    lines = []
    used = set(args)
    if clause == HAS_OWN:
        obj, key = args
    else:
        if clause == OBJECT_HAS_OWN:
            receiver, raw = args
            anchor = None
        else:
            raw, = args
            receiver = None
            anchor = {PROTO_HAS_OWN: "hasownproperty", IS_ENUMERABLE: "propertyisenumerable"}[clause]
        values = {}
        for step, label in zip(nodes[:2], labels[:2], strict=True):
            name, expr = local(step)
            op, operands = operation(checked(expr))
            require(name not in used and op not in values, "shadowed or repeated coercion")
            used.add(name)
            values[op] = name
            value, = operands
            if op == "ToObject":
                if receiver is None:
                    require(value == {"ThisLiteral": {"hasArticle": False}}, "expected this value")
                else:
                    require(reference(value) == receiver, "wrong own test receiver")
                lines.append("let id <- vm.ops.to_object(target);")
            else:
                require(op == "ToPropertyKey" and reference(value) == raw, "wrong own test key")
                lines.append("let key <- vm.to_property_key(symbol, digits, input);")
            if anchor:
                require(label == {"Directive": {"name": "id", "values": [f"step-{anchor}-{op.lower()}"]}},
                        "wrong own test conversion label")
            else:
                require(label is None, "unexpected Object.hasOwn directive")
        obj, key = values["ToObject"], values["ToPropertyKey"]
        nodes, labels = nodes[2:], labels[2:]
    require(all(tag is None for tag in labels), "unexpected own test directive")
    if clause in (OBJECT_HAS_OWN, PROTO_HAS_OWN):
        done, = nodes
        invoke(checked(result(done)), "HasOwnProperty", obj, key)
        lines.append("OwnLookup::has_own_property(method, id, key)")
    else:
        access, missing, done = nodes
        desc = own_record(access, obj, key)
        require(desc not in used, "shadowed descriptor")
        condition, no = branch(missing)
        left, right = pair(condition)
        require(reference(left) == desc and right == {"UndefinedLiteral": {}}
                and result(no) == {"FalseLiteral": {}}, "wrong absent property result")
        if clause == HAS_OWN:
            require(result(done) == {"TrueLiteral": {}}, "wrong own-property result")
            hit = "Some(_) => Eval::pure(true),"
            lines.append("let record <- method(obj, k);")
        else:
            ref = unwrap(result(done), "ReferenceExpression")["ref"]
            require(attribute(ref, desc) == "Enumerable", "expected Enumerable of the own descriptor")
            hit = "Some(cell) => Eval::pure(cell.enumerable()),"
            lines.append("let record <- method(id, key);")
        lines.extend(["match record {", "    None => Eval::pure(false),", "    " + hit, "}"])
    return "\n    ".join(lines)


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
    desc = own_record(access, obj, key)
    require(key != desc and {key, desc}.isdisjoint([*args, obj]), "shadowed lookup argument")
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
    if rule.clause == FROM_DESCRIPTOR:
        expr = display(inputs, block(body), prose)
    else:
        require(not prose, "unparsed property lookup step")
        expr = (own_test(rule.clause, inputs, body) if rule.clause in OWN_TESTS
                else lookup(rule.clause, inputs, block(body)))
    owner, name, parameters, args = signature(rule.clause)
    params = ", ".join(parameters)
    ty = "Bool" if rule.clause in OWN_TESTS else "Value"
    return f"""fn ESMeta::{name}<S>({params}) → Eval<S, {ty}> {{
    {expr}
}}

theorem ESMeta::{name}_agrees<S>({params}):
    {owner}::{name}({args}) = ESMeta::{name}({args})
{{
    Refl()
}}"""
