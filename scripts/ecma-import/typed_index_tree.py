"""Reconstruct the index guards and byte address from ESMeta's typed access trees."""
from math import copysign

from object_tree import expression
from source import TYPED_SET, VALID_INDEX
from structured import block, checked, operation, reference, require, unwrap
from typed_create_tree import local
from typed_index_emit import signature
from typed_tree import ordered
from view_tree import check, enum_order


def mathematical_index(expr):
    number = unwrap(expr, "ConversionExpression")
    require(number["op"] == {"ToMath": {}} and reference(number["expr"]) == "index",
            "expected the mathematical value of the index")
    return "i"


def negative_zero(expr):
    n = unwrap(expr, "NumberLiteral")["double"]
    require(type(n) is float and n == 0 and copysign(1, n) < 0, "expected negative zero")


def negative_test(node):
    condition = unwrap(unwrap(node, "IfStep")["cond"], "CompoundCondition")
    same = unwrap(condition["left"], "IsAreCondition")
    left, = same["left"]
    right, = same["right"]
    require(condition["op"] == {"Or": {}} and same["negation"] is False and reference(left) == "index",
            "expected the negative-zero test")
    negative_zero(right)
    below = unwrap(condition["right"], "BinaryCondition")
    require(below["op"] == {"LessThan": {}} and reference(below["left"]) == "index",
            "expected negative indices to be excluded")
    negative_zero(below["right"])


def bounds(nodes):
    integral = unwrap(unwrap(nodes[1], "IfStep")["cond"], "TypeCheckCondition")
    require(integral["ty"] == ["an integral Number"] and integral["negation"] is True
            and reference(integral["expr"]) == "index", "expected an integral Number test")
    negative_test(nodes[2])
    order = ordered(nodes[3], "MakeTypedArrayWithBufferWitnessRecord")
    record, _ = local(nodes[3])
    size, call = local(nodes[6])
    name, args = operation(call)
    require(name == "TypedArrayLength" and list(map(reference, args)) == [record], "wrong length witness")
    end = unwrap(unwrap(nodes[7], "IfStep")["cond"], "BinaryCondition")
    index = mathematical_index(end["left"])
    op, = end["op"]
    require(reference(end["right"]) == size, "unexpected upper bound")
    relation = {"GreaterThanEqual": "<", "GreaterThan": "<="}[op]
    return f"""fn ESMeta::candidate(x: JSNumber) → Option<ℕ> {{
    match Number(x).integral_number() {{
        Some(OfNat(n)) => if x == JSNumber::zero(true) {{ None }} else {{ Some(n) }},
        _ => None,
    }}
}}

fn ESMeta::within(w: TypedWitness, i: ℕ) → Option<Bool> {{
    let outside <- w.out_of_bounds();
    if outside {{ Some(false) }} else {{
        let length <- w.length();
        Some({index} {relation} length)
    }}
}}""", f"""Eval::mk(λ heap => {{
        if heap.buffers(view.buffer).is_detached() {{
            (Ok(Some(false)), heap)
        }} else {{
            match ESMeta::candidate(index) {{
                None => (Ok(Some(false)), heap),
                Some(i) => m.observe(view, {order}, λ w => ESMeta::within(w, i)).run(heap),
            }}
        }}
    }})"""


def address(expr, width, start):
    plus = unwrap(expr, "BinaryExpression")
    product = unwrap(plus["left"], "BinaryExpression")
    require(plus["op"] == {"Add": {}} and product["op"] == {"Mul": {}}
            and reference(product["right"]) == width and reference(plus["right"]) == start,
            "expected an element index scaled by its width, plus a byte offset")
    return f"{mathematical_index(product['left'])} * view.name.element_size() + view.offset"


def cast(node):
    branch = unwrap(node, "IfStep")
    var, big = local(branch["thenStep"])
    other, num = local(branch["elseStep"])
    require(var == other, "the two conversions must bind the same variable")
    for call, expected in ((big, "ToBigInt"), (num, "ToNumber")):
        name, args = operation(checked(call))
        require(name == expected and list(map(reference, args)) == ["value"], "unexpected conversion")
    return var


def access(nodes, write):
    if write:
        number = cast(nodes[0])
        nodes = block(unwrap(nodes[1], "IfStep")["thenStep"])
    else:
        nodes = nodes[1:]
    start, slot = local(nodes[0])
    require(expression(slot) == "_O_.[[ByteOffset]]", "missing element start")
    width, width_call = local(nodes[1])
    index, formula = local(nodes[2])
    tag, type_call = local(nodes[3])
    for call, expected in ((width_call, "TypedArrayElementSize"), (type_call, "TypedArrayElementType")):
        name, args = operation(call)
        require(name == expected and list(map(reference, args)) == ["O"], "unexpected element lookup")
    name, args = operation(unwrap(nodes[4], "PerformStep" if write else "ReturnStep")["expr"])
    expected = "SetValueInBuffer" if write else "GetValueFromBuffer"
    require(name == expected and len(args) == 5 + write and expression(args[0]) == "_O_.[[ViewedArrayBuffer]]"
            and list(map(reference, args[1:3])) == [index, tag], "wrong buffer, byte position or type")
    addr = address(formula, width, start)
    require(args[-2] in ({"TrueLiteral": {}}, {"FalseLiteral": {}}), "expected a Boolean access flag")
    flag = "true" if "TrueLiteral" in args[-2] else "false"
    order = enum_order(args[-1])
    if write:
        require(reference(args[3]) == number, "writing the unconverted value")
        memory = {"seq-cst": "SeqCst", "unordered": "OrderUnordered"}[order]
        call = f"m.write_bytes(view.buffer, bytes, view.name.element_type(), converted, {flag}, {memory}, nan)"
        miss = "()"
    else:
        memory = {"seq-cst": "SequentialRead", "unordered": "UnorderedRead"}[order]
        call = f"m.read_bytes(view.buffer, bytes, view.name.element_type(), {flag}, {memory})"
        miss = "Undefined"
    action = f"""let valid <- m.valid_index(view, index);
    match valid {{
        None => Eval::pure(None),
        Some(true) => match index.element_index() {{
            None => Eval::pure(None),
            Some(i) => {{
                let bytes := {addr};
                {call}
            }},
        }},
        Some(false) => Eval::pure(Some({miss})),
    }}"""
    if not write:
        return "", action
    return f"""fn ESMeta::store_element<S>(m: ViewObjects<S>, view: TypedView, index: JSNumber,
    converted: Numeric, nan: Interchange::Choices) → Eval<ViewHeap<S>, Option<Unit>> {{
    {action}
}}""", """let converted <- if view.name.element_type().is_bigint() {
        m.vm.to_bigint(symbol, value).map(λ z => AsBigInt(z))
    } else {
        m.vm.to_number(symbol, policy, value).map(λ x => AsNumber(x))
    };
    ESMeta::store_element(m, view, index, converted, nan)"""


def witness(rule, body, prose):
    check(rule, body, prose)
    nodes = block(body)
    key = rule.clause
    defs, rhs = bounds(nodes) if key == VALID_INDEX else access(nodes, key == TYPED_SET)
    name, params, args, result = signature(key)
    return f"""{defs}

fn ESMeta::{name}<S>({params}) → Eval<ViewHeap<S>, Option<{result}>> {{
    {rhs}
}}

theorem ESMeta::ViewObjects_{name}_agrees<S>({params}):
    ViewObjects::{name}({args}) = ESMeta::{name}({args})
{{
    Refl()
}}""".lstrip()
