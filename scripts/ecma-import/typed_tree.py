"""Independent Heather projections of the ESMeta buffer and TypedArray trees."""
import math

from source import (ANY_VIEW_OUT, IS_VIEW, LOCAL_SIZE, SHARED_SIZE, TYPED_BUFFER, TYPED_BYTES,
                    TYPED_COUNT, TYPED_LENGTH, TYPED_OFFSET, TYPED_OUT, TYPED_RECORD, TYPED_SIZE)
from structured import block, operation, require, unwrap
from typed_emit import signature
from view_tree import check, enum_order, failure


def ordered(node, expected):
    name, args = operation(unwrap(node, "LetStep")["expr"])
    require(name == expected and len(args) == 2, f"expected {expected} with a memory order")
    return {"seq-cst": "SequentialRead", "unordered": "UnorderedRead"}[enum_order(args[1])]


def positive_zero(node):
    expr = unwrap(unwrap(node, "IfStep")["thenStep"], "ReturnStep")["expr"]
    value = unwrap(expr, "NumberLiteral")["double"]
    require(type(value) is float and value == 0 and math.copysign(1, value) == 1, "expected positive zero")


def getter(key, nodes):
    order = ordered(nodes[3], "MakeTypedArrayWithBufferWitnessRecord")
    positive_zero(nodes[4])
    if key == TYPED_OFFSET:
        value = "Some(w.view.offset)"
    else:
        method, args = operation(unwrap(nodes[5], "LetStep")["expr"])
        require(len(args) == 1, "expected a single TypedArray witness")
        value = {"TypedArrayLength": "w.length()", "TypedArrayByteLength": "w.byte_length()"}[method]
    return f"""m.on_typed(receiver, λ v => m.observe(v, {order}, λ w =>
        (match w.out_of_bounds() {{
            None => None,
            Some(false) => {value},
            Some(true) => Some(0),
        }}).map(Views::size)))"""


def projection(key, nodes):
    if key == TYPED_RECORD:
        return """if buffer.is_detached() {
        Some((TypedWitness::mk(view, buffer, None), events))
    } else {
        let r <- buffer.byte_length(order, agent, events, pick);
        Some((TypedWitness::mk(view, buffer, Some(r.fst)), r.snd))
    }"""
    if key == TYPED_OUT:
        tests = unwrap(unwrap(nodes[-2], "IfStep")["cond"], "CompoundCondition")
        require(tests["op"] == {"Or": {}} and
                all(unwrap(tests[part], "BinaryCondition")["op"] == {"GreaterThan": {}} for part in ("left", "right")),
                "expected strict bounds on the start and the end")
        other = block(unwrap(nodes[5], "IfStep")["elseStep"])
        size = unwrap(unwrap(other[1], "LetStep")["expr"], "BinaryExpression")
        require(size["op"] == {"Mul": {}}, "expected element count times element size")
        return """if w.buffer.is_detached() {
        if w.cached.is_none() { Some(true) } else { None }
    } else {
        let n <- w.cached;
        Some(n < w.view.offset || n < (match w.view.length {
            Some(k) => w.view.offset + k * w.view.name.element_size(), None => n,
        }))
    }"""
    if key == TYPED_LENGTH:
        expr = unwrap(unwrap(nodes[-1], "ReturnStep")["expr"], "MathFuncExpression")
        arg, = expr["args"]
        div = unwrap(arg, "BinaryExpression")
        require(expr["op"] == {"Floor": {}} and div["op"] == {"Div": {}} and
                unwrap(div["left"], "BinaryExpression")["op"] == {"Sub": {}}, "expected a rounded down quotient")
        return """{
        let invalid <- w.out_of_bounds();
        if invalid { None } else {
            match w.view.length {
                Some(count) => Some(count),
                None => if w.buffer.is_fixed() { None } else {
                    w.cached.map(λ size => (size - w.view.offset) / w.view.name.element_size())
                },
            }
        }
    }"""
    if key == TYPED_BYTES:
        expr = unwrap(unwrap(nodes[-1], "ReturnStep")["expr"], "BinaryExpression")
        require(expr["op"] == {"Mul": {}}, "expected the size of complete elements")
        return """{
        let invalid <- w.out_of_bounds();
        if invalid { None } else {
            match w.view.bytes {
                Some(bytes) => Some(bytes),
                None => w.length().map(λ k => k * w.view.name.element_size()),
            }
        }
    }"""
    if key == ANY_VIEW_OUT:
        first = block(unwrap(nodes[0], "IfStep")["thenStep"])[0]
        data = ordered(first, "MakeDataViewWithBufferWitnessRecord")
        typed = ordered(nodes[1], "MakeTypedArrayWithBufferWitnessRecord")
        return f"""match item {{
        WithData(v) => {{
            let result <- v.witness(buffer, {data}, agent, events, pick);
            result.fst.out_of_bounds().map(λ bad => (bad, result.snd))
        }},
        WithElements(v) => {{
            let result <- v.witness(buffer, {typed}, agent, events, pick);
            result.fst.out_of_bounds().map(λ bad => (bad, result.snd))
        }},
    }}"""
    if key == IS_VIEW:
        return "match arg { Object(i) => m.table(i).view().is_some(), _ => false }"
    if key == LOCAL_SIZE:
        positive_zero(nodes[3])
        return f"""if b.is_shared() {{
        m.vm.ops.error({failure(nodes[2])})
    }} else if b.is_detached() {{
        Eval::pure(Some(Number(JSNumber::zero(false))))
    }} else {{
        Eval::pure(Some(Views::size(b.capacity())))
    }}"""
    if key == SHARED_SIZE:
        order = ordered(nodes[3], "ArrayBufferByteLength")
        return f"""if b.is_shared() {{
        m.read_size(b, {order})
    }} else {{
        m.vm.ops.error({failure(nodes[2])})
    }}"""
    if key == TYPED_BUFFER:
        return "m.on_typed(receiver, λ v => Eval::pure(Some(Object(v.buffer))))"
    if key in (TYPED_SIZE, TYPED_OFFSET, TYPED_COUNT):
        return getter(key, nodes)
    raise ValueError(f"unexpected typed view operation {key}")


def witness(rule, body, prose):
    check(rule, body, prose)
    owner, name, generic, params, result, args = signature(rule.clause)
    value = projection(rule.clause, block(body))
    auxiliary = ""
    if rule.clause in (LOCAL_SIZE, SHARED_SIZE):
        auxiliary = f"""fn ESMeta::read_{name}<S>(m: ViewObjects<S>, b: ArrayBuffer) → {result} {{
    {value}
}}

"""
        value = f"m.on_buffer(receiver, λ b => ESMeta::read_{name}(m, b))"
    return f"""{auxiliary}theorem ESMeta::{owner}_{name}_agrees{generic}({params}):
    {owner}::{name}({args}) = {value}
{{
    Refl()
}}"""
