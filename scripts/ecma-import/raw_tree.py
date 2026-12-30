"""Read the JSON operation trees and specialize the conversion table by row."""
import re

from element_table import TAGS, XREF
from element_tree import contains, yields
from source import RAW_READ, RAW_WRITE
from structured import block, reference, require, unwrap, variable
from width_tree import binary, conversion, number

FORMATS = {"float16": "half", "float32": "single", "float64": "double"}


def prose(node):
    step, = block(node)
    expr = unwrap(unwrap(step, "YetStep")["expr"], "YetExpression")
    require(expr["block"] is None, "unexpected nested byte algorithm")
    return expr["str"]


def binding(node, seen):
    match = re.fullmatch(r"Let _([A-Za-z][A-Za-z0-9]*)_ be (.+)\.", prose(node))
    require(match and match[1] not in seen, "expected a fresh binding in the byte algorithm")
    return match[1], match[2]


def branch(node, alternative=False):
    d = unwrap(node, "IfStep")
    require((d["elseStep"] is not None) == alternative, "unexpected byte fallback")
    return d["cond"], d["thenStep"], d["elseStep"]


def reverse(node, endian, bs):
    cond, yes, _ = branch(node)
    test = unwrap(cond, "IsAreCondition")
    flag, = test["left"]
    require(test["negation"] is False and test["right"] == [{"FalseLiteral": {}}]
            and reference(flag) == endian, "wrong byte order")
    require(prose(yes) == f"reverse the order of the elements of _{bs}_.", "expected reversal of the byte list")


def size(node, t, seen):
    width, rhs = binding(node, seen)
    require(rhs == f"the Element Size value specified in {XREF} for Element Type _{t}_", "wrong size lookup")
    return width


def returns(node, tag, value):
    result = unwrap(unwrap(node, "ReturnStep")["expr"], "ConversionExpression")
    require(result["op"] == {tag: {}} and reference(result["expr"]) == value
            and result["form"] == {"Text": {"article": "the", "pre": "that corresponds to"}},
            "expected the numeric value corresponding to the decoded field")


def load(steps, args):
    t, bs, little = args
    require(len(steps) == 8, "expected the three IEEE reads followed by the integer cases")
    width = size(steps[0], t, args)
    reverse(steps[1], little, bs)
    seen = set(args) | {width}
    lanes = {}
    head = f"the byte elements of _{bs}_ concatenated and interpreted as a "
    for node in steps[2:5]:
        test, yes, _ = branch(node)
        kind, = contains(test, t, False)
        bind, guard, result = block(yes)
        v, rhs = binding(bind, seen)
        code = re.fullmatch(r"little-endian bit string encoding of an IEEE 754-2019 binary(16|32|64) value",
                            rhs.removeprefix(head))
        require(code and rhs.startswith(head) and kind == "float" + code[1], "wrong IEEE read")
        lanes[kind] = FORMATS[kind]
        condition, nan, _ = branch(guard)
        check = unwrap(condition, "TypeCheckCondition")
        require(check["ty"] == ["a Na N"] and check["negation"] is False
                and reference(check["expr"]) == v, "expected an ESMeta NaN guard")
        require(unwrap(nan, "ReturnStep")["expr"] == {"NumberLiteral": {"double": "NaN"}}, "expected NaN")
        returns(result, "ToNumber", v)
    test, yes, no = branch(steps[5], True)
    unsigned = yields(test, t)
    lhs, positive = binding(yes, seen)
    other, signed = binding(no, seen)
    require(positive == head + "bit string encoding of an unsigned little-endian binary number"
            and signed == head + "bit string encoding of a binary little-endian two's complement number of bit length "
            + f"_{width}_ × 8" and lhs == other, "wrong integer encoding or binding")
    test, yes, _ = branch(steps[6])
    big = yields(test, t)
    returns(yes, "ToBigInt", lhs)
    returns(steps[7], "ToNumber", lhs)
    require(set(lanes) == FORMATS.keys() and unsigned == "t.is_unsigned()" and big == "t.is_bigint()",
            "wrong raw byte dispatch")
    return lanes


def closure(node, var, value, seen):
    assignment = unwrap(node, "LetStep")
    dest = variable(assignment["variable"])
    math = conversion(assignment["expr"], "ToMath")
    marker = unwrap(math, "ReturnIfAbruptExpression")
    invoke = unwrap(marker["expr"], "InvokeAbstractClosureExpression")
    actual, = invoke["args"]
    require(marker["check"] is False and variable(invoke["ref"]) == var and reference(actual) == value
            and dest not in seen, "expected ! on the selected conversion")
    return dest


def store(steps, args):
    t, value, little = args
    node, change, end = steps
    bs = reference(unwrap(end, "ReturnStep")["expr"])
    require(bs not in args, "raw output shadows an input")
    reverse(change, little, bs)
    lanes = {}
    for _ in range(3):
        test, yes, node = branch(node, True)
        tag, = contains(test, t, False)
        out, expr = binding(yes, args)
        width = int(tag.removeprefix("float")) if tag in FORMATS else 0
        require(out == bs and width in (16, 32, 64), "wrong floating tag or output binding")
        fmt = f"IEEE 754-2019 binary{width} format"
        expected = (f"the {fmt} encoding of _{value}_" if width == 64 else
                    f"the result of converting _{value}_ to {fmt} using roundTiesToEven mode")
        action, order, payload, policy = expr.split(". ")
        require(action == f"a List whose elements are the {width // 8} bytes that are {expected}"
                and order == "The bytes are arranged in little endian order", "wrong IEEE write")
        require(payload == f"If _{value}_ is *NaN*, _{bs}_ may be set to any implementation chosen {fmt} NaN encoding"
                and policy == "An implementation must always choose the same encoding for each "
                "implementation distinguishable *NaN* value", "unexpected NaN policy")
        lanes[tag] = FORMATS[tag]
    require(set(lanes) == FORMATS.keys(), "missing floating tag")
    length, select, call, sign = block(node)
    seen = set(args) | {bs}
    n = size(length, t, seen)
    seen.add(n)
    op, rhs = binding(select, seen)
    require(rhs == f"the abstract operation named in the “Conversion Operation” column of {XREF} for Element Type _{t}_",
            "wrong conversion source")
    seen.add(op)
    v = closure(call, op, value, seen)
    condition, yes, no = branch(sign, True)
    lhs, zero = binary(condition, "GreaterThanEqual", "BinaryCondition")
    require(reference(lhs) == v and number(zero) == 0, "wrong sign test")
    for arm, kind in [(yes, ""), (no, "two's complement ")]:
        require(prose(arm) == f"Let _{bs}_ be a List whose elements are the _{n}_-byte binary {kind}encoding "
                f"of _{v}_. The bytes are ordered in little endian order.", "unexpected integer encoding")
    return lanes


def witness(rule, body):
    args = [x.strip("_") for x, _ in rule.parameters]
    lanes = {RAW_READ: load, RAW_WRITE: store}[rule.clause](block(body), args)
    require({r.tag for r in rule.elements} == TAGS.keys(), "incomplete element table")
    rows = []
    for row in rule.elements:
        tag = row.tag
        if tag in lanes:
            name = lanes[tag]
            result = (f"Interchange::read_{name}(RawBytes::order(little, bs))" if rule.clause == RAW_READ
                      else f"Interchange::write_{name}(v, nan.{name})")
        elif rule.clause == RAW_READ:
            result = (f"RawBytes::to_integer({row.size}, t.is_unsigned(), t.is_bigint(), "
                      "RawBytes::order(little, bs))")
        else:
            op = row.operation.removeprefix("To")
            result = f"RawBytes::from_integer({row.size}, Some(Use{op}), v)"
        rows.append(f"        E{TAGS[tag]} => {result},")
    cases = "\n".join(rows)
    if rule.clause == RAW_READ:
        return f"""theorem ESMeta::from_raw_bytes_agrees(t: ArrayElement, bs: List<u8>, little: Bool):
    t.from_raw_bytes(bs, little) = match t {{
{cases}
    }}
{{
    match t {{ _ => Refl() }}
}}"""
    return f"""theorem ESMeta::to_raw_bytes_agrees(t: ArrayElement, v: Numeric, little: Bool, nan: Interchange::Choices):
    t.to_raw_bytes(v, little, nan) = RawBytes::arrange(little, match t {{
{cases}
    }})
{{
    match t {{ _ => Refl() }}
}}"""
