"""Recover word reads from ESMeta, independently checking both zero signs and truncation."""
from math import copysign

from source import NUMBER_SIZES
from structured import block, reference, require, unwrap, variable
from width_tree import binary, call, conversion, high_bit, number, power


def zero(node, sign):
    value = unwrap(node, "NumberLiteral")["double"]
    require(type(value) in (int, float) and value == 0 and copysign(1, value) == sign, "wrong signed zero")


def guard(step, n):
    branch = unwrap(step, "IfStep")
    cond = unwrap(branch["cond"], "CompoundCondition")
    left = unwrap(cond["left"], "PredicateCondition")
    require(cond["op"] == {"Or": {}} and left["op"] == {"Finite": {}} and left["negation"] is True
            and reference(left["expr"]) == n, "expected nonfinite test on the converted Number")
    right = unwrap(cond["right"], "IsAreCondition")
    require(right["negation"] is False and list(map(reference, right["left"])) == [n] and len(right["right"]) == 2,
            "expected a test for either zero")
    zero(right["right"][0], 1)
    zero(right["right"][1], -1)
    require(branch["elseStep"] is None, "expected fallthrough")
    zero(unwrap(branch["thenStep"], "ReturnStep")["expr"], 1)


def returned(step):
    return conversion(unwrap(step, "ReturnStep")["expr"], "ToNumber")


def reading(rule, body):
    steps = block(body, anchors=True)
    require(len(steps) in (5, 6), "expected conversion, guard, truncation, modulus, optional high bit and return")
    # Two informative notes refer to these numbered steps.
    anchors = {("ToUint32", 5): "step-touint32-return", ("ToUint16", 4): "step-touint16-mod"}
    for index, step in enumerate(body["BlockStep"]["block"]["StepBlock"]["steps"], 1):
        key = anchors.get((rule.name, index))
        expected = {"Directive": {"name": "id", "values": [key]}} if key else None
        require(step["SubStep"]["directive"] == expected, "changed width note anchor")
    param = rule.parameters[0][0].strip("_")
    n = call(steps[0], "ToNumber", param, False)
    guard(steps[1], n)
    let = unwrap(steps[2], "LetStep")
    z = variable(let["variable"])
    trunc = unwrap(let["expr"], "MathFuncExpression")
    require(trunc["op"] == {"Truncate": {}} and len(trunc["args"]) == 1
            and reference(conversion(trunc["args"][0], "ToMath")) == n, "expected truncation")
    residue = unwrap(steps[3], "LetStep")
    word = variable(residue["variable"])
    require(len({param, n, z, word}) == 4, "duplicate binding")
    left, right = binary(residue["expr"], "Mod")
    width = power(right)
    require(reference(left) == z and 1 <= number(width) <= 53, "expected modulus of a truncated integer")
    require(reference(returned(steps[-1])) == word, "expected the residue")
    if len(steps) == 6:
        high_bit(steps[4], word, width, returned)
    return len(steps) == 6, number(width)


def witness(rule, body):
    sign, width = reading(rule, body)
    name = NUMBER_SIZES[rule.name]
    bits = f"BigN::word({width}, JSWord::integer(n))"
    value = f"{bits}.to_int()" if sign else f"OfNat({bits}.to_nat())"
    return f"""theorem ESMeta::{name}_agrees<S>(vm: Calls<S>, symbol: ℕ, p: NumericText::Policy, a: Value, s: S):
    vm.{name}(symbol, p, a).run(s) =
    vm.to_number(symbol, p, a).map(λ n => SafeInteger::from_integer({value})).run(s)
{{
    JSWord::converted(vm, symbol, p, a, s, {str(sign).lower()}, {width})
}}"""
