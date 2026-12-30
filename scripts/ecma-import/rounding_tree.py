"""Read the ESMeta trees independently. Compare with a signed integer result or saturation after rounding."""
import re

from number_width_tree import returned, zero
from source import BYTE_CLAMP, FLOAT_ROUNDING
from structured import block, require, unwrap, reference, variable
from width_tree import binary, call, conversion, number


def prose(step):
    fragment = unwrap(unwrap(step, "YetStep")["expr"], "YetExpression")
    require(fragment["block"] is None, "nested prose in rounding")
    return fragment["str"]


def branch(step):
    data = unwrap(step, "IfStep")
    require(data["elseStep"] is None, "unexpected rounding fallback")
    return data["cond"], unwrap(data["thenStep"], "ReturnStep")["expr"]


def equality(node, n):
    test = unwrap(node, "IsAreCondition")
    require(test["negation"] is False and list(map(reference, test["left"])) == [n], "wrong equality")
    return [unwrap(t, "NumberLiteral")["double"] for t in test["right"]]


def plus_one(expr, f):
    left, right = binary(expr, "Add")
    require(reference(left) == f and number(right) == 1, "wrong successor")


def clamp(steps, param, n):
    test, result = branch(steps[1])
    require(equality(test, n) == ["NaN"], "expected NaN")
    zero(result, 1)
    found = re.fullmatch(rf"Let _([A-Za-z][A-Za-z0-9]*)_ be the extended mathematical value of _{n}_\.", prose(steps[2]))
    require(found, "expected the extended mathematical value")
    binding = unwrap(steps[3], "LetStep")
    x = variable(binding["variable"])
    saturated = unwrap(binding["expr"], "ClampExpression")
    require(reference(saturated["target"]) == found[1] and number(saturated["lower"]) == 0
            and number(saturated["upper"]) == 255, "wrong clamp input or bounds")
    binding = unwrap(steps[4], "LetStep")
    f = variable(binding["variable"])
    require(len({param, n, found[1], x, f}) == 5, "reused binding")
    floor = unwrap(binding["expr"], "MathFuncExpression")
    require(floor["op"] == {"Floor": {}} and list(map(reference, floor["args"])) == [x], "wrong floor")
    for i, op in enumerate(("LessThan", "GreaterThan"), 5):
        condition, result = branch(steps[i])
        result = conversion(result, "ToNumber")
        a, b = binary(condition, op, "BinaryCondition")
        y, d = binary(b, "Add")
        require(reference(a) == x and reference(y) == f and unwrap(d, "DecimalMathValueLiteral")["n"] == 0.5,
                "wrong midpoint")
        if i == 5:
            require(reference(result) == f, "wrong round down")
        else:
            plus_one(result, f)
    require(prose(steps[7]) == f"If _{f}_ is even, return 𝔽(_{f}_).", "wrong tie")
    plus_one(returned(steps[8]), f)
    return "saturate"


def integral(node, n):
    test = unwrap(node, "TypeCheckCondition")
    require(reference(test["expr"]) == n and test["negation"] is False and test["ty"] == ["an integral Number"],
            "expected an integral Number")


def interval(step, n, sign, half):
    condition, output = branch(step)
    zero(output, sign)
    a, b = binary(condition, "And", "CompoundCondition")
    t, x = binary(a, "LessThan", "BinaryCondition")
    u, y = binary(b, "GreaterThanEqual" if sign < 0 and half else "GreaterThan", "BinaryCondition")
    require(reference(t) == reference(u) == n, "wrong interval input")
    zero(y if sign > 0 else x, sign)
    end = unwrap(x if sign > 0 else y, "NumberLiteral")["double"]
    require(type(end) in (int, float) and end == sign * (0.5 if half else 1), "wrong endpoint")


def direction(steps, n):
    operation = {
        f"Return the integral Number nearest _{n}_ in the direction of *+0*<sub>𝔽</sub>.": "truncate",
        f"Return the smallest (closest to -∞) integral Number value that is not less than _{n}_.": "ceil",
        f"Return the greatest (closest to +∞) integral Number value that is not greater than _{n}_.": "floor",
        f"Return the integral Number closest to _{n}_, preferring the Number closer to +∞ in the case of a tie.": "up",
    }.get(prose(steps[-1]))
    require(operation, "unrecognized rounding direction")
    condition, output = branch(steps[1])
    left, right = binary(condition, "Or", "CompoundCondition")
    predicate = unwrap(left, "PredicateCondition")
    require(reference(output) == n and reference(predicate["expr"]) == n and predicate["negation"] is True
            and predicate["op"] == {"Finite": {}}, "expected to retain nonfinite input")
    if operation == "up":
        integral(right, n)
    else:
        require(len(equality(right, n)) == 2, "expected both zeros")
        yes, no = right["IsAreCondition"]["right"]
        zero(yes, 1)
        zero(no, -1)
    if operation in ("floor", "ceil"):
        interval(steps[2], n, 1 if operation == "floor" else -1, False)
        test, value = branch(steps[3])
        integral(test, n)
        require(reference(value) == n, "expected to retain integral input")
    else:
        interval(steps[2], n, 1, operation == "up")
        interval(steps[3], n, -1, operation == "up")
    return operation


def float_conversion(steps, argument, n):
    test, result = branch(steps[1])
    require(equality(test, n) == ["NaN"] and unwrap(result, "NumberLiteral")["double"] == "NaN",
            "wrong NaN result")
    test, result = branch(steps[2])
    values = equality(test, n)
    require(len(values) == 4 and values[2:] == ["Infinity", "-Infinity"]
            and reference(result) == n, "expected both infinities and zeros")
    terms = unwrap(test, "IsAreCondition")["right"]
    zero(terms[0], 1)
    zero(terms[1], -1)
    var = r"_([A-Za-z][A-Za-z0-9]*)_"
    narrow = re.fullmatch(rf"Let {var} be the result of converting _{n}_ to IEEE 754-2019 "
                          r"binary(16|32) format using roundTiesToEven mode\.", prose(steps[3]))
    require(narrow and narrow[1] not in (argument, n), "expected a fresh narrowed result")
    wide = re.fullmatch(rf"Let {var} be the result of converting _{narrow[1]}_ to IEEE 754-2019 "
                        r"binary64 format\.", prose(steps[4]))
    require(wide and wide[1] not in (argument, n, narrow[1]), "expected exact widening of this result")
    require(prose(steps[5]) == f"Return the ECMAScript Number value corresponding to _{wide[1]}_.",
            "expected the widened Number")
    return {"16": "half", "32": "single"}[narrow[2]]


def reading(rule, body):
    steps = block(body)
    size = 6 if rule.clause in FLOAT_ROUNDING else (9 if rule.clause == BYTE_CLAMP else 5)
    require(len(steps) == size, "unexpected rounding steps")
    param = rule.parameters[0][0].strip("_")
    n = call(steps[0], "ToNumber", param, False)
    require(n != param, "reused argument")
    if rule.clause in FLOAT_ROUNDING:
        return float_conversion(steps, param, n)
    return clamp(steps, param, n) if rule.clause == BYTE_CLAMP else direction(steps, n)


def witness(rule, body):
    policy = reading(rule, body)
    name = "to_uint8_clamp" if rule.clause == BYTE_CLAMP else rule.name.replace(".", "_").lower()
    target = "JSRound::" + policy
    if policy in ("half", "single"):
        target = f"JSNumber::{policy}"
    if policy in ("floor", "ceil"):
        target = f"JSRound::apply({target})"
    return f"""theorem ESMeta::{name}_agrees<S>(vm: Calls<S>, symbol: ℕ, p: NumericText::Policy, a: Value, s: S):
    vm.{name}(symbol, p, a).run(s) = vm.to_number(symbol, p, a).map({target}).run(s)
{{
    JSRound::converted(vm, symbol, p, a, s, JSNumber::{name}, {target}, JSRound::{name})
}}"""
