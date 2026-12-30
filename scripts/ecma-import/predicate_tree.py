"""An independent symbolic evaluation of the ESMeta Number predicate trees.

Reduce each JSON tree on the five disjoint input classes. Leave an
integral value symbolic for the magnitude comparison. No use of the
ecmarkup statement compiler or its Boolean branch representation.
"""
from predicate_model import NAMES
from structured import block, reference, require, unwrap


def natural(expr):
    n = unwrap(expr, "DecimalMathValueLiteral")["n"]
    require(type(n) is int and n >= 0, "expected a natural number")
    return n


def magnitude(test, name):
    require(test["op"] == {"LessThanEqual": {}}, "expected an upper bound")
    func = unwrap(test["left"], "MathFuncExpression")
    require(func["op"] == {"Abs": {}}, "expected absolute value")
    arg, = func["args"]
    cast = unwrap(arg, "ConversionExpression")
    require(cast["op"] == {"ToMath": {}} and reference(cast["expr"]) == name, "expected the input's value")
    expr = unwrap(test["right"], "BinaryExpression")
    require(expr["op"] == {"Sub": {}}, "expected subtraction")
    power = unwrap(expr["left"], "ExponentiationExpression")
    require(natural(power["base"]) == 2 and natural(expr["right"]) == 1, "expected a binary limit")
    return f"JSNumber::in_range(z, {natural(power['power'])})"


def condition(node, name, kind):
    tag, = node
    test = node[tag]
    if tag == "BinaryCondition":
        require(kind == "integer", "magnitude of a non-integer path")
        return magnitude(test, name)
    negative = test["negation"]
    require(type(negative) is bool, "missing predicate polarity")
    if tag == "IsAreCondition":
        left, = test["left"]
        right, = test["right"]
        require(reference(left) == name and right == {"NumberLiteral": {"double": "NaN"}}, "expected NaN test")
        result = kind == "nan"
    else:
        require(reference(test["expr"]) == name, "unexpected predicate operand")
        if tag == "PredicateCondition":
            require(kind != "other" and test["op"] == {"Finite": {}}, "finite test outside Number")
            result = kind in ("fraction", "integer")
        else:
            require(tag == "TypeCheckCondition", "unexpected Number test")
            ty, = test["ty"]
            require(ty in ("a Number", "an integral Number"), "unexpected Number type")
            result = kind != "other" if ty == "a Number" else kind == "integer"
    return result != negative


def evaluate(steps, name, kind):
    require(steps, "Number predicate fell through")
    head, *rest = steps
    if "ReturnStep" in head:
        expr = unwrap(head, "ReturnStep")["expr"]
        require(expr in ({"TrueLiteral": {}}, {"FalseLiteral": {}}), "expected Boolean result")
        return "true" if "TrueLiteral" in expr else "false"
    branch = unwrap(head, "IfStep")
    require(branch["elseStep"] is None, "expected a guard with no else")
    test = condition(branch["cond"], name, kind)
    success = block(branch["thenStep"]) + rest
    if type(test) is bool:
        return evaluate(success if test else rest, name, kind)
    yes = evaluate(success, name, kind)
    no = evaluate(rest, name, kind)
    if (yes, no) == ("true", "false"):
        return test
    return f"if {test} {{ {yes} }} else {{ {no} }}"


def witness(rule, body):
    name = rule.parameters[0][0].strip("_")
    steps = block(body)
    other, nan, infinity, fraction, integer = (
        evaluate(steps, name, kind) for kind in ("other", "nan", "infinity", "fraction", "integer"))
    finite = fraction
    if fraction != integer:
        var = "z" if "in_range(z," in integer else "_"
        finite = f"match JSNumber::integral(f) {{ Some({var}) => {integer}, None => {fraction} }}"
    symbol = NAMES[rule.name]
    return f"""fn ESMeta::{symbol}(v: Value) → Bool {{
    match v {{
        Number(FFin(f)) => {finite},
        Number(NaN(_)) => {nan},
        Number(Inf(_, _)) => {infinity},
        _ => {other},
    }}
}}

theorem ESMeta::{symbol}_agrees(v: Value): ESMeta::{symbol}(v) = Value::{symbol}(v) {{
    match v {{
        Number(n) => match n {{ FFin(_) => Refl(), Inf(_, _) => Refl(), NaN(_) => Refl() }},
        _ => Refl(),
    }}
}}"""
