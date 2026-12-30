"""Read ESMeta shift trees independently. Use arithmetic shifts for floor."""
from arithmetic_tree import term
from partial_tree import comparison, conversion
from structured import block, reference, require, unwrap


def power_of_two(node, kind, field):
    power = unwrap(node, "ExponentiationExpression")
    literal = unwrap(power["base"], kind)
    require(literal.keys() == {field} and type(literal[field]) is int and literal[field] == 2,
            "expected a power of two")
    return power["power"]


def shifted(node, count, names):
    result = conversion(node, "ToBigInt")
    rounding = unwrap(result, "MathFuncExpression")
    require(rounding["op"] == {"Floor": {}} and len(rounding["args"]) == 1, "expected floor of a quotient")
    ratio = unwrap(rounding["args"][0], "BinaryExpression")
    require(ratio["op"] == {"Div": {}}, "expected mathematical division")
    value = term(conversion(ratio["left"], "ToMath"), names)
    power = power_of_two(ratio["right"], "DecimalMathValueLiteral", "n")
    negative = unwrap(power, "UnaryExpression")
    require(negative["op"] == {"Neg": {}} and reference(conversion(negative["expr"], "ToMath")) == count,
            "expected negation of the guarded shift count")
    return value, f"Int::nat_abs(Int::neg({names[count]}))"


def returned(node):
    return unwrap(node, "ReturnStep")["expr"]


def witness(rule, body):
    names = {original.strip("_"): local.strip("_") for original, local in rule.parameters}
    params = ", ".join(names.values())
    if rule.name == "BigInt::signedRightShift":
        item, = block(body)
        method = unwrap(returned(item), "InvokeNumericMethodExpression")
        require(method["base"] == "BigInt" and method["name"] == "leftShift" and len(method["args"]) == 2,
                "expected a binary BigInt left shift")
        args = ", ".join(term(arg, names) for arg in method["args"])
        return f"""theorem ESMeta::bigint_signed_right_shift({params}: ℤ):
    JSBigInt::signed_right_shift({params}) = JSBigInt::left_shift({args})
{{ Refl() }}"""

    first, last = block(body)
    branch = unwrap(first, "IfStep")
    guard, fact = comparison(branch["cond"], names)
    require(fact and fact[0] == "natural" and branch["elseStep"] is None, "expected negative shift guard")
    count = fact[1]
    early, = block(branch["thenStep"])
    value, bits = shifted(returned(early), count, names)
    product = unwrap(returned(last), "BinaryExpression")
    power = power_of_two(product["right"], "BigIntLiteral", "bigInt")
    require(product["op"] == {"Mul": {}} and reference(power) == count, "expected a guarded scale")
    up = f"Int::mul({term(product['left'], names)}, OfNat(2 ^ Int::nat_abs({names[count]})))"
    return f"""theorem ESMeta::bigint_left_shift({params}: ℤ):
    JSBigInt::left_shift({params}) = if {guard} {{ Int::shr({value}, {bits}) }} else {{ {up} }}
{{
    rw(JSBigInt::left_shift);
    if h: {guard} {{ BigShift::floor({value}, {bits}) }} else {{ Refl() }}
}}"""
