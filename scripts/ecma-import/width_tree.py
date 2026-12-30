"""Identify two's-complement word reads directly in ESMeta's JSON.

The ecmarkup reader computes mathematical remainders. Here a modulo by
2^w selects a word of width w. The high-bit branch selects the signed
reading. A Heather theorem checks agreement, including both effects.
"""
from structured import block, checked, operation, reference, require, unwrap, variable


NAMES = {"ToBigInt64": "to_bigint64", "ToBigUint64": "to_biguint64",
         "BigInt.asIntN": "as_int_n", "BigInt.asUintN": "as_uint_n"}


def number(node):
    n = unwrap(node, "DecimalMathValueLiteral")["n"]
    require(type(n) is int, "expected an integer width")
    return n


def binary(node, op, tag="BinaryExpression"):
    expr = unwrap(node, tag)
    require(expr["op"] == {op: {}}, f"expected {op}")
    return expr["left"], expr["right"]


def conversion(node, op):
    expr = unwrap(node, "ConversionExpression")
    require(expr["op"] == {op: {}} and expr["form"] == {"SyntaxLiteral": {}}, f"expected {op} conversion")
    return expr["expr"]


def power(node):
    p = unwrap(node, "ExponentiationExpression")
    require(number(p["base"]) == 2, "expected a power of two")
    return p["power"]


def integer(step):
    return conversion(unwrap(step, "ReturnStep")["expr"], "ToBigInt")


def call(step, op, source, update):
    data = unwrap(step, "SetStep" if update else "LetStep")
    name, args = operation(checked(data["expr"]))
    require(name == op and len(args) == 1 and reference(args[0]) == source, f"wrong {op} conversion")
    target = variable(data["ref"] if update else data["variable"])
    require(not update or target == source, f"wrong target of {op}")
    return target


def high_bit(step, word, width, convert=integer):
    branch = unwrap(step, "IfStep")
    require(branch["elseStep"] is None, "expected fallthrough to the residue")
    left, limit = binary(branch["cond"], "GreaterThanEqual", "BinaryCondition")
    require(reference(left) == word, "expected a sign test on the residue")
    shift = power(limit)
    if "ReferenceExpression" in width:
        base, one = binary(shift, "Sub")
        require(base == width and number(one) == 1, "expected the high bit of the selected word")
    else:
        require(number(shift) + 1 == number(width), "wrong sign bit")
    value, adjust = binary(convert(branch["thenStep"]), "Sub")
    require(reference(value) == word and power(adjust) == width, "expected subtraction of the modulus")


def reading(rule, body):
    steps = block(body)
    require(2 <= len(steps) <= 5, "unexpected number of width steps")
    params = [name.strip("_") for name, _ in rule.parameters]
    dynamic = len(params) == 2
    if dynamic:
        require(len(steps) >= 3, "expected bit count and BigInt steps")
        call(steps.pop(0), "ToIndex", params[0], True)
    z = call(steps.pop(0), "ToBigInt", params[-1], dynamic)
    final = integer(steps.pop())
    if steps:
        let = unwrap(steps.pop(0), "LetStep")
        word = variable(let["variable"])
        require(word not in [*params, z] and reference(final) == word, "expected a fresh residue and its return")
        expr = let["expr"]
    else:
        expr = final
    value, divisor = binary(expr, "Mod")
    require(reference(conversion(value, "ToMath")) == z, "expected the converted BigInt")
    width = power(divisor)
    if dynamic:
        require(reference(width) == params[0], "expected the converted bit count")
    else:
        require(number(width) == 64, "expected a 64-bit word")
    if steps:
        sign, = steps
        high_bit(sign, word, width)
        return True
    return False


def witness(rule, body):
    signed = reading(rule, body)
    name = NAMES[rule.name]
    mode, view = ("signed", "to_int") if signed else ("unsigned", "to_nat")
    width = "64" if len(rule.parameters) == 1 else "n.value"
    value = f"BigN::word({width}, z).{view}()"
    if not signed:
        value = f"OfNat({value})"
    if len(rule.parameters) == 1:
        return f"""theorem ESMeta::{name}_agrees<S>(vm: Calls<S>, symbol: ℕ, v: Value, s: S):
    vm.{name}(symbol, v).run(s) = vm.to_bigint(symbol, v).map(λ z => {value}).run(s)
{{
    vm.to_bigint(symbol, v).then_eq(λ z => Eval::pure(BigN::{mode}(64, z)),
        λ z => Eval::pure({value}), s,
        λ z t => cong_fn(λ x => (Ok(x), t), BigN::{mode}_word(64, z)))
}}"""
    return f"""theorem ESMeta::{name}_agrees<S>(
    vm: Calls<S>, symbol: ℕ, p: NumericText::Policy, bits, v: Value, s: S,
):
    vm.{name}(symbol, p, bits, v).run(s) =
    vm.to_index(symbol, p, bits).bind(λ n => vm.to_bigint(symbol, v).map(λ z => {value})).run(s)
{{
    vm.to_index(symbol, p, bits).then_eq(
        λ n => vm.to_bigint(symbol, v).map(λ z => BigN::{mode}(n.value, z)),
        λ n => vm.to_bigint(symbol, v).map(λ z => {value}), s,
        λ n t => vm.to_bigint(symbol, v).then_eq(
            λ z => Eval::pure(BigN::{mode}(n.value, z)), λ z => Eval::pure({value}), t,
            λ z u => cong_fn(λ x => (Ok(x), u), BigN::{mode}_word(n.value, z))))
}}"""
