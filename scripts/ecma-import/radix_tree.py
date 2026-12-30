"""Read the BigInt sign recursion and the observable method order from ESMeta."""
from source import FORMAT, FORMAT_METHOD
from structured import block, checked, operation, reference, require, unwrap, variable
from width_tree import binary, number


def render(expr):
    data = unwrap(expr, "InvokeNumericMethodExpression")
    require((data["base"], data["name"]) == ("BigInt", "toString"), "expected BigInt::toString")
    x, radix = data["args"]
    return x, reference(radix)


def positional(steps, x, radix):
    branch, final = steps
    condition = unwrap(branch, "IfStep")
    test, zero = binary(condition["cond"], "LessThan", "BinaryCondition")
    n = unwrap(zero, "BigIntLiteral")["bigInt"]
    require(type(n) is int and n == 0 and reference(test) == x and condition["elseStep"] is None,
            "expected a negative BigInt guard")
    result = unwrap(condition["thenStep"], "ReturnStep")["expr"]
    sign, call = unwrap(result, "StringConcatExpression")["exprs"]
    require(unwrap(sign, "StringLiteral") == {"s": "-", "form": {"SyntaxLiteral": {}}},
            "expected a minus sign")
    other, base = render(call)
    arg = unwrap(other, "UnaryExpression")
    require(arg["op"] == {"Neg": {}} and reference(arg["expr"]) == x and base == radix,
            "expected negation in the same radix")
    # ESMeta leaves the constructive choice of positional representation to prose.
    prose = unwrap(unwrap(final, "YetStep")["expr"], "YetExpression")
    expected = f"Return the String value consisting of the representation of _{x}_ using radix _{radix}_."
    require(prose == {"str": expected, "block": None}, "expected positional representation")
    return """theorem ESMeta::negative_text(x: ℤ, r: JSRadix, neg: x < 0):
    JSBigInt::render(x, r) = [CodeUnit::literal(45), ..JSBigInt::render(-x, r)]
{
    JSRadix::negative(x, r, neg)
}

theorem ESMeta::unsigned_text(x: ℤ, r: JSRadix, pos: 0 <= x):
    JSBigInt::render(x, r) = r.unsigned(x.nat_abs())
{
    JSRadix::nonnegative(x, r, pos)
}"""


def prototype(steps, radix):
    first, choose, validate, last = steps
    receiver = unwrap(first, "LetStep")
    name, args = operation(checked(receiver["expr"]))
    x = variable(receiver["variable"])
    require(x != radix and name == "ThisBigIntValue" and args == [{"ThisLiteral": {"hasArticle": False}}],
            "expected ThisBigIntValue on this")
    branch = unwrap(choose, "IfStep")
    test = unwrap(branch["cond"], "IsAreCondition")
    require(not test["negation"] and list(map(reference, test["left"])) == [radix] and
            test["right"] == [{"UndefinedLiteral": {}}], "only undefined selects the default")
    yes, no = (unwrap(branch[key], "LetStep") for key in ("thenStep", "elseStep"))
    base = variable(yes["variable"])
    default = number(yes["expr"])
    name, args = operation(checked(no["expr"]))
    require(base not in (x, radix) and base == variable(no["variable"]) and name == "ToIntegerOrInfinity" and
            list(map(reference, args)) == [radix], "wrong radix conversion")
    guard = unwrap(validate, "IfStep")
    interval = unwrap(guard["cond"], "InclusiveIntervalCondition")
    require(interval["negation"] is True and reference(interval["left"]) == base and
            guard["elseStep"] is None and unwrap(guard["thenStep"], "ThrowStep") == {"name": "RangeError"},
            "expected RangeError outside the radix interval")
    low, high = number(interval["from"]), number(interval["to"])
    value, selected = render(unwrap(last, "ReturnStep")["expr"])
    require((reference(value), selected) == (x, base), "wrong argument to BigInt::toString")
    return default, low, high


def witness(rule, body):
    steps = block(body)
    names = [actual.strip("_") for actual, _ in rule.parameters]
    if rule.clause == FORMAT:
        return positional(steps, *names)
    require(rule.clause == FORMAT_METHOD, "expected the BigInt formatter")
    default, lo, hi = prototype(steps, *names)
    return f"""theorem ESMeta::radix_argument<S>(vm: Calls<S>, symbol: ℕ, p: NumericText::Policy, arg: Value):
    JSRadix::argument(vm, symbol, p, arg) = match arg {{
        Undefined => Eval::pure(Integral({default})),
        _ => vm.to_integer_or_infinity(symbol, p, arg),
    }}
{{
    Refl()
}}

theorem ESMeta::radix_range(z: ℤ):
    (∃ r: JSRadix, JSRadix::check(Integral(z)) = Some(r)) ↔ {lo} <= z ∧ z < {hi + 1}
{{
    JSRadix::limits(z)
}}

theorem ESMeta::radix_check<S>(vm: Calls<S>, i: IntegerOrInfinity):
    JSRadix::resolve(vm, i) = match JSRadix::check(i) {{
        None => vm.ops.error(RangeError),
        Some(r) => Eval::pure(r),
    }}
{{
    Refl()
}}

theorem ESMeta::bigint_prototype_text<S>(vm: Calls<S>, slots: S → ℕ → PrimitiveSlots, symbol: ℕ,
    p: NumericText::Policy, v, arg: Value, s: S):
    vm.bigint_to_string(slots, symbol, p, v, arg).run(s) =
        Receiver::mk(vm.ops, slots).this_bigint_value(v).bind(
            λ x => JSRadix::coerce(vm, symbol, p, arg).map(JSBigInt::to_string(x))).run(s)
{{
    JSRadix::method(vm, slots, symbol, p, v, arg, s)
}}"""
