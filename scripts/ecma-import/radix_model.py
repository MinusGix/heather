"""Lower BigInt positional notation and the optional radix to the shared digit model."""
import re

from references import Reader
from source import ALPHABET, FORMAT, FORMAT_METHOD, PARAMETER
from structured import require


def positional(rule):
    r = Reader(rule)
    x, radix = r.names["_x_"], r.names["_radix_"]
    sign, = r.match(rf'If {x} &lt; \*0\*<sub>ℤ</sub>, return the string-concatenation of '
                    rf'\*"(-)"\* and BigInt::toString\(-{x}, {radix}\)\.')
    r.expect(f"Return the String value consisting of the representation of {x} using radix {radix}.")
    r.finish()
    return sign


def argument(r):
    radix = r.names["_radix_"]
    x = r.bind("? ThisBigIntValue(*this* value)")
    base, default = r.match(rf"If {radix} is \*undefined\*, let ({PARAMETER.pattern}) be ([1-9][0-9]*)\.")
    require(base not in r.bound, "expected a fresh radix binding")
    require(2 <= int(default) <= len(ALPHABET), "expected a valid default radix")
    return x, base, int(default)


def prototype(rule):
    r = Reader(rule)
    x, base, default = argument(r)
    r.expect(f"Else, let {base} be ? ToIntegerOrInfinity({r.names['_radix_']}).")
    low, high = r.match(rf"If {base} is not in the inclusive interval from ([0-9]+) to ([0-9]+), "
                        r"throw a \*RangeError\* exception\.")
    require((low, high) == ("2", str(len(ALPHABET))), "radix bounds disagree with BigInt::toString")
    r.expect(f"Return BigInt::toString({x}, {base}).")
    r.finish()
    return x, base, default, low, high


def operation(rule):
    if rule.clause == FORMAT:
        sign = positional(rule)
        # The first two ranges in the verified alphabet are consecutive.
        start, letters = ord(ALPHABET[0]), ord(ALPHABET[10]) - 10
        require(all(ord(c) == (start if d < 10 else letters) + d for d, c in enumerate(ALPHABET)),
                "digit alphabet needs a different encoding")
        return f"""fn JSRadix::code(d: ℕ) → ℕ {{ if d < 10 {{ {start} + d }} else {{ {letters} + d }} }}

fn JSRadix::glyph(d: ℕ) → CodeUnit {{ CodeUnit::of_bits(BitVec::of_nat(JSRadix::code(d))) }}

fn JSRadix::minus → CodeUnit {{ CodeUnit::literal({ord(sign)}) }}

fn JSRadix::unsigned(r: JSRadix, n: ℕ) → List<CodeUnit> {{ JSRadix::digits(r, n).rev().map(JSRadix::glyph) }}

fn JSBigInt::render(x: ℤ, r: JSRadix) → List<CodeUnit> {{
    match x {{
        OfNat(n) => r.unsigned(n),
        NegSucc(n) => [JSRadix::minus, ..r.unsigned(Succ(n))],
    }}
}}

fn JSBigInt::to_string(x: ℤ, r: JSRadix) → Option<JSString> {{ JSRadix::pack(JSBigInt::render(x, r)) }}"""
    require(rule.clause == FORMAT_METHOD, "expected BigInt.prototype.toString")
    _, _, default, low, high = prototype(rule)
    return f"""fn JSRadix::check(x: IntegerOrInfinity) → Option<JSRadix> {{
    match x {{
        Integral(OfNat(n)) => if ok: {low} <= n ∧ n <= {high} {{ Some(JSRadix::make(n, ok)) }} else {{ None }},
        _ => None,
    }}
}}

fn JSRadix::argument<S>(vm: Calls<S>, symbol: ℕ, p: NumericText::Policy, x: Value) → Eval<S, IntegerOrInfinity> {{
    match x {{
        Undefined => Eval::pure(Integral({default})),
        _ => vm.to_integer_or_infinity(symbol, p, x),
    }}
}}

fn Calls::bigint_to_string<S>(
    vm: Calls<S>,
    slots: S → ℕ → PrimitiveSlots,
    symbol: ℕ,
    p: NumericText::Policy,
    receiver, radix: Value,
) → Eval<S, Option<JSString>> {{
    let x <- Receiver::mk(vm.ops, slots).this_bigint_value(receiver);
    let b <- JSRadix::argument(vm, symbol, p, radix);
    match JSRadix::check(b) {{
        None => vm.ops.error(RangeError),
        Some(r) => Eval::pure(JSBigInt::to_string(x, r)),
    }}
}}"""
