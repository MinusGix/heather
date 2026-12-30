"""Read array-like sizes, checked indices and the generic Array at method."""
import re

from index_model import relative_index
from references import Reader
import size_steps as size
from source import ARRAY_AT, ARRAY_LENGTH, TO_INDEX, TO_LENGTH
from unicode_steps import OUTSIDE


def bound(bits):
    # JSSize carries the exactness proof for all these widths. The
    # width in the term comes from the particular spec step.
    if int(bits) > 53:
        raise ValueError("cannot embed this bound exactly in a Number")
    return f"JSSize::maximum({bits})"


def length(r, arg):
    n = r.bind(f"? ToIntegerOrInfinity({arg})")
    r.expect(f"If {n} ≤ 0, return *+0*<sub>𝔽</sub>.")
    expr, = r.match(r"Return (.+)\.")
    m = size.LIMIT.fullmatch(expr)
    if not m or m[1] != n:
        raise ValueError(f"expected an upper bound on {n} converted to Number")
    cap = bound(m[2])
    return f"""fn IntegerOrInfinity::as_length(p: IntegerOrInfinity) → JSSize {{
    match p {{
        Integral(OfNat(Succ(k))) => JSSize::restrict(Succ(k), {cap}),
        Unbounded(false) => {cap},
        _ => JSSize::zero,
    }}
}}

fn Calls::size<S>(vm: Calls<S>, symbol: ℕ, policy: NumericText::Policy, argument: Value) → Eval<S, JSSize> {{
    vm.to_integer_or_infinity(symbol, policy, argument).map(IntegerOrInfinity::as_length)
}}

fn Calls::to_length<S>(vm: Calls<S>, symbol: ℕ, policy: NumericText::Policy, argument: Value) → Eval<S, JSNumber> {{
    vm.size(symbol, policy, argument).map(JSSize::number)
}}"""


def index(r, arg):
    n = r.bind(f"? ToIntegerOrInfinity({arg})")
    guard, = r.match(r"If (.+), throw a \*RangeError\* exception\.")
    m = size.RANGE.fullmatch(guard)
    if not m or m[1] != n:
        raise ValueError(f"expected an inclusive interval from 0 for {n}")
    r.expect(f"Return {n}.")
    return f"""fn IntegerOrInfinity::as_index(p: IntegerOrInfinity) → Option<JSSize> {{
    match p {{
        Integral(OfNat(n)) => JSSize::fit(n, {bound(m[2])}),
        _ => None,
    }}
}}

fn Calls::to_index<S>(vm: Calls<S>, symbol: ℕ, policy: NumericText::Policy, value: Value) → Eval<S, JSSize> {{
    let p <- vm.to_integer_or_infinity(symbol, policy, value);
    match p.as_index() {{
        Some(n) => Eval::pure(n),
        None => vm.ops.error(RangeError),
    }}
}}"""


def array_length(r, arg, *, prefix=None):
    r.expect(f'Return ℝ(? ToLength(? Get({arg}, *"length"*))).')
    # Keep the exact magnitude through ToLength followed by ℝ.
    owner = "Calls::" if prefix is None else prefix
    size = "vm.size(" if prefix is None else prefix + "size(vm, "
    return f"""fn {owner}length_of_array_like<S>(vm: Calls<S>, symbol: ℕ, policy: NumericText::Policy, obj: ℕ) → Eval<S, JSSize> {{
    let value <- vm.ops.get_object(obj, StringKey(JSString::ascii("length")));
    {size}symbol, policy, value)
}}"""


def array_at(r, arg, *, prefix=None):
    obj = r.bind("? ToObject(*this* value)")
    n = r.bind(f"? LengthOfArrayLike({obj})")
    k = r.bind(f"? ToAbsoluteIndex({arg}, {n})") if prefix is not None else relative_index(r, arg, n)
    guard, = r.match(r"If (.+), return \*undefined\*\.")
    bounds = OUTSIDE.fullmatch(guard)
    if not bounds or bounds.groups() != (k, n):
        raise ValueError(f"expected lower and upper bounds on {k} for {n}")
    r.expect(f"Return ? Get({obj}, ! ToString(𝔽({k}))).")
    if prefix is not None:
        position = f"{prefix}to_absolute_index(vm, symbol, policy, index, len.value)"
        length_call = f"{prefix}length_of_array_like(vm, symbol, policy, obj)"
        offset = "p"
        receiver = prefix
    else:
        position = "vm.to_integer_or_infinity(symbol, policy, index)"
        length_call = "vm.length_of_array_like(symbol, policy, obj)"
        offset = "p.relative(len.value)"
        receiver = "Calls::"
    return f"""fn {receiver}array_at<S>(
    vm: Calls<S>,
    symbol: ℕ,
    digits: DecimalFormat,
    policy: NumericText::Policy,
    receiver, index: Value,
) → Eval<S, Value> {{
    let obj <- vm.ops.to_object(receiver);
    let len <- {length_call};
    let p <- {position};
    match {offset}.within(len) {{
        None => Eval::pure(Undefined),
        Some(k) => vm.ops.get_object(obj, k.key(digits)),
    }}
}}"""


def operation(rule):
    r = Reader(rule)
    arg, = r.names.values()
    text = {TO_LENGTH: length, TO_INDEX: index, ARRAY_LENGTH: array_length, ARRAY_AT: array_at}[rule.clause](r, arg)
    r.finish()
    return text


def clamped(r, arg, *, prefix):
    n = r.bind(f"? ToIntegerOrInfinity({arg})")
    expr, bits = r.match(rf"Let ({size.VAR}) be the result of clamping {re.escape(n)} between 0 and {size.MAXIMUM}\.")
    if expr in r.bound:
        raise ValueError(f"duplicate binding {expr}")
    r.expect(f"Return 𝔽({expr}).")
    cap = bound(bits)
    return f"""fn {prefix}clamp(p: IntegerOrInfinity) → JSSize {{
    match p {{
        Unbounded(false) => {cap},
        Integral(OfNat(n)) => match JSSize::fit(n, {cap}) {{
            Some(s) => s,
            None => {cap},
        }},
        _ => JSSize::zero,
    }}
}}

fn {prefix}size<S>(vm: Calls<S>, symbol: ℕ, policy: NumericText::Policy, argument: Value) → Eval<S, JSSize> {{
    vm.to_integer_or_infinity(symbol, policy, argument).map({prefix}clamp)
}}

fn {prefix}to_length<S>(vm: Calls<S>, symbol: ℕ, policy: NumericText::Policy, argument: Value) → Eval<S, JSNumber> {{
    {prefix}size(vm, symbol, policy, argument).map(JSSize::number)
}}"""


def draft_code(rules, prefix=""):
    definitions = []
    for reader, rule in zip((clamped, array_length, array_at), rules, strict=True):
        r = Reader(rule)
        arg, = r.names.values()
        definitions.append(reader(r, arg, prefix=prefix))
        r.finish()
    return "\n\n".join(definitions)
