"""Read the Number guards, directions, tie policy and zero signs before emitting each conversion."""
import re

from references import Reader
from source import BYTE_CLAMP, FLOAT_ROUNDING, PARAMETER
from structured import require


def literal(s):
    return f"*{s}*<sub>𝔽</sub>"


def clamp(r):
    n = r.bind(f"? ToNumber({r.names['_argument_']})")
    r.expect(f"If {n} is *NaN*, return {literal('+0')}.")
    mv = r.bind(f"the extended mathematical value of {n}")
    integer = r"(?:0|-?[1-9][0-9]*)"
    x, low, high = r.match(rf"Let ({PARAMETER.pattern}) be the result of clamping {re.escape(mv)} "
                           rf"between ({integer}) and ({integer})\.")
    require(x not in r.bound and -(2 ** 53) <= int(low) <= int(high) <= 2 ** 53,
            "expected a fresh clamped value and ordered, exact endpoints")
    r.bound.add(x)
    f = r.bind(f"floor({x})")
    r.expect(f"If {x} &lt; {f} + 0.5, return 𝔽({f}).")
    r.expect(f"If {x} > {f} + 0.5, return 𝔽({f} + 1).")
    tie = f"If {f} is even, return 𝔽({f})."
    other = f"return 𝔽({f} + 1)."
    step = r.take()
    if step == tie:
        r.expect("R" + other[1:])
    else:
        # ES2025 put the two tie outcomes in a single step.
        require(step == f"{tie} Otherwise, {other}", "expected ties to even")
    r.finish()
    return n, f"""match n {{
        NaN(_) => JSNumber::zero(false),
        Inf(s, _) => SafeInteger::from_integer(if s {{ {low} }} else {{ {high} }}),
        FFin(f) => {{
            let q := JSRound::clamp(fval(binary64, f), {low}, {high});
            SafeInteger::from_integer(JSRound::nearest(q, true))
        }},
    }}"""


def math(r):
    n = r.bind(f"? ToNumber({r.names['_x_']})")
    pos, neg, one, minus, half, opposite = map(literal, ("+0", "-0", "1", "-1", "0.5", "-0.5"))
    integral = f"{n} is an integral Number"
    nonzero = f"If {n} is not finite or {n} is either {pos} or {neg}, return {n}."
    first = r.take()
    guards = []
    if first in (nonzero, f"If {n} is not a non-zero finite Number, return {n}."):
        guards.append(("f.mag == 0", "n"))
    else:
        require(first in (f"If {n} is not {ty} or {integral}, return {n}." for ty in ("finite", "a finite Number")),
                "expected non-finite Numbers and integers to be preserved")
        guards.append(("JSNumber::integral(f).is_some()", "n"))

    choices = {
        f"If {integral}, return {n}.": ("JSNumber::integral(f).is_some()", "n"),
        f"If {n} &lt; {one} and {n} > {pos}, return {pos}.": ("q < 1 ∧ 0 < q", "JSNumber::zero(false)"),
        f"If {n} &lt; {neg} and {n} > {minus}, return {neg}.": ("q < 0 ∧ -1 < q", "JSNumber::zero(true)"),
        f"If {n} &lt; {half} and {n} > {pos}, return {pos}.": ("q < JSRound::half ∧ 0 < q", "JSNumber::zero(false)"),
        f"If {n} &lt; {neg} and {n} ≥ {opposite}, return {neg}.":
            ("q < 0 ∧ -JSRound::half <= q", "JSNumber::zero(true)"),
    }
    step = r.take()
    while step in choices:
        guards.append(choices.pop(step))
        step = r.take()
    directions = {
        f"Return the greatest (closest to +∞) integral Number value that is not greater than {n}.": "JSRound::floor(q)",
        f"Return the smallest (closest to -∞) integral Number value that is not less than {n}.": "JSRound::ceil(q)",
        f"Return the integral Number nearest {n} in the direction of {pos}.": "JSIndex::truncate(q)",
        f"Return the integral Number closest to {n}, preferring the Number closer to +∞ in the case of a tie.":
            "JSRound::nearest(q, false)",
    }
    require(step in directions, f"unsupported rounding instruction {step}")
    r.finish()
    chain = "".join(f"if {cond} {{\n                {yes}\n            }} else " for cond, yes in guards)
    return n, f"""match n {{
        FFin(f) => {{
            let q := fval(binary64, f);
            {chain}{{
                SafeInteger::from_integer({directions[step]})
            }}
        }},
        _ => n,
    }}"""


def narrow(r, width):
    n = r.bind(f"? ToNumber({r.names['_x_']})")
    r.expect(f"If {n} is *NaN*, return *NaN*.")
    p, m, inf, neg = map(literal, ("+0", "-0", "+∞", "-∞"))
    r.expect(f"If {n} is one of {p}, {m}, {inf}, or {neg}, return {n}.")
    k = r.bind(f"the result of converting {n} to IEEE 754-2019 binary{width} format using roundTiesToEven mode")
    wide = r.bind(f"the result of converting {k} to IEEE 754-2019 binary64 format")
    r.expect(f"Return the ECMAScript Number value corresponding to {wide}.")
    r.finish()
    fn = {16: "half", 32: "single"}[width]
    return n, f"""match n {{
        NaN(_) => JSNumber::nan,
        Inf(_, _) => n,
        FFin(f) => if f.mag == 0 {{ n }} else {{ n.{fn}() }},
    }}"""


def read(rule):
    if rule.clause in FLOAT_ROUNDING:
        return narrow(Reader(rule), FLOAT_ROUNDING[rule.clause])
    return (clamp if rule.clause == BYTE_CLAMP else math)(Reader(rule))


def operation(rule):
    _, body = read(rule)
    name = "to_uint8_clamp" if rule.clause == BYTE_CLAMP else rule.name.replace(".", "_").lower()
    return f"""fn JSNumber::{name}(n: JSNumber) → JSNumber {{
    {body}
}}

fn Calls::{name}<S>(vm: Calls<S>, symbol: ℕ, policy: NumericText::Policy, argument: Value) → Eval<S, JSNumber> {{
    vm.to_number(symbol, policy, argument).map(JSNumber::{name})
}}"""

def math_step(line):
    """Only complete, marker-free phrases are exempt from the call inventory."""
    n = PARAMETER.pattern
    return re.fullmatch(
        rf" *1\. (?:Return the (?:greatest \(closest to \+∞\) integral Number value that is not greater"
        rf"|smallest \(closest to -∞\) integral Number value that is not less) than {n}"
        rf"|Let {n} be floor\({n}\)"
        rf"|If {n} (?:&lt;|>) {n} \+ 0\.5, return 𝔽\({n}(?: \+ 1)?\)"
        rf"|If {n} is even, return 𝔽\({n}\)(?:\. Otherwise, return 𝔽\({n} \+ 1\))?"
        rf"|Return 𝔽\({n} \+ 1\))\.", line)
