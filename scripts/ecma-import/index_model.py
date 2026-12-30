"""Read receiver conversion, index calculation, guard and result independently."""
from dataclasses import dataclass

from references import Reader
from source import TO_INTEGER
from unicode_model import receiver
from unicode_steps import CODE_VALUE, OUTSIDE, SUBSTRING

NAMES = {"at": "string_at", "charAt": "char_at", "charCodeAt": "char_code_at", "codePointAt": "code_point_at"}
MISSES = {"*undefined*": "Undefined", "the empty String": "Str(JSString::units([]))", "*NaN*": "Number(JSNumber::nan)"}
UNIT = "at(s.value, k.value, k.valid)"
READS = {
    "substring": f"Str(JSString::singleton({UNIT}))",
    "code unit": f"Number(JSIndex::unit({UNIT}))",
    "code point": "Number(JSIndex::point(UTF16::at_index(s, k.value, k.valid).code))",
}
RELATIVE = """fn IntegerOrInfinity::relative(p: IntegerOrInfinity, length: ℕ) → IntegerOrInfinity {
    match p {
        Integral(NegSucc(k)) => Integral(OfNat(length) + NegSucc(k)),
        _ => p,
    }
}

"""


def conversion(r):
    number = r.bind(f"? ToNumber({r.names['_argument_']})")
    r.expect(f"If {number} is one of *NaN*, *+0*<sub>𝔽</sub>, or *-0*<sub>𝔽</sub>, return 0.")
    for sign in ("+", "-"):
        r.expect(f"If {number} is *{sign}∞*<sub>𝔽</sub>, return {sign}∞.")
    r.expect(f"Return truncate(ℝ({number})).")
    return """fn JSNumber::integer_or_infinity(n: JSNumber) → IntegerOrInfinity {
    match n {
        NaN(_) => Integral(0),
        Inf(sign, _) => Unbounded(sign),
        FFin(f) => if f.mag == 0 { Integral(0) } else { Integral(JSIndex::truncate(fval(binary64, f))) },
    }
}

fn Calls::to_integer_or_infinity<S>(
    vm: Calls<S>,
    symbol: ℕ,
    policy: NumericText::Policy,
    argument: Value,
) → Eval<S, IntegerOrInfinity> {
    vm.to_number(symbol, policy, argument).map(JSNumber::integer_or_infinity)
}"""


@dataclass(frozen=True)
class Access:
    name: str
    relative: bool
    miss: str
    read: str

    def choose(self, position):
        return f"""match {position}.offset(s) {{
        None => {MISSES[self.miss]},
        Some(k) => {READS[self.read]},
    }}"""

    def emit(self):
        preamble = RELATIVE if self.relative else ""
        position = "p.relative(s.value.len())" if self.relative else "p"
        return preamble + f"""fn JSString::{self.name}(s: JSString, p: IntegerOrInfinity) → Value {{
    {self.choose(position)}
}}

fn Calls::{self.name}<S>(
    vm: Calls<S>,
    symbol: ℕ,
    digits: DecimalFormat,
    policy: NumericText::Policy,
    receiver, index: Value,
) → Eval<S, Value> {{
    let _ <- vm.require_object_coercible(receiver);
    let s <- vm.to_string(symbol, digits, receiver);
    let p <- vm.to_integer_or_infinity(symbol, policy, index);
    Eval::pure(s.{self.name}(p))
}}"""


def relative_index(r, arg, length):
    value = r.bind(f"? ToIntegerOrInfinity({arg})")
    r.expect(f"If {value} ≥ 0, then")
    k = r.bind(value, 1)
    r.expect("Else,")
    # The two arms must introduce the very same binding at the join.
    r.expect(f"Let {k} be {length} + {value}.", 1)
    return k


def result(r, string, k):
    if r.index < len(r.lines) and r.lines[r.index].startswith("1. Let "):
        cp = r.bind(f"CodePointAt({string}, {k})")
        r.expect(f"Return 𝔽({cp}.[[CodePoint]]).")
        return "code point"
    expr, = r.match(r"Return (.+)\.")
    if (m := SUBSTRING.fullmatch(expr)) and m.groups() == (string, k):
        return "substring"
    if (m := CODE_VALUE.fullmatch(expr)) and m.groups() == (k, string):
        return "code unit"
    raise ValueError(f"expected a single code unit at {k} of {string}")


def access(rule, *, previous=False, draft=False):
    r = Reader(rule)
    if previous:
        obj = r.bind("? RequireObjectCoercible(*this* value)")
        string = r.bind(f"? ToString({obj})")
    else:
        string = receiver(r)
    name = NAMES[rule.name.removeprefix("String.prototype.")]
    arg, = r.names.values()
    relative = name == "string_at"
    if relative:
        length = r.bind(f"the length of {string}")
        k = r.bind(f"? ToAbsoluteIndex({arg}, {length})") if draft else relative_index(r, arg, length)
    else:
        if draft:
            r.expect(f"Set {arg} to ? ToIntegerOrInfinity({arg}).")
            k = arg
        else:
            k = r.bind(f"? ToIntegerOrInfinity({arg})")
        length = r.bind(f"the length of {string}")
    guard, miss = r.match(r"If (.+), return (.+)\.")
    bounds = OUTSIDE.fullmatch(guard)
    if not bounds or bounds.groups() != (k, length) or miss not in MISSES:
        raise ValueError(f"expected a lower and upper bound on {k} and a known failure value")
    plan = Access(name, relative, miss, result(r, string, k))
    r.finish()
    return plan


def operation(rule):
    if rule.clause != TO_INTEGER:
        return access(rule).emit()
    r = Reader(rule)
    text = conversion(r)
    r.finish()
    return text


def previous_method(rule):
    method = access(rule, previous=True)
    # In ES2025 the continuation takes the value returned by RequireObjectCoercible.
    return f"""theorem {method.name}_2025_agrees<S>(vm: Calls<S>, symbol: ℕ, digits: DecimalFormat,
    policy: NumericText::Policy, receiver, index: Value, st: S):
    coercible_2025(vm, receiver).bind(λ value => vm.to_string(symbol, digits, value).bind(
        λ s => vm.to_integer_or_infinity(symbol, policy, index).map(λ p => s.{method.name}(p)))).run(st) =
    vm.{method.name}(symbol, digits, policy, receiver, index).run(st)
{{
    coercible_2025_agrees<S, Value>(vm, receiver, λ value => vm.to_string(symbol, digits, value).bind(
        λ s => vm.to_integer_or_infinity(symbol, policy, index).map(λ p => s.{method.name}(p))), st)
}}"""


def absolute(helper, rule, prefix=""):
    r = Reader(helper)
    value, length = r.names["_value_"], r.names["_length_"]
    i = r.bind(f"? ToIntegerOrInfinity({value})")
    r.expect(f"If {i} is finite and {i} &lt; 0, set {i} to {length} + {i}.")
    r.expect(f"Return {i}.")
    r.finish()
    method = access(rule, draft=True)
    return f"""fn {prefix}absolute(p: IntegerOrInfinity, length: ℕ) → IntegerOrInfinity {{
    match p {{
        Unbounded(_) => p,
        Integral(z) => if z < 0 {{ Integral(OfNat(length) + z) }} else {{ p }},
    }}
}}

fn {prefix}to_absolute_index<S>(
    vm: Calls<S>,
    symbol: ℕ,
    policy: NumericText::Policy,
    value: Value,
    length: ℕ,
) → Eval<S, IntegerOrInfinity> {{
    vm.to_integer_or_infinity(symbol, policy, value).map(λ p => {prefix}absolute(p, length))
}}

fn {prefix}select(s: JSString, p: IntegerOrInfinity) → Value {{
    {method.choose("p")}
}}

fn {prefix}string_at<S>(
    vm: Calls<S>,
    symbol: ℕ,
    digits: DecimalFormat,
    policy: NumericText::Policy,
    receiver, index: Value,
) → Eval<S, Value> {{
    let _ <- vm.require_object_coercible(receiver);
    let s <- vm.to_string(symbol, digits, receiver);
    let k <- {prefix}to_absolute_index(vm, symbol, policy, index, s.value.len());
    Eval::pure({prefix}select(s, k))
}}"""
