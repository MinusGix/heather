"""The two lessThan methods, ToNumeric, IsLessThan and the four callers."""
from itertools import product
import re

from references import Reader, bit
from source import ORDER_OPERATORS, PARAMETER

FLOAT = "<sub>𝔽</sub>"
PLUS, MINUS = "*+∞*" + FLOAT, "*-∞*" + FLOAT
KINDS = ("*NaN*", PLUS, MINUS, "finite")
PATTERNS = ("NaN(_)", "Inf(false, _)", "Inf(true, _)", "FFin({})")
ORDER_NAMES = {"<": "lt", ">": "gt", "<=": "le", ">=": "ge"}
SUPPRESS = '<emu-meta suppress-effects="user-code">{}({})</emu-meta>'


def condition(test, x, y, a, b):
    """Resolve tag tests. Keep finite identity and sign tests as Heather terms."""
    if test == f"{x} is {y}":
        return "x == y" if a == b == "finite" else a == b
    if test == f"{x} or {y} is *NaN*":
        return "*NaN*" in (a, b)
    for op in ("or", "and"):
        if f" {op} " in test:
            left, right = (condition(t, x, y, a, b) for t in test.split(f" {op} "))
            if op == "or" and isinstance(left, bool) and isinstance(right, bool):
                return left or right
            if op == "and":
                if isinstance(left, bool):
                    return left and right
                if isinstance(right, bool):
                    return right and left
                return f"{left} && {right}"
            break
    for name, tag, code in [(x, a, "x"), (y, b, "y")]:
        if test.startswith(name + " is "):
            value = test.removeprefix(name + " is ")
            if value in KINDS[:3]:
                return tag == value
            if value in ("*+0*" + FLOAT, "*-0*" + FLOAT):
                return tag == "finite" and f"{code} == JSNumber::zero({str(value[1] == '-').lower()})"
    raise ValueError(f"unsupported numeric test {test!r}")


def guard(r):
    test, answer = r.match(r"If (.+), return (\*true\*|\*false\*|\*undefined\*)\.")
    return test, "None" if answer == "*undefined*" else f"Some({bit(answer)})"


def real_comparison(r, x, y):
    r.expect(f"If ℝ({x}) &lt; ℝ({y}), return *true*.")
    r.expect("Return *false*.")


def specialize(tests, x, y, a, b):
    branches = []
    for test, result in tests:
        pred = condition(test, x, y, a, b)
        if pred is True:
            if branches:
                raise ValueError("early return shadows a finite comparison")
            return result
        if pred is not False:
            if a != "finite" or b != "finite":
                raise ValueError("finite test outside two finite numbers")
            branches.append(f"            if {pred} {{\n                return {result};\n            }}")
    if any(t in KINDS[:3] for t in (a, b)):
        raise ValueError(f"non-finite pair reaches ℝ: {a}, {b}")
    lhs = "Rat::of_int(a)" if a == "bigint" else "fval(binary64(), a)"
    rhs = "Rat::of_int(b)" if b == "bigint" else "fval(binary64(), b)"
    final = f"Some(Rat::lt_bool({lhs}, {rhs}))"
    if not branches:
        return final
    return "{\n" + "\n".join(branches) + f"\n            {final}\n        }}"


def number_method(r, x, y):
    tests = [guard(r) for _ in range(9)]
    if r.take() not in (f"Assert: {x} and {y} are finite.", f"Assert: {x} and {y} are finite Numbers."):
        raise ValueError("expected finiteness assertion")
    real_comparison(r, x, y)
    table = {(a, b): specialize(tests, x, y, a, b) for a, b in product(KINDS, repeat=2)}
    lines = ["fn JSNumber::less_than(x, y: JSNumber) → Option<Bool> {", "    match (x, y) {"]
    # Merge uniform rows and columns. Left-over cells keep both tags.
    for i, tag in enumerate(KINDS[:3]):
        for side in (0, 1):
            cells = [key for key in table if key[side] == tag]
            if len({table[key] for key in cells}) == 1:
                pattern = ["_", "_"]
                pattern[side] = PATTERNS[i]
                lines.append(f"        ({', '.join(pattern)}) => {table[cells[0]]},")
                for key in cells:
                    del table[key]
    for (a, b), result in table.items():
        left = PATTERNS[KINDS.index(a)].format("a")
        right = PATTERNS[KINDS.index(b)].format("b")
        lines.append(f"        ({left}, {right}) => {result},")
    return "\n".join([*lines, "    }", "}"])


def to_numeric(r):
    arg = r.names["_value_"]
    p = r.bind(f"? ToPrimitive({arg}, ~number~)")
    r.expect(f"If {p} is a BigInt, return {p}.")
    r.expect(f"Return ? {SUPPRESS.format('ToNumber', p)}.")
    return """fn Calls::to_numeric<S>(vm: Calls<S>, symbol: ℕ, policy: NumericText::Policy, input: Value) → Eval<S, Numeric> {
    let p <- vm.to_primitive(symbol, input, Some(NumberHint));
    match p {
        Plain(PBigInt(z)) => Eval::pure(AsBigInt(z)),
        _ => vm.to_number(symbol, policy, p.value()).map(AsNumber),
    }
}"""


def string_order(r, x, y):
    r.expect(f'[id="step-arc-string-check"] If {x} is a String and {y} is a String, then')
    lx = r.bind(f"the length of {x}", 1)
    ly = r.bind(f"the length of {y}", 1)
    index, = r.match(rf"For each integer ({PARAMETER.pattern}) such that 0 ≤ \1 &lt; " +
                     re.escape(f"min({lx}, {ly}), in ascending order, do"), 1)
    if index in r.bound:
        raise ValueError("expected a fresh string index")
    r.bound.add(index)
    a = r.bind(f"the numeric value of the code unit at index {index} within {x}", 2)
    b = r.bind(f"the numeric value of the code unit at index {index} within {y}", 2)

    def answer(test, depth=2):
        prefix = f"If {test}, return " if test else "Return "
        result, = r.match(re.escape(prefix) + r"(\*true\*|\*false\*)\.", depth)
        return bit(result)

    less = answer(f"{a} &lt; {b}")
    greater = answer(f"{a} > {b}")
    shorter = answer(f"{lx} &lt; {ly}", 1)
    final = answer(None, 1)
    # Consume a pair of heads per iteration. The final length test is
    # true precisely when the first list alone has been exhausted.
    return f"""fn JSString::units_less(xs: List<CodeUnit>) → List<CodeUnit> → Bool {{
    match xs {{
        [] => λ ys => match ys {{
            [] => {final},
            [_, .._] => {shorter},
        }},
        [a, .._] with (rest) => λ ys => match ys {{
            [] => {final},
            [b, ..bs] => {{
                if Nat::le_bool(Succ(a.value), b.value) {{
                    return {less};
                }}
                if Nat::le_bool(Succ(b.value), a.value) {{
                    return {greater};
                }}
                rest(bs)
            }},
        }},
    }}
}}

fn JSString::less_than(x, y: JSString) → Bool {{ JSString::units_less(x.value, y.value) }}"""


def parse_integer(r, x, y, left):
    saved = r.bound.copy()
    types = ("BigInt", "String") if left else ("String", "BigInt")
    r.expect(f"If {x} is a {types[0]} and {y} is a {types[1]}, then")
    n = r.bind(f"StringToBigInt({y if left else x})", 1)
    r.expect(f"If {n} is *undefined*, return *undefined*.", 1)
    a, b = (x, n) if left else (n, y)
    r.expect(f"Return BigInt::lessThan({a}, {b}).", 1)
    r.bound = saved
    patterns = ("PBigInt(k)", "PString(s)") if left else ("PString(s)", "PBigInt(k)")
    args = "k, n" if left else "n, k"
    return (f"        (Plain({patterns[0]}), Plain({patterns[1]})) =>\n"
            f"            Eval::pure(s.to_bigint().map(λ n => JSBigInt::less_than({args}))),")


def numeric_order(r, x, y):
    r.expect(f"If SameType({x}, {y}) is *true*, then")
    if r.lines[r.index:r.index + 1] == (f"  1. If {x} is a Number, then",):
        r.expect(f"If {x} is a Number, then", 1)
        r.expect(f"Return Number::lessThan({x}, {y}).", 2)
        r.expect("Else,", 1)
        depth = 2
    else:
        r.expect(f"If {x} is a Number, return Number::lessThan({x}, {y}).", 1)
        depth = 1
    r.expect(f"Assert: {x} is a BigInt.", depth)
    r.expect(f"Return BigInt::lessThan({x}, {y}).", depth)
    r.expect(f"Assert: {x} is a BigInt and {y} is a Number, or {x} is a Number and {y} is a BigInt.")
    tests = [guard(r) for _ in range(3)]
    real_comparison(r, x, y)
    lines = ["fn Numeric::less_than(x, y: Numeric) → Option<Bool> {", "    match (x, y) {",
             "        (AsNumber(a), AsNumber(b)) => JSNumber::less_than(a, b),",
             "        (AsBigInt(a), AsBigInt(b)) => Some(JSBigInt::less_than(a, b)),"]
    for i, tag in enumerate(KINDS):
        for a, b in [(tag, "bigint"), ("bigint", tag)]:
            code = specialize(tests, x, y, a, b)
            left = "AsBigInt(a)" if a == "bigint" else f"AsNumber({PATTERNS[i].format('a')})"
            right = "AsBigInt(b)" if b == "bigint" else f"AsNumber({PATTERNS[i].format('b')})"
            lines.append(f"        ({left}, {right}) => {code},")
    return "\n".join([*lines, "    }", "}"])


def less_than(r):
    x, y = r.names["_x_"], r.names["_y_"]
    initial = r.bound.copy()
    r.expect(f"If {r.names['_LeftFirst_']} is *true*, then")
    px = r.bind(f"? ToPrimitive({x}, ~number~)", 1)
    py = r.bind(f"? ToPrimitive({y}, ~number~)", 1)
    r.expect("Else,")
    r.expect("NOTE: The order of evaluation needs to be reversed to preserve left to right evaluation.", 1)
    r.bound = initial
    if r.bind(f"? ToPrimitive({y}, ~number~)", 1) != py or r.bind(f"? ToPrimitive({x}, ~number~)", 1) != px:
        raise ValueError("inconsistent primitive binding across conversion orders")
    initial = r.bound.copy()
    strings = string_order(r, px, py)
    # In 2025 the rest of the algorithm lives inside an Else. The
    # checked two-string path above returns on every exit.
    if r.lines[r.index:r.index + 1] == ("1. Else,",):
        tail = r.lines[r.index + 1:]
        if not tail or any(not s.startswith("  ") for s in tail):
            raise ValueError("expected all remaining steps inside the string alternative")
        r.lines = r.lines[:r.index] + tuple(s[2:] for s in tail)
    r.bound = initial
    left = parse_integer(r, px, py, True)
    right = parse_integer(r, px, py, False)
    r.expect(f"NOTE: Because {px} and {py} are primitive values, evaluation order is not important.")
    nx = r.bind("? " + SUPPRESS.format("ToNumeric", px))
    ny = r.bind("? " + SUPPRESS.format("ToNumeric", py))
    numeric = numeric_order(r, nx, ny)
    return f"""{strings}

{numeric}

fn Calls::primitive_less<S>(
    vm: Calls<S>,
    symbol: ℕ,
    policy: NumericText::Policy,
    x, y: Primitive,
) → Eval<S, Option<Bool>> {{
    match (x, y) {{
        (Plain(PString(a)), Plain(PString(b))) => Eval::pure(Some(a.less_than(b))),
{left}
{right}
        _ => {{
            let a <- vm.to_numeric(symbol, policy, x.value());
            let b <- vm.to_numeric(symbol, policy, y.value());
            Eval::pure(a.less_than(b))
        }},
    }}
}}

fn Calls::is_less_than<S>(
    vm: Calls<S>,
    symbol: ℕ,
    policy: NumericText::Policy,
    x, y: Value,
    left_first: Bool,
) → Eval<S, Option<Bool>> {{
    if left_first {{
        let a <- vm.to_primitive(symbol, x, Some(NumberHint));
        let b <- vm.to_primitive(symbol, y, Some(NumberHint));
        vm.primitive_less(symbol, policy, a, b)
    }} else {{
        let b <- vm.to_primitive(symbol, y, Some(NumberHint));
        let a <- vm.to_primitive(symbol, x, Some(NumberHint));
        vm.primitive_less(symbol, policy, a, b)
    }}
}}"""


def evaluation(r, op):
    left = r.bind("? Evaluation of |RelationalExpression|")
    x = r.bind(f"? GetValue({left})")
    right = r.bind("? Evaluation of |ShiftExpression|")
    y = r.bind(f"? GetValue({right})")
    var = PARAMETER.pattern
    result, a, b, first = r.match(
        rf"Let ({var}) be \? IsLessThan\(({var}), ({var}), (\*true\*|\*false\*)\)\.")
    if result in r.bound or {a, b} != {x, y}:
        raise ValueError("expected a fresh comparison of both values")
    args = "x, y" if a == x else "y, x"
    test = r.take()
    if test == f"If {result} is *undefined*, return *false*.":
        r.expect(f"Return {result}.")
        answer = "b"
    elif test == f"If {result} is either *true* or *undefined*, return *false*.":
        r.expect("Return *true*.")
        answer = "! b"
    else:
        raise ValueError("unexpected unordered result test")
    return f"""fn Calls::{ORDER_NAMES[op]}<S>(vm: Calls<S>, symbol: ℕ, policy: NumericText::Policy, left, right: Operand<S>) → Eval<S, Value> {{
    let l_ref <- left;
    let x <- l_ref.get_value();
    let r_ref <- right;
    let y <- r_ref.get_value();
    let result <- vm.is_less_than(symbol, policy, {args}, {bit(first)});
    Eval::pure(Boolean(match result {{
        None => false,
        Some(b) => {answer},
    }}))
}}"""


def returns(lines):
    for line in lines:
        # An inline return/return alternative is equivalent to a
        # conditional early return and its unconditional continuation.
        if m := re.fullmatch(r"( *)1\. If (.+), return (.+?)(?:; otherwise|\. Otherwise,) return (.+)\.", line):
            yield f"{m[1]}1. If {m[2]}, return {m[3]}."
            yield f"{m[1]}1. Return {m[4]}."
        else:
            yield line


def operation(rule):
    r = Reader(rule)
    r.lines = tuple(returns(rule.steps))
    if rule.name == "ToNumeric":
        code = to_numeric(r)
    elif rule.name == "Number::lessThan":
        code = number_method(r, r.names["_x_"], r.names["_y_"])
    elif rule.name == "BigInt::lessThan":
        real_comparison(r, r.names["_x_"], r.names["_y_"])
        code = "fn JSBigInt::less_than(x, y: ℤ) → Bool { Int::le_bool(x.succ(), y) }"
    elif rule.name == "IsLessThan":
        code = less_than(r)
    elif rule.name in ORDER_OPERATORS:
        code = evaluation(r, rule.name)
    else:
        raise ValueError(f"unsupported ordering operation {rule.name}")
    r.finish()
    return code
