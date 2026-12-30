"""Translate BigInt's entry points, including the primitive conversion table."""
import re

from references import Reader
from structured import require


ERROR = r"\*(TypeError|RangeError|SyntaxError)\* exception\."


def throwing(text):
    match = re.fullmatch(r"Throw a " + ERROR, text)
    require(match, "expected a conversion exception")
    return match[1]


def table(r, rule):
    value = r.names["_argument_"]
    prim = r.bind(f"? ToPrimitive({value}, ~number~)")
    r.expect(f'Return the value that {prim} corresponds to in <emu-xref href="#table-tobigint"></emu-xref>.')
    cases = rule.conversion
    require(cases and cases.steps_before == r.index, "missing ToBigInt table")
    rows = {row.name: row.result for row in cases.rows}
    require(rows["BigInt"] == f"Return {prim}.", "expected identity on BigInt")
    boolean = re.fullmatch(rf"Return `([01])n` if {prim} is \*true\* and `([01])n` if {prim} is \*false\*\.",
                           rows["Boolean"])
    require(boolean, "expected the two Boolean results")
    x = r.bind(f"StringToBigInt({prim})")
    error, = r.match(rf"If {x} is \*undefined\*, throw a " + ERROR)
    r.expect(f"Return {x}.")
    return f"""fn Primitive::as_bigint<S>(p: Primitive, ops: PropertyOps<S>) → Eval<S, ℤ> {{
    match p {{
        Plain(PUndef) => ops.error({throwing(rows["Undefined"])}),
        Plain(PNull) => ops.error({throwing(rows["Null"])}),
        Plain(PBool(b)) => Eval::pure(if b {{ {boolean[1]} }} else {{ {boolean[2]} }}),
        Plain(PBigInt(z)) => Eval::pure(z),
        Plain(PNumber(_)) => ops.error({throwing(rows["Number"])}),
        Plain(PString(s)) => match s.to_bigint() {{
            Some(z) => Eval::pure(z),
            None => ops.error({error}),
        }},
        SymbolId(_) => ops.error({throwing(rows["Symbol"])}),
    }}
}}

fn Calls::to_bigint<S>(vm: Calls<S>, symbol: ℕ, argument: Value) → Eval<S, ℤ> {{
    let prim <- vm.to_primitive(symbol, argument, Some(NumberHint));
    prim.as_bigint(vm.ops)
}}"""


def integer(r):
    n = r.names["_number_"]
    error, = r.match(f"If {n} is not an integral Number, throw a " + ERROR)
    r.expect(f"Return ℤ(ℝ({n})).")
    return f"""fn PropertyOps::number_to_bigint<S>(ops: PropertyOps<S>, number: JSNumber) → Eval<S, ℤ> {{
    match Number(number).integral_number() {{
        None => ops.error({error}),
        Some(z) => Eval::pure(z),
    }}
}}"""


def builtin(r):
    value = r.names["_value_"]
    error, = r.match(r"If NewTarget is not \*undefined\*, throw a " + ERROR)
    prim = r.bind(f"? ToPrimitive({value}, ~number~)")
    r.expect(f"If {prim} is a Number, return ? NumberToBigInt({prim}).")
    r.match(rf'(?:Return|Otherwise, return) \? <emu-meta suppress-effects="user-code">ToBigInt\({prim}\)</emu-meta>\.')
    return f"""fn Calls::bigint_constructor<S>(vm: Calls<S>, new_target: Option<ℕ>, symbol: ℕ, value: Value) → Eval<S, ℤ> {{
    if let Some(_) := new_target {{
        return vm.ops.error({error});
    }}
    let prim <- vm.to_primitive(symbol, value, Some(NumberHint));
    match prim {{
        Plain(PNumber(n)) => vm.ops.number_to_bigint(n),
        _ => vm.to_bigint(symbol, prim.value()),
    }}
}}"""


def operation(rule):
    r = Reader(rule)
    if rule.name == "ToBigInt":
        result = table(r, rule)
    elif rule.name == "NumberToBigInt":
        result = integer(r)
    else:
        require(rule.name == "BigInt", "unknown BigInt entry point")
        result = builtin(r)
    r.finish()
    return result


def narrow(rule):
    """Recognize both the dynamic and the fixed-width conversion idioms."""
    r = Reader(rule)
    dynamic = "_bits_" in r.names
    signed = rule.name in ("BigInt.asIntN", "ToBigInt64")
    if dynamic:
        bits = r.names["_bits_"]
        integer = r.names["_bigint_"]
        r.expect(f"Set {bits} to ? ToIndex({bits}).")
        r.expect(f"Set {integer} to ? ToBigInt({integer}).")
        exponent = f"{bits} - 1"
    else:
        integer = r.bind(f'? ToBigInt({r.names["_argument_"]})')
        bits, exponent = "64", "63"
    modulus = f"2<sup>{bits}</sup>"
    residue = f"ℝ({integer}) modulo {modulus}"
    if signed or not dynamic:
        residue = r.bind(residue)
    if signed:
        high = f"If {residue} ≥ 2<sup>{exponent}</sup>, return ℤ({residue} - {modulus})"
        # ES2025 prints both returns on a single line.
        tail, = r.match(re.escape(high) + rf"(\.|; otherwise,? return ℤ\({residue}\)\.)")
        if tail == ".":
            r.expect(f"Return ℤ({residue}).")
    else:
        r.expect(f"Return ℤ({residue}).")
    r.finish()
    cast = "signed" if signed else "unsigned"
    if dynamic:
        op = "as_int_n" if signed else "as_uint_n"
        return f"""fn Calls::{op}<S>(vm: Calls<S>, symbol: ℕ, policy: NumericText::Policy, bits, bigint: Value) → Eval<S, ℤ> {{
    let width <- vm.to_index(symbol, policy, bits);
    let z <- vm.to_bigint(symbol, bigint);
    Eval::pure(BigN::{cast}(width.value, z))
}}"""
    op = "to_bigint64" if signed else "to_biguint64"
    return f"""fn Calls::{op}<S>(vm: Calls<S>, symbol: ℕ, argument: Value) → Eval<S, ℤ> {{
    let z <- vm.to_bigint(symbol, argument);
    Eval::pure(BigN::{cast}(64, z))
}}"""
