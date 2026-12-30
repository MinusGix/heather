"""The draft's ToFixedSizeInteger and its fixed-width BigInt and Number callers."""
import hashlib
from textwrap import indent

from references import Reader
from source import DIRECTORY, WIDTH_HEADERS, NUMBER_WIDTH_HEADERS, NUMBER_SIZES, read_algorithms
from structured import require

FIXED = "sec-tofixedsizeinteger"
HELPER = {
    FIXED: "ToFixedSizeInteger ( _int_: an integer, +∞, or -∞, _signed_: ~unsigned~ or ~signed~, "
           "_bitWidth_: a positive integer, ): an integer",
}
BIGINT = {clause: header for clause, header in WIDTH_HEADERS.items() if clause.endswith("64")}
CALLERS = BIGINT | NUMBER_WIDTH_HEADERS
SELECTED = HELPER | CALLERS
SNAPSHOT = DIRECTORY / "draft-width.html"
OUTPUT = DIRECTORY / "draft_width.hthr"
PIN = "ea1bc29b8b0a96273e07ee09ea1eeb03f18f6c663f14f55520096b88eb96dd98"


def fixed(rule, prefix):
    r = Reader(rule)
    value, sign, width = (r.names[k] for k in ("_int_", "_signed_", "_bitWidth_"))
    r.expect(f"If {value} = +∞ or {value} = -∞, return 0.")
    modulus = f"2<sup>{width}</sup>"
    residue = r.bind(f"{value} modulo {modulus}")
    r.expect(f"NOTE: The following step does not change the two's complement representation of {residue}.")
    r.expect(f"If {sign} is ~signed~ and {residue} ≥ 2<sup>{width} - 1</sup>, "
             f"set {residue} to {residue} - {modulus}.")
    r.expect(f"Return {residue}.")
    r.finish()
    return f"""// The positive bitWidth is Succ(k).
fn {prefix}to_fixed_size_integer(value: IntegerOrInfinity, sign: Bool, k: ℕ) → ℤ {{
    match value {{
        Unbounded(_) => 0,
        Integral(z) => {{
            let r := z % OfNat(2 ^ Succ(k));
            if sign {{
                if OfNat(2 ^ k) <= r {{ r - OfNat(2 ^ Succ(k)) }} else {{ r }}
            }} else {{
                r
            }}
        }},
    }}
}}"""


def caller(rule, prefix):
    r = Reader(rule)
    z = r.bind(f'ℝ(? ToBigInt({r.names["_argument_"]}))')
    mode, width = r.match(rf"Return ℤ\(ToFixedSizeInteger\({z}, ~(signed|unsigned)~, ([1-9][0-9]*)\)\)\.")
    r.finish()
    sign = "true" if mode == "signed" else "false"
    name = "to_bigint64" if rule.name == "ToBigInt64" else "to_biguint64"
    return f"""fn {prefix}{name}<S>(vm: Calls<S>, symbol: ℕ, argument: Value) → Eval<S, ℤ> {{
    let z <- vm.to_bigint(symbol, argument);
    Eval::pure({prefix}to_fixed_size_integer(Integral(z), {sign}, {int(width) - 1}))
}}"""


def number_caller(rule, prefix):
    r = Reader(rule)
    value = r.bind(f'? ToIntegerOrInfinity({r.names["_argument_"]})')
    mode, width = r.match(rf"Return 𝔽\(ToFixedSizeInteger\({value}, ~(signed|unsigned)~, ([1-9][0-9]*)\)\)\.")
    r.finish()
    require(int(width) <= 53, "need an exact integral Number")
    sign = "true" if mode == "signed" else "false"
    name = NUMBER_SIZES[rule.name]
    return f"""fn {prefix}{name}<S>(vm: Calls<S>, symbol: ℕ, policy: NumericText::Policy, arg: Value) → Eval<S, JSNumber> {{
    vm.to_integer_or_infinity(symbol, policy, arg).map(λ z =>
        SafeInteger::from_integer({prefix}to_fixed_size_integer(z, {sign}, {int(width) - 1})))
}}"""


def body(rules, prefix=""):
    helper, *callers = rules
    require(tuple(r.clause for r in rules) == tuple(SELECTED), "expected all fixed-width conversions")
    parts = [fixed(helper, prefix)]
    for rule in callers:
        reader = caller if rule.clause in BIGINT else number_caller
        parts.append(reader(rule, prefix))
    return "\n\n".join(parts)


def generate(snapshot, revision):
    if hashlib.sha256(snapshot.encode("utf-8")).hexdigest() != PIN:
        raise ValueError("changed draft width excerpt, check the full draft with --source")
    rules = read_algorithms(snapshot, headers=SELECTED, productions={})
    return f"""// Translated from tc39/ecma262@{revision}, spec.html.
// © 2026 Ecma International. See LICENSE-ECMA. Regenerate with scripts/ecma-import/draft.py --write.
import self::bigint_bits;
import self::integer_value;

namespace Draft {{
{indent(body(rules), "    ")}
}}
"""


def comparison(helper, callers):
    # Compare the helper at arbitrary positive width, independently of the callers.
    parts = [fixed(helper, "candidate_"),
             "theorem candidate_fixed_agrees: candidate_to_fixed_size_integer = to_fixed_size_integer { Refl() }"]
    for rule in callers:
        if rule.clause in NUMBER_WIDTH_HEADERS:
            name = NUMBER_SIZES[rule.name]
            parts.append(number_caller(rule, "candidate_"))
            parts.append(f"""theorem candidate_{name}_agrees<S>(vm: Calls<S>, symbol: ℕ, p: NumericText::Policy, arg: Value, s: S):
    candidate_{name}(vm, symbol, p, arg).run(s) = vm.{name}(symbol, p, arg).run(s)
{{
    {name}_agrees(vm, symbol, p, arg, s)
}}""")
            continue
        parts.append(caller(rule, "candidate_"))
        name = "to_bigint64" if rule.name == "ToBigInt64" else "to_biguint64"
        parts.append(f"""theorem candidate_{name}_agrees<S>(vm: Calls<S>, symbol: ℕ, arg: Value, s: S):
    candidate_{name}(vm, symbol, arg).run(s) = vm.{name}(symbol, arg).run(s)
{{
    {name}_agrees(vm, symbol, arg, s)
}}""")
    return "namespace Draft {\n" + indent("\n\n".join(parts), "    ") + "\n}"
