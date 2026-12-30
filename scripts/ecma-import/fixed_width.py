"""The draft's ToFixedSizeInteger and its fixed-width BigInt callers."""
import hashlib
from textwrap import indent

from references import Reader
from source import DIRECTORY, WIDTH_HEADERS, read_algorithms
from structured import require

FIXED = "sec-tofixedsizeinteger"
HELPER = {
    FIXED: "ToFixedSizeInteger ( _int_: an integer, +∞, or -∞, _signed_: ~unsigned~ or ~signed~, "
           "_bitWidth_: a positive integer, ): an integer",
}
BIGINT = {clause: header for clause, header in WIDTH_HEADERS.items() if clause.endswith("64")}
SELECTED = HELPER | BIGINT
SNAPSHOT = DIRECTORY / "draft-width.html"
OUTPUT = DIRECTORY / "draft_width.hthr"
PIN = "d598f69ba0f136ee4c034b52c73e19efa4d0dc8fddb1e245fa03005d5a161a03"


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


def body(rules, prefix=""):
    helper, signed, unsigned = rules
    require(tuple(r.clause for r in rules) == tuple(SELECTED), "expected two fixed-width BigInt conversions")
    return "\n\n".join([fixed(helper, prefix), caller(signed, prefix), caller(unsigned, prefix)])


def generate(snapshot, revision):
    if hashlib.sha256(snapshot.encode("utf-8")).hexdigest() != PIN:
        raise ValueError("changed draft width excerpt, check the full draft with --source")
    rules = read_algorithms(snapshot, headers=SELECTED, productions={})
    return f"""// Translated from tc39/ecma262@{revision}, spec.html.
// © 2026 Ecma International. See LICENSE-ECMA. Regenerate with scripts/ecma-import/draft.py --write.
import self::bigint_bits;

namespace Draft {{
{indent(body(rules), "    ")}
}}
"""


def comparison(helper, callers):
    # Check the helper on all its inputs, even though both callers use 64.
    parts = [fixed(helper, "candidate_"),
             "theorem candidate_fixed_agrees: candidate_to_fixed_size_integer = to_fixed_size_integer { Refl() }"]
    for rule in callers:
        parts.append(caller(rule, "candidate_"))
        name = "to_bigint64" if rule.name == "ToBigInt64" else "to_biguint64"
        parts.append(f"""theorem candidate_{name}_agrees<S>(vm: Calls<S>, symbol: ℕ, arg: Value, s: S):
    candidate_{name}(vm, symbol, arg).run(s) = vm.{name}(symbol, arg).run(s)
{{
    {name}_agrees(vm, symbol, arg, s)
}}""")
    return "namespace Draft {\n" + indent("\n\n".join(parts), "    ") + "\n}"
