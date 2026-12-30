"""Compare the draft SnapToInteger helper and the effectful BigInt formatter."""
import hashlib
from textwrap import indent

import radix_model
from references import Reader
from source import DIRECTORY, FORMAT_METHOD, HEADERS, read_algorithms, truncation
from structured import require

SNAP = "sec-snaptointeger"
HELPER = {
    SNAP: ("SnapToInteger ( _arg_: an ECMAScript language value, _nonIntHandling_: ~reject~ or ~truncate~, "
           "optional _minimum_: an integer, optional _maximum_: an integer, ): either a normal completion "
           "containing an integer or a throw completion"),
}
SELECTED = {**HELPER, FORMAT_METHOD: HEADERS[FORMAT_METHOD]}
PIN = "3b07d753c894cfcd5b852bf9dfc63a2774e206bcb84e9d1faa0fad01055c1a9b"
SNAPSHOT = DIRECTORY / "draft-radix.html"
OUTPUT = DIRECTORY / "draft_radix.hthr"


def helper(rule, prefix):
    r = Reader(rule)
    n = r.bind(f"? ToNumber({r.names['_arg_']})")
    error = ", throw a *RangeError* exception."
    r.expect(f"If {n} is one of *NaN*, *+∞*<sub>𝔽</sub>, or *-∞*<sub>𝔽</sub>" + error)
    mv = r.bind(f"ℝ({n})")
    r.expect(f"If {r.names['_nonIntHandling_']} is ~truncate~, set {mv} to truncate({mv}).")
    r.expect(f"If {mv} is not an integer" + error)
    for name, op in (("_minimum_", "&lt;"), ("_maximum_", ">")):
        bound = r.names[name]
        r.expect(f"If {bound} is present and {mv} {op} {bound}" + error)
    r.expect(f"Return {mv}.")
    r.finish()
    # After truncation the value is already an integer. For ~reject~
    # test the mathematical value of the original Number instead.
    return f"""fn {prefix}bounds(lo, hi: Option<ℤ>, z: ℤ) → Option<Snap::ResultIn(lo, hi)> {{
    if ok: Snap::limit(lo, z) <= z ∧ z <= Snap::limit(hi, z) {{
        Some(Restricted::mk(z, ok))
    }} else {{
        None
    }}
}}

fn {prefix}snap(n: JSNumber, mode: Snap::Mode, lo, hi: Option<ℤ>) → Option<Snap::ResultIn(lo, hi)> {{
    match n {{
        NaN(_) => None,
        Inf(_, _) => None,
        FFin(f) => {{
            let z := match mode {{
                Truncate => Some(JSIndex::truncate(fval(binary64, f))),
                Reject => JSNumber::integral(f),
            }};
            match z {{
                Some(value) => {prefix}bounds(lo, hi, value),
                None => None,
            }}
        }},
    }}
}}

fn {prefix}snap_to_integer<S>(
    vm: Calls<S>,
    symbol: ℕ,
    p: NumericText::Policy,
    arg: Value,
    mode: Snap::Mode,
    lo, hi: Option<ℤ>,
) → Eval<S, Snap::ResultIn(lo, hi)> {{
    let n <- vm.to_number(symbol, p, arg);
    match {prefix}snap(n, mode, lo, hi) {{
        None => vm.ops.error(RangeError),
        Some(z) => Eval::pure(z),
    }}
}}"""


def method(rule, prefix):
    r = Reader(rule)
    x, base, default = radix_model.argument(r)
    mode, low, high = r.match(rf"Else, let {base} be \? SnapToInteger\({r.names['_radix_']}, "
                              r"~(truncate|reject)~, ([0-9]+), ([0-9]+)\)\.")
    require((low, high) == ("2", "36"), "SnapToInteger must produce a valid radix")
    r.expect(f"Return BigInt::toString({x}, {base}).")
    r.finish()
    mode = mode.capitalize()
    return f"""fn {prefix}radix<S>(vm: Calls<S>, symbol: ℕ, p: NumericText::Policy, arg: Value) → Eval<S, JSRadix> {{
    match arg {{
        Undefined => Eval::pure(JSRadix::make({default})),
        _ => {prefix}snap_to_integer(vm, symbol, p, arg, {mode}, Some({low}), Some({high})).map(Snap::as_radix),
    }}
}}

fn {prefix}bigint_to_string<S>(
    vm: Calls<S>,
    slots: S → ℕ → PrimitiveSlots,
    symbol: ℕ,
    p: NumericText::Policy,
    v, arg: Value,
) → Eval<S, Option<JSString>> {{
    let x <- Receiver::mk(vm.ops, slots).this_bigint_value(v);
    let r <- {prefix}radix(vm, symbol, p, arg);
    Eval::pure(JSBigInt::to_string(x, r))
}}"""


def body(snap, caller, prefix=""):
    return helper(snap, prefix) + "\n\n" + method(caller, prefix)


def generate(snapshot, revision):
    if hashlib.sha256(snapshot.encode("utf-8")).hexdigest() != PIN:
        raise ValueError("changed draft radix excerpt, check the full draft with --source")
    truncation(snapshot)
    rules = read_algorithms(snapshot, headers=SELECTED, productions={})
    return f"""// Translated from tc39/ecma262@{revision}, spec.html.
// © 2026 Ecma International. See LICENSE-ECMA. Regenerate with scripts/ecma-import/draft.py --write.
import self::snap_data;

namespace Draft {{
{indent(body(*rules), "    ")}
}}
"""


def comparison(snap, caller):
    code = body(snap, caller, "candidate_") + """

theorem candidate_snap_agrees<S>: candidate_snap_to_integer<S> = snap_to_integer<S> { Refl() }

theorem candidate_radix_agrees<S>(vm: Calls<S>, slots: S → ℕ → PrimitiveSlots, symbol: ℕ,
    p: NumericText::Policy, v, arg: Value, s: S):
    candidate_bigint_to_string(vm, slots, symbol, p, v, arg).run(s) =
        vm.bigint_to_string(slots, symbol, p, v, arg).run(s)
{
    bigint_to_string_agrees(vm, slots, symbol, p, v, arg, s)
}"""
    return "namespace Draft {\n" + indent(code, "    ") + "\n}"
