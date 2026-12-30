#!/usr/bin/env python3
"""Specialize Number::toString to decimal array keys, including its choice of digits."""
import argparse
from dataclasses import dataclass
import hashlib
from pathlib import Path
import re
import sys
from textwrap import dedent

from source import DIRECTORY, HEADERS, REVISION, SPEC_SHA256, clauses, pinned_snapshot, read_algorithms
from structured import require

SECTION = "sec-numeric-types-number-tostring"
SNAPSHOT = DIRECTORY / "index-format.html"
OUTPUT = DIRECTORY / "decimal_contract.hthr"
PIN = "f3b0baf63e6435bb103d88a828f51967500a2166637c2b89597ddb1d5badd047"
ANCHOR = "step-number-tostring-intermediate-values"


def paragraph(text, name):
    tag = f'id="{name}"'
    matches = [line.strip() for line in text.splitlines() if tag in line]
    require(len(matches) == 1 and matches[0].startswith("<p>") and matches[0].endswith("</p>"),
            f"expected one definition of {name}")
    return matches[0]


def excerpt(raw):
    require(hashlib.sha256(raw).hexdigest() == SPEC_SHA256, f"expected spec.html at tc39/ecma262@{REVISION}")
    text = raw.decode()
    notice = f"<!-- Excerpts from tc39/ecma262@{REVISION}, spec.html. © 2026 Ecma International. See LICENSE-ECMA. -->"
    return "\n".join((notice, paragraph(text, "𝔽"), paragraph(text, "number-value-for"),
                      clauses(text, {SECTION: None})[SECTION], ""))


def pinned():
    data = SNAPSHOT.read_bytes()
    require(hashlib.sha256(data).hexdigest() == PIN, "changed Number::toString excerpt, check against --source")
    return data.decode()


def rounding(text):
    # The draft uses curly quotes and rewrites the description of the same set.
    link = paragraph(text, "𝔽").replace("“", '"').replace("”", '"')
    rule = paragraph(text, "number-value-for").replace(
        "the set consisting of the union of all finite Numbers except *-0*<sub>𝔽</sub> with two additional values",
        "the set of all finite values of the Number type, with *-0*<sub>𝔽</sub> removed and with two additional values added to it")
    return link, rule


def prefix(text):
    # A later informative note has an <emu-alg replaces-step=...> of its own.
    section = clauses(text, {SECTION: None})[SECTION]
    header, tag, rest = section.partition("<emu-alg>")
    require(tag and "<emu-alg" not in header and section.count(tag) == 1, "expected one Number::toString algorithm")
    code, end, _ = rest.partition("</emu-alg>")
    require(end and "<emu-alg" not in code, "unterminated Number::toString")
    lines = dedent(code).strip("\n").splitlines()
    require(len(lines) > 10 and lines[10].startswith("  1. "), "unexpected end of fixed-format return")
    return header, lines[:10]


@dataclass(frozen=True)
class Rule:
    zero: str
    minimum: int
    alternate: int
    lower: int
    upper: int
    unit: int


def read(text, caller, *, reference=None):
    if reference is None:
        reference = pinned()
    require(rounding(text) == rounding(reference), "changed 𝔽 or Number value for")
    require("IEEE 754-2019 roundTiesToEven" in rounding(text)[1], "expected roundTiesToEven")
    to_string, = read_algorithms(caller, headers={"sec-tostring": HEADERS["sec-tostring"]}, productions={})
    (arg, _), = to_string.parameters
    call = f"1. If {arg} is a Number, return Number::toString({arg}, 10)."
    require(to_string.steps.count(call) == 1, "expected radix ten in ToString")
    header, lines = prefix(text)
    require(header == prefix(reference)[0] and '*"0123456789abcdefghijklmnopqrstuvwxyz"*' in header,
            "changed Number::toString signature or digits")

    def step(i, pattern):
        match = re.fullmatch(pattern, lines[i])
        require(match, f"Number::toString line {i + 1}: {lines[i]!r}")
        return match.groups()

    step(0, re.escape('1. If _x_ is *NaN*, return *"NaN"*.'))
    zero, = step(1, r'1\. If _x_ is either \*\+0\*<sub>𝔽</sub> or \*-0\*<sub>𝔽</sub>, return \*"([0-9])"\*\.')
    step(2, re.escape('1. If _x_ &lt; *-0*<sub>𝔽</sub>, return the string-concatenation of *"-"* and Number::toString(-_x_, _radix_).'))
    step(3, re.escape('1. If _x_ is *+∞*<sub>𝔽</sub>, return *"Infinity"*.'))
    minimum, = step(4, re.escape(f'1. [id="{ANCHOR}"] Let _n_, _k_, and _s_ be integers such that _k_ ≥ ')
                    + r"([1-9][0-9]*), _radix_<sup>_k_ - 1</sup> ≤ _s_ &lt; _radix_<sup>_k_</sup>, "
                    + r"𝔽\(_s_ × _radix_<sup>_n_ - _k_</sup>\) is _x_, and _k_ is as small as possible\."
                    + re.escape(" Note that _k_ is the number of digits in the representation of _s_ using radix _radix_, "
                                "that _s_ is not divisible by _radix_, and that the least significant digit of _s_ is "
                                "not necessarily uniquely determined by these criteria."))
    alternate, lower, upper = step(5, r"1\. If _radix_ ≠ ([0-9]+) or _n_ is in the inclusive interval from "
                                      r"(-[1-9][0-9]*) to ([0-9]+), then")
    step(6, r"  1\. If _n_ ≥ _k_, then")
    step(7, r"    1\. Return the string-concatenation of:")
    step(8, r"      \* the code units of the _k_ digits of the representation of _s_ using radix _radix_")
    unit, = step(9, r"      \* _n_ - _k_ occurrences of the code unit 0x([0-9A-F]{4}) \(DIGIT ZERO\)")
    return Rule(zero, int(minimum), int(alternate), int(lower), int(upper), int(unit, 16))


def compare_candidate(text, *, full=False):
    if full or f'id="{SECTION}"' in text:
        require(read(text, text) == read(pinned(), pinned_snapshot()), "changed Number::toString for index keys")


def generate(rule):
    return f"""// From tc39/ecma262@{REVISION} #{SECTION}.
// © 2026 Ecma International. See LICENSE-ECMA. Regenerate with scripts/ecma-import/index_format.py --write.
// Number::toString for safe nonnegative integer Numbers at radix ten.
// The unrestricted exponent e is n - k, so the decimal point is at k + e.
import self::size_data;
import std::text::decimal;
import std::float::round::core;
import std::num::rat::literals;

namespace DecimalKey {{
    fn code(b: u8) → CodeUnit {{
        Restricted::mk(b.to_nat(), lt_of_lt_of_le(b.to_nat_lt_pow,
            pow_le_pow_r(2, 8, 16, two_positive, by omega)))
    }}

    fn Digits(n, d: ℕ) → Sort {{ {rule.minimum} <= d ∧ 10 ^ (d - 1) <= n ∧ n < 10 ^ d }}

    fn Candidate(x: JSSize, s, k: ℕ, e: ℤ) → Sort {{
        Digits(s, k) ∧ ∃ q: Rat, q ≈ decimal_rat(Decimal::mk(s, e))
            ∧ RoundsTo(binary64, NearestEven, q, x.number())
    }}

    fn Shortest(x: JSSize, s, k: ℕ, e: ℤ) → Sort {{
        Candidate(x, s, k, e) ∧ ∀ m, d: ℕ, ∀ p: ℤ, Candidate(x, m, d, p) → k <= d
    }}

    fn Fixed(k: ℕ, e: ℤ) → Sort {{
        let n := OfNat(k) + e;
        (¬(10 = {rule.alternate}) ∨ (NegSucc({-rule.lower - 1}) <= n ∧ n <= OfNat({rule.upper}))) ∧ OfNat(k) <= n
    }}

    fn padded(s: ℕ, e: ℤ) → List<CodeUnit> {{
        s.decimal().map(code) ++ List::replicate(e.pos_part(), CodeUnit::literal(0x{rule.unit:04X}))
    }}

    fn IsZero(y: JSNumber) → Sort {{ y = JSNumber::zero(false) ∨ y = JSNumber::zero(true) }}

    fn Positive(y: JSNumber) → Sort {{
        ∃ f: Finite(binary64), y = FFin(f) ∧ f.sign = false ∧ 0 < f.mag
    }}

    fn Renders(x: JSSize, units: List<CodeUnit>) → Sort {{
        (IsZero(x.number()) ∧ units = JSString::ascii("{rule.zero}").value)
            ∨ (Positive(x.number()) ∧ ∃ s, k: ℕ, ∃ e: ℤ, Shortest(x, s, k, e) ∧ Fixed(k, e) ∧ units = padded(s, e))
    }}
}}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, help="full spec.html at the pinned release")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    if args.source:
        raw = args.source.read_bytes()
        snapshot, caller = excerpt(raw), raw.decode()
        require(hashlib.sha256(snapshot.encode()).hexdigest() == PIN, "unexpected Number::toString excerpt")
    else:
        snapshot, caller = pinned(), pinned_snapshot()
    code = generate(read(snapshot, caller, reference=snapshot))
    for path, text in ((SNAPSHOT, snapshot), (OUTPUT, code)):
        if args.write:
            path.write_text(text, encoding="utf-8")
        else:
            require(path.read_bytes() == text.encode(), f"{path.name} is stale, review and regenerate with --write")
    print("Number::toString checked through the integer padding return (radix 10, JSSize)")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError) as error:
        sys.exit(str(error))
