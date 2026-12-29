"""Compile the numeric value rules on the records produced by the scanner."""
from collections import Counter
import json
import re
from textwrap import dedent

from source import DIRECTORY, REVISION

VALUES = DIRECTORY / "numeric_value.hthr"
VALUE = "sec-runtime-semantics-stringnumericvalue"
ROUND = "sec-roundmvresult"
INTEGER = "sec-runtime-semantics-mv-for-stringintegerliteral"
ZERO = "*+0*<sub>𝔽</sub>"
INF = "*+∞*<sub>𝔽</sub>"


def section(text, name):
    tag = rf'<emu-clause (?:oldids="[^"]+" )?id="{name}"[^>]*>'
    matches = list(re.finditer(tag + r"(.*?)</emu-clause>", text, re.S))
    if len(matches) != 1 or "<emu-clause " in matches[0][1]:
        raise ValueError(f"expected one leaf #{name}")
    return matches[0]


def lines(text):
    return dedent(text).strip("\n").splitlines()


def one(text, tag):
    found = re.findall(rf"<{tag}>(.*?)</{tag}>", text, re.S)
    if len(found) != 1:
        raise ValueError(f"expected one {tag}")
    return " ".join(found[0].split())


def capture(text):
    clause = section(text, VALUE)
    if one(clause[1], "h1") != "Runtime Semantics: StringNumericValue ( ): a Number":
        raise ValueError("unexpected StringNumericValue signature")
    rules = []
    for m in re.finditer(r"<emu-grammar>([^<]+)</emu-grammar>\s*<emu-alg>(.*?)</emu-alg>", clause[1], re.S):
        rules.append({"target": m[1], "line": text.count("\n", 0, clause.start(1) + m.start()) + 1,
                      "steps": lines(m[2])})
    if len(rules) != clause[1].count("<emu-alg") or len(rules) != clause[1].count("<emu-grammar"):
        raise ValueError("unpaired StringNumericValue production or body")
    mv = {}
    for i, line in enumerate(text.splitlines(), 1):
        if re.match(r" *The MV of <emu-grammar>(?:StringIntegerLiteral|SignedInteger|ExponentPart) ", line):
            mv[str(i)] = line.strip()
    if section(text, INTEGER)[1].count("<li>") != 2:
        raise ValueError("unexpected StringIntegerLiteral MV")
    result = section(text, ROUND)
    body = re.findall(r"<emu-alg>(.*?)</emu-alg>", result[1], re.S)
    if len(body) != 1:
        raise ValueError("expected one RoundMVResult body")
    rounding = {"line": text.count("\n", 0, result.start()) + 1, "header": one(result[1], "h1"),
                "description": one(result[1], "dd"), "steps": lines(body[0])}
    return {"MV": mv, "StringNumericValue": rules, "RoundMVResult": rounding}


def precision(rounding):
    if (rounding["header"] != "RoundMVResult ( _n_: a mathematical value, ): a Number" or
            rounding["description"] != (
                "It converts _n_ to a Number in an implementation-defined manner. "
                "For the purposes of this abstract operation, a digit is significant if it is not zero or "
                "there is a non-zero digit to its left and there is a non-zero digit to its right. "
                'For the purposes of this abstract operation, "the mathematical value denoted by" a '
                'representation of a mathematical value is the inverse of "the decimal representation of" '
                "a mathematical value.")):
        raise ValueError("unexpected RoundMVResult signature or significant digit definition")
    steps = rounding["steps"]
    if len(steps) != 5:
        raise ValueError("expected five RoundMVResult steps")
    first = re.fullmatch(r"1\. If the decimal representation of _n_ has ([1-9][0-9]*) or fewer significant digits, "
                         r"return 𝔽\(_n_\)\.", steps[0])
    if not first:
        raise ValueError("unrecognized RoundMVResult precision test")
    count = int(first[1])
    suffix = "th" if 10 < count % 100 < 14 else {1: "st", 2: "nd", 3: "rd"}.get(count % 10, "th")
    ordinal = str(count) + suffix
    common = ("be the mathematical value denoted by the result of replacing each significant digit in the "
              f"decimal representation of _n_ after the {ordinal} with a 0 digit")
    if steps[1:] != [f"1. Let _option1_ {common}.",
                     f"1. Let _option2_ {common} and then incrementing it at the {ordinal} position "
                     "(with carrying as necessary).",
                     "1. Let _chosen_ be an implementation-defined choice of either _option1_ or _option2_.",
                     "1. Return 𝔽(_chosen_)."]:
        raise ValueError("inconsistent precision, choice or carry in RoundMVResult")
    return count


def integer_values(mv):
    expect = {
        "StringIntegerLiteral ::: StrWhiteSpace?": "0",
        "StringIntegerLiteral ::: StrWhiteSpace? StrIntegerLiteral StrWhiteSpace?": "the MV of |StrIntegerLiteral|",
        "SignedInteger :: `-` DecimalDigits": "the negative of the MV of |DecimalDigits|",
        "ExponentPart :: ExponentIndicator SignedInteger": "the MV of |SignedInteger|",
    }
    if Counter(mv.values()) != Counter(f"The MV of <emu-grammar>{k}</emu-grammar> is {v}." for k, v in expect.items()):
        raise ValueError("changed MV of an integer or exponent")


# Recognize the value action of each production. The scanner already
# joined the two digit lists and retained the length of the fraction.
# Only these formulas authorize the fused exponent e - n.
EXPONENT = "1. If |ExponentPart| is present, let _e_ be the MV of |ExponentPart|; else let _e_ be 0."
E = "10<sup>_e_</sup>"
FORMS = {
    "StringNumericLiteral ::: StrWhiteSpace?": [f"1. Return {ZERO}."],
    "StringNumericLiteral ::: StrWhiteSpace? StrNumericLiteral StrWhiteSpace?":
        ["1. Return the StringNumericValue of |StrNumericLiteral|."],
    "StrNumericLiteral ::: NonDecimalIntegerLiteral": ["1. Return 𝔽(MV of |NonDecimalIntegerLiteral|)."],
    "StrDecimalLiteral ::: `-` StrUnsignedDecimalLiteral": [
        "1. Let _a_ be the StringNumericValue of |StrUnsignedDecimalLiteral|.",
        f"1. If _a_ is {ZERO}, return *-0*<sub>𝔽</sub>.",
        "1. Return -_a_.",
    ],
    "StrUnsignedDecimalLiteral ::: `Infinity`": [f"1. Return {INF}."],
    "StrUnsignedDecimalLiteral ::: DecimalDigits `.` DecimalDigits? ExponentPart?": [
        "1. Let _a_ be the MV of the first |DecimalDigits|.",
        "1. If the second |DecimalDigits| is present, then",
        "  1. Let _b_ be the MV of the second |DecimalDigits|.",
        "  1. Let _n_ be the number of code points in the second |DecimalDigits|.",
        "1. Else,",
        "  1. Let _b_ be 0.",
        "  1. Let _n_ be 0.",
        EXPONENT,
        f"1. Return RoundMVResult((_a_ + (_b_ × 10<sup>-_n_</sup>)) × {E}).",
    ],
    "StrUnsignedDecimalLiteral ::: `.` DecimalDigits ExponentPart?": [
        "1. Let _b_ be the MV of |DecimalDigits|.",
        EXPONENT,
        "1. Let _n_ be the number of code points in |DecimalDigits|.",
        "1. Return RoundMVResult(_b_ × 10<sup>_e_ - _n_</sup>).",
    ],
    "StrUnsignedDecimalLiteral ::: DecimalDigits ExponentPart?": [
        "1. Let _a_ be the MV of |DecimalDigits|.",
        EXPONENT,
        f"1. Return RoundMVResult(_a_ × {E}).",
    ],
}
CHAIN = {"StrDecimalLiteral ::: StrUnsignedDecimalLiteral",
         "StrDecimalLiteral ::: `+` StrUnsignedDecimalLiteral", "StrNumericLiteral ::: StrDecimalLiteral"}


def plans(data):
    rules = data["semantics"]["StringNumericValue"]
    found = {rule["target"]: rule for rule in rules}
    if len(found) != len(rules) or found.keys() != FORMS.keys():
        raise ValueError("missing, duplicate or unrecognized StringNumericValue rule")
    result = {}
    chains = set(CHAIN)
    for name in sorted({target.split()[0] for target in FORMS}):
        for i, alt in enumerate(data["productions"][name]["alternatives"]):
            target = name + " ::: " + alt.replace("[~Sep]", "")
            if target in chains:
                chains.remove(target)
                continue
            rule = found.pop(target, None)
            if not rule or rule["steps"] != FORMS[target]:
                raise ValueError(f"unsupported StringNumericValue action for {target}")
            # Each optional symbol contributes an independent presence bit.
            for j in range(2 ** alt.count("?")):
                result[name, i, j] = rule
    if found or chains:
        raise ValueError("StringNumericValue rule without a grammar target")
    return result


def generate(data):
    spec = data["semantics"]
    integer_values(spec["MV"])
    plans(data)
    limit = precision(spec["RoundMVResult"])
    line = spec["RoundMVResult"]["line"]
    refs = "\n".join(f'    // L{rule["line"]} {rule["target"]}' for rule in spec["StringNumericValue"])
    return f"""// Value rules from tc39/ecma262@{REVISION}, spec.html.
// © 2026 Ecma International. See LICENSE-ECMA. Regenerate with scripts/ecma-import/numeric_grammar.py --write.
import self::rounding;

namespace NumericText {{
    // ECMA-262 #{ROUND} L{line}, specialized to the unsigned decimal input from StringNumericValue.
    fn precision → ℕ {{ {limit} }}

    fn round_mv_result(policy: Policy, c: Coefficient) → JSNumber {{
        if c.digits.len() <= precision {{
            return binary(decimal(c));
        }}
        let option1 := discard(c, c.digits.len() - precision);
        let option2 := increment(option1);
        let chosen := match policy(c) {{
            Truncate => option1,
            Increment => option2,
        }};
        binary(chosen)
    }}

    // ECMA-262 #{VALUE}
{refs}
    fn unsigned_value(policy: Policy, p: Prefix) → JSNumber {{
        if p.infinite {{
            return Inf(false, ());
        }}
        if p.radix == 10 {{
            return round_mv_result(policy, normalize(p.digits, scale(p)));
        }}
        round_hex(binary64(), NearestEven, magnitude(p.radix, p.digits), OfNat(0))
    }}

    fn string_numeric_value(policy: Policy, p: Prefix) → JSNumber {{
        let a := unsigned_value(policy, p);
        if p.negative {{ Float::neg(binary64(), a) }} else {{ a }}
    }}
}}
"""
