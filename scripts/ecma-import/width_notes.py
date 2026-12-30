"""Compile the width notes separately from normative algorithm corrections."""
import hashlib
import re
from textwrap import indent

import fixed_width
from source import DIRECTORY, NUMBER_SIZES, REVISION, clauses
from structured import require

RELEASE = DIRECTORY / "number_width_notes.hthr"
DRAFT = DIRECTORY / "draft_width_note.hthr"
PROPOSAL = DIRECTORY / "proposed-width.html"
HEAD = "e69c413ae279618c85fc6844efb23aa9dc1a9906"  # tc39/ecma262#4058
PROPOSAL_PIN = "b152d07af74c45b04ce0178bea66571a218f284bd4af07f3d95cd49ebad125b3"
SPEC_SHA256 = "a1793ef8f14effaa79e2c59d1733ed1881ef1e17dfcaa4a19fc9552f25e0658d"
SECTIONS = ("sec-toint32", "sec-touint32", "sec-touint16")
ZERO = "*+0*<sub>𝔽</sub>"
RATIONALE = (" (It is to preserve this latter property that *+∞*<sub>𝔽</sub> and *-∞*<sub>𝔽</sub> "
             f"are mapped to {ZERO}.)")
# Keep the structural prose and check the two step references in both readers.
STRUCTURE = {
    "ToUint32": 'Step <emu-xref href="#step-touint32-return"></emu-xref> is the only difference between ToUint32 and ToInt32.',
    "ToUint16": ('The substitution of 2<sup>16</sup> for 2<sup>32</sup> in step '
                 '<emu-xref href="#step-touint16-mod"></emu-xref> is the only difference between ToUint32 and ToUint16.'),
}


def note(section):
    notes = re.findall(r"<emu-note>(.*?)</emu-note>", section, re.S)
    require(len(notes) == 1 and section.count("<emu-note") == 1, "expected one width note")
    return " ".join(notes[0].split())


def compose(left, right):
    outer, inner = NUMBER_SIZES[left], NUMBER_SIZES[right]
    sign = str("Uint" not in left).lower()
    other = str("Uint" not in right).lower()
    return f"""theorem {outer}_after_{inner}<S>(vm: Calls<S>, sym: ℕ, p: NumericText::Policy, a: Value, s: S):
    vm.{inner}(sym, p, a).bind(λ n => vm.{outer}(sym, p, Number(n))).run(s) =
    vm.{outer}(sym, p, a).run(s)
{{
    vm.cast_twice(sym, p, {sign}, {other}, 32, 32, a, s)
}}"""


def claims(section):
    body = note(section)
    heading = re.match(r"<p>Given the above definition of (To(?:U|I)\w+):</p> <ul> ", body)
    require(heading and heading[1] in NUMBER_SIZES, "unknown operation in the width note")
    name = heading[1]
    require(f"{name} (" in section.split("</h1>")[0], "note attached to the wrong operation")
    items = re.findall(r"<li> (.*?) </li>", body)
    require(body == heading[0] + " ".join(f"<li> {item} </li>" for item in items) + " </ul>", "unexpected width claim")
    if name in STRUCTURE:
        require(items and items.pop(0) == STRUCTURE[name], "changed structural comparison")
    if name.endswith("32"):
        require(len(items) == 3, "expected idempotence, composition and zero claims")
        idem, mixed, zero = items
        require(idem == f"The {name} abstract operation is idempotent: if applied to a result that it produced, "
                "the second application leaves that value unchanged.", "changed idempotence claim")
        yield compose(name, name)
        match = re.fullmatch(rf"{name}\((To(?:Int|Uint)32)\(_x_\)\) is the same value as {name}\(_x_\) "
                             + re.escape("for all values of _x_." + RATIONALE), mixed)
        require(match and match[1] != name, "expected composition with the opposite signedness")
        yield compose(name, match[1])
    else:
        require(len(items) == 1, "expected a zero claim")
        zero, = items
    require(zero == f"{name} maps *-0*<sub>𝔽</sub> to {ZERO}.", "changed signed zero claim")
    method = NUMBER_SIZES[name]
    yield f"""theorem {method}_negative_zero: JSNumber::zero(true).{method}() = JSNumber::zero(false) {{ Refl() }}"""


def released(text):
    sections = clauses(text, SECTIONS)
    results = [item for key in SECTIONS for item in claims(sections[key])]
    code = "\n\n".join(results)
    return f"""// Informative notes in tc39/ecma262@{REVISION}, spec.html.
// © 2026 Ecma International. See LICENSE-ECMA. Regenerate with scripts/ecma-import/translate.py --write.
import self::number_cast_laws;

namespace WordNotes {{
{indent(code, "    ")}
}}
"""


def excerpt(raw):
    require(hashlib.sha256(raw).hexdigest() == SPEC_SHA256, f"expected the proposal at {HEAD}")
    part = clauses(raw.decode("utf-8"), fixed_width.HELPER)[fixed_width.FIXED]
    return f"<!-- Excerpt from tc39/ecma262@{HEAD}, spec.html. © 2026 Ecma International. See LICENSE-ECMA. -->\n{part}\n"


def domain(section):
    body = note(section)
    quantifier = re.match(r"<p>ToFixedSizeInteger is idempotent: for any (valid _int_|ECMAScript language value _x_), ", body)
    require(quantifier, "unrecognized domain in the ToFixedSizeInteger note")
    value = quantifier[1].split()[-1]

    def call(arg, sign="_signed_", width="_bitWidth_"):
        return f"ToFixedSizeInteger({arg}, {sign}, {width})"

    sample = call(call(value, "~signed~", "32"), "~unsigned~", "32")
    require(body == quantifier[0] + f"{call(call(value))} is the same as {call(value)}. "
            "In fact, because +∞ and -∞ are mapped to 0, this invariant even survives inversion of _signed_ "
            f'(e.g., {sample} is the same as {call(value, "~unsigned~", "32")}).</p>',
            "changed composition or infinity claim")
    return "Value" if value == "_x_" else "IntegerOrInfinity"


def proposed(draft, proposal, revision):
    require(hashlib.sha256(proposal.encode("utf-8")).hexdigest() == PROPOSAL_PIN, "changed width proposal excerpt")
    before, after = (clauses(text, fixed_width.HELPER)[fixed_width.FIXED] for text in (draft, proposal))
    require(domain(before) == "Value" and domain(after) == "IntegerOrInfinity", "expected the input-domain correction")
    prefix, old = before.split("<emu-note>")
    start, new = after.split("<emu-note>")
    require(prefix == start and old.partition("</emu-note>")[2] == new.partition("</emu-note>")[2],
            "expected an unchanged signature and algorithm around the edited note")
    return f"""// Informative note in tc39/ecma262@{revision}, spec.html.
// Domain corrected by tc39/ecma262#4058 at {HEAD}.
// © 2026 Ecma International. See LICENSE-ECMA. Regenerate with scripts/ecma-import/draft.py --write.
import self::draft_number_laws;

namespace WidthNote {{
    // The proposal quantifies over valid inputs. The width is Succ(k).
    theorem idempotent(value: IntegerOrInfinity, sign: Bool, k: ℕ):
        Draft::to_fixed_size_integer(Integral(Draft::to_fixed_size_integer(value, sign, k)), sign, k) =
        Draft::to_fixed_size_integer(value, sign, k)
    {{
        Draft::fixed_twice(sign, sign, k, value)
    }}

    theorem inverted(value: IntegerOrInfinity):
        Draft::to_fixed_size_integer(Integral(Draft::to_fixed_size_integer(value, true, 31)), false, 31) =
        Draft::to_fixed_size_integer(value, false, 31)
    {{
        Draft::fixed_twice(false, true, 31, value)
    }}

    // To state the claim for all language values, convert first.
    theorem language_value<S>(vm: Calls<S>, sym: ℕ, p: NumericText::Policy, a: Value, inner, outer: Bool, k: ℕ, s: S):
        Draft::from_value(vm, sym, p, a, inner, k).map(λ i =>
            Draft::to_fixed_size_integer(Integral(i), outer, k)).run(s) =
        Draft::from_value(vm, sym, p, a, outer, k).run(s)
    {{
        Draft::from_value_twice(vm, sym, p, a, outer, inner, k, s)
    }}
}}
"""
