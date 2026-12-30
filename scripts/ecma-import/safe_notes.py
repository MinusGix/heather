#!/usr/bin/env python3
"""Translate the rounding claims in three informative notes at two ECMA-262 pins."""
import argparse
from dataclasses import dataclass
import hashlib
from pathlib import Path
import re
import sys

import draft
import source
from size_steps import MAXIMUM
from source import DIRECTORY, clauses
from structured import require

DEFINITION = "sec-number.issafeinteger"
UPPER = "sec-number.max_safe_integer"
LOWER = "sec-number.min_safe_integer"
SECTIONS = (DEFINITION, UPPER, LOWER)
OUTPUT = DIRECTORY / "safe_note.hthr"
RELEASE = DIRECTORY / "safe-integers.html"
DRAFT = DIRECTORY / "draft-safe-integers.html"
PINS = {
    RELEASE: (source.REVISION, source.SPEC_SHA256, "58f9ff36dcb0ac99d6871925bc48e23cdc31068a12dad8f19831ece89a2c2800"),
    DRAFT: (draft.REVISION, draft.SPEC_SHA256, "803984a1f7e4e065ea1f3000e0147155a2f3780bfb8a1d46cbe3a502fd8d08c9"),
}


def snapshot(path, raw=None):
    revision, full, pin = PINS[path]
    if raw is None:
        text = path.read_bytes().decode()
    else:
        require(hashlib.sha256(raw).hexdigest() == full, f"expected spec.html at tc39/ecma262@{revision}")
        notice = f"<!-- Excerpts from tc39/ecma262@{revision}, spec.html. © 2026 Ecma International. See LICENSE-ECMA. -->"
        text = notice + "\n" + "\n\n".join(clauses(raw.decode(), SECTIONS).values()) + "\n"
    require(hashlib.sha256(text.encode()).hexdigest() == pin, f"changed {path.name}, check the full source")
    return text


@dataclass(frozen=True)
class Notes:
    # No bit bound in the definition means the uniqueness criterion.
    magnitude: int | None
    limit: int
    universal: bool


def note(section, name):
    bodies = re.findall(r"<emu-note>\s*<p>(.*?)</p>\s*</emu-note>", section, re.S)
    require(len(bodies) == section.count("<emu-note") == section.count("</emu-note>") == 1,
            f"{name}: expected one plain safe-integer note")
    return " ".join(bodies[0].split())


def definition(section):
    term = '<dfn id="safe-integer">safe integer</dfn>'
    text = note(section, DEFINITION).replace(f"“{term}”", f'"{term}"')
    start = f'An integer _n_ is a "{term}" if and only if '
    require(text.startswith(start), "expected the safe integer definition")
    body = text[len(start):]
    if body == "the Number value for _n_ is not the Number value for any other integer.":
        return None
    match = re.fullmatch(rf"the absolute value of _n_ is at most {MAXIMUM}\. "
                         r"The Number value for a safe integer is not the Number value for any other integer\.", body)
    require(match, "unknown safe integer criterion or guarantee")
    return int(match[1])


def boundary(section, lower):
    name, direction, sign = ("Number.MIN_SAFE_INTEGER", "less", "-") if lower else (
        "Number.MAX_SAFE_INTEGER", "greater", "")
    # Read the actual value of the property. Reject a disagreement between
    # the literal, the expression and the examples before lowering the note.
    leading, trailing = ("-(", ")") if lower else ("", "")
    require(re.findall(r"<h1>(.*?)</h1>", section, re.S) == [name], f"{name}: unexpected heading")
    values = re.findall(r"<p>The value of .*?</p>", section, re.S)
    require(len(values) == 1, f"{name}: expected one property value")
    value = re.fullmatch(re.escape(f"<p>The value of `{name}` is *{sign}") + r"([1-9][0-9]*)"
                         + re.escape(f"*<sub>𝔽</sub> (𝔽({leading}") + MAXIMUM + re.escape(f"{trailing})).</p>"), values[0])
    require(value, f"{name}: unknown property value")
    literal, bits = map(int, value.groups())
    require(bits == 53 and literal == 2**bits - 1, f"{name}: inconsistent binary64 limit")
    text = note(section, name)
    start = ("Due to rounding behaviour necessitated by precision limitations of IEEE 754-2019, "
             "the Number value for ")
    end = ('not <emu-xref href="#safe-integer">safe</emu-xref>, and are not guaranteed to be exactly representable '
           'as Number values or even to be distinguishable from each other. '
           f'For example, both `{sign}{literal + 1}` and `{sign}{literal + 2}` evaluate to the Number value '
           f'*{sign}{literal + 1}*<sub>𝔽</sub>.')
    target = f"integer {direction} than `{name}`"
    phrases = {
        f"every {target} is shared with at least one other integer. Such large-magnitude integers are therefore ": True,
        f"an {target} may be shared with another integer. Such large-magnitude integers are ": False,
    }
    for middle, universal in phrases.items():
        if text == start + middle + end:
            return bits, universal
    raise ValueError(f"{name}: unknown collision claim or example")


def read(text):
    parts = clauses(text, SECTIONS)
    criterion = definition(parts[DEFINITION])
    bits, universal = boundary(parts[UPPER], False)
    require(boundary(parts[LOWER], True) == (bits, universal), "safe integer limits or quantifiers differ")
    require(criterion is None or criterion == bits, "safe integer definition disagrees with the limits")
    return Notes(criterion, bits, universal)


def compare_candidate(text, *, full=False):
    if not full and all(f'id="{name}"' not in text for name in (UPPER, LOWER)):
        # spec.html in this package contains the method but omits the two
        # data properties. Only a full candidate can establish all three.
        if f'id="{DEFINITION}"' in text:
            criterion = definition(clauses(text, (DEFINITION,))[DEFINITION])
            require(criterion in (None, 53), "unreviewed safe integer criterion")
        return None
    notes = read(text)
    for label, path in (("release", RELEASE), ("draft", DRAFT)):
        if notes == read(snapshot(path)):
            return label
    raise ValueError("unreviewed combination of safe integer notes")


def render(notes, name):
    bound = f"2 ^ {notes.limit}"
    criterion = "SafeInteger::Unique(n)" if notes.magnitude is None else f"n.nat_abs() < 2 ^ {notes.magnitude}"
    guarantee = "" if notes.magnitude is None else """
    fn Guarantee → Sort { ∀ n: ℤ, Defined(n) → SafeInteger::Unique(n) }
"""
    # 'May' asserts the possibility of a collision on that side of the
    # range. Each of the two examples is a witness for this reading.
    quantifier, connective = ("∀", "→") if notes.universal else ("∃", "∧")
    guard = f"{quantifier} k: ℕ, {bound} <= k {connective}"
    return f"""namespace SafeNote::{name} {{
    fn Defined(n: ℤ) → Sort {{ {criterion} }}
{guarantee}
    fn Above → Sort {{ {guard} SafeInteger::Shared(OfNat(k)) }}

    fn Below → Sort {{ {guard} SafeInteger::Shared(-OfNat(k)) }}
}}"""


def generate(released, proposed):
    require(released.limit == proposed.limit, "cannot share the examples across different limits")
    edge = f"2 ^ {released.limit}"
    return f"""// Informative notes in {DEFINITION}, {UPPER} and {LOWER}.
// tc39/ecma262@{source.REVISION} and @{draft.REVISION}.
// © 2026 Ecma International. See LICENSE-ECMA. Regenerate with scripts/ecma-import/safe_notes.py --write.
import self::all_integers;

{render(released, "Release")}

{render(proposed, "Draft")}

namespace SafeNote {{
    // Both integers round to the Number with mathematical value x.
    fn Example(x, y: ℤ) → Sort {{
        ∃ f: Finite(binary64), fval(binary64, f) ≈ Rat::of_int(x)
            ∧ SafeInteger::NumberFor(x, FFin(f))
            ∧ SafeInteger::NumberFor(y, FFin(f))
    }}

    fn Examples → Sort {{
        Example(OfNat({edge}), OfNat(Succ({edge})))
            ∧ Example(-OfNat({edge}), -OfNat(Succ({edge})))
    }}
}}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, help="full spec.html at the release pin")
    parser.add_argument("--draft", type=Path, help="full spec.html at the draft pin")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    old = snapshot(RELEASE, args.source.read_bytes() if args.source else None)
    new = snapshot(DRAFT, args.draft.read_bytes() if args.draft else None)
    main_excerpt = clauses(source.pinned_snapshot(), (DEFINITION,))
    require(clauses(old, (DEFINITION,)) == main_excerpt, "Number.isSafeInteger excerpts differ")
    code = generate(read(old), read(new))
    for path, text in ((RELEASE, old), (DRAFT, new), (OUTPUT, code)):
        if args.write:
            path.write_text(text, encoding="utf-8")
        else:
            require(path.read_bytes() == text.encode(), f"{path.name} is stale, review and regenerate with --write")
    print("Safe integer notes checked at the release and draft pins. Check note_laws.hthr for their truth values.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError) as error:
        sys.exit(str(error))
