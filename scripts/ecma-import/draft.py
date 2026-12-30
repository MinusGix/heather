#!/usr/bin/env python3
"""Compare draft helper calls in Date, String, Array, Number and BigInt with the released built-ins."""
import argparse
import hashlib
from pathlib import Path
import re
import sys
from textwrap import indent

import index_model
import size_model
import fixed_width
import radix_draft
from source import truncation
import width_notes
import bitwise_model
from conversions import HINTS, date_receiver, string_literal
from references import Reader
from source import (ARRAY_AT, ARRAY_LENGTH, TO_LENGTH, DATE, DIRECTORY, HEADERS, PARAMETER, POSITION_RESULT, Correction, clauses, correct, read_algorithms)

REVISION = "db75a09a00ea648ad4e66657162e7b43f21922f8"  # tc39/ecma262
SPEC_SHA256 = "9925e40127b2ae878aae12cc4101a2b4b75f730c18fa5d342c1269fc7956ad16"
SNAPSHOT_SHA256 = "0be8222b8999e134ff7c23cd27d86ff10805858f2e7bc0121bfb656d89c2a5b0"
SNAPSHOT = DIRECTORY / "draft.html"
OUTPUT = DIRECTORY / "draft.hthr"
VALIDATE = "sec-validatestringoption"
HELPER = {
    VALIDATE: ("ValidateStringOption ( _value_: an ECMAScript language value, _typeMismatchHandling_: ~coerce~ or "
               "~reject~, _allowedValues_: ~any~ or a List of Strings, _defaultValue_: a String, *undefined*, "
               "or ~required~, ): either a normal completion containing either a String or *undefined*, or a "
               "throw completion"),
}
SELECTED = {**HELPER, DATE: HEADERS[DATE]}
AT = "sec-string.prototype.at"
ABSOLUTE = "sec-toabsoluteindex"
INDEX_HELPER = {ABSOLUTE: ("ToAbsoluteIndex ( _value_: an ECMAScript language value, "
                           f"_length_: a non-negative integer, {POSITION_RESULT}")}
INDICES = {**INDEX_HELPER, AT: HEADERS[AT]}
SIZES = {name: HEADERS[name] for name in (TO_LENGTH, ARRAY_LENGTH, ARRAY_AT)}
INDEX_PIN = "d794f1a5de0f5073dae288a92a7fe43e518085f12ae0097e27f265c6270d07bd"
INDEX_SNAPSHOT = DIRECTORY / "draft-index.html"
INDEX_OUTPUT = DIRECTORY / "draft_index.hthr"
CORRECTIONS: tuple[Correction, ...] = ()


def extract(raw, selected=SELECTED):
    if hashlib.sha256(raw).hexdigest() != SPEC_SHA256:
        raise ValueError(f"expected unmodified spec.html at tc39/ecma262@{REVISION}")
    parts = clauses(raw.decode("utf-8"), selected)
    notice = f"<!-- Excerpts from tc39/ecma262@{REVISION}, spec.html. © 2026 Ecma International. See LICENSE-ECMA. -->"
    return notice + "\n" + "\n\n".join(parts.values()) + "\n"


def exception(reader, condition, depth=0):
    name, = reader.match(re.escape(condition) + r", throw a \*(TypeError|RangeError)\* exception\.", depth)
    return name


TYPES = """inductive StringDefault {
    Required,
    Fallback(value: Option<JSString>),
}

inductive Mismatch {
    Reject,
    Coerce,
}

fn includes(choices: List<JSString>, text: JSString) → Bool { choices.any(λ s => Str(text) == Str(s)) }"""


def validate(rule, prefix):
    """Split off the continuation of ToString. Both modes and all three
    kinds of default remain visible even though Date uses only one pair.
    """
    r = Reader(rule)
    value, handling = r.names["_value_"], r.names["_typeMismatchHandling_"]
    allowed, default = r.names["_allowedValues_"], r.names["_defaultValue_"]
    r.expect(f"If {value} is *undefined*, then")
    missing = exception(r, f"If {default} is ~required~", 1)
    r.expect(f"Return {default}.", 1)
    mismatch = exception(r, f"If {handling} is ~reject~ and {value} is not a String")
    r.expect(f"Set {value} to ? ToString({value}).")
    r.expect(f"If {allowed} is not ~any~ and {allowed} does not contain {value}, then")
    rejected = exception(r, f"If {handling} is ~reject~", 1)
    coerced = exception(r, "Else", 1)
    r.expect(f"Return {value}.")
    r.finish()
    return f"""fn {prefix}finish<S>(
    vm: Calls<S>,
    reject: Bool,
    allowed: Option<List<JSString>>,
    text: JSString,
) → Eval<S, Option<JSString>> {{
    let ok := match allowed {{
        None => true,
        Some(choices) => includes(choices, text),
    }};
    if ! ok {{
        vm.ops.error(if reject {{ {rejected} }} else {{ {coerced} }})
    }} else {{
        Eval::pure(Some(text))
    }}
}}

fn {prefix}validate_string_option<S>(
    vm: Calls<S>,
    symbol: ℕ,
    digits: DecimalFormat,
    input: Value,
    handling: Mismatch,
    allowed: Option<List<JSString>>,
    fallback: StringDefault,
) → Eval<S, Option<JSString>> {{
    if input == Undefined {{
        return match fallback {{
            Required => vm.ops.error({missing}),
            Fallback(value) => Eval::pure(value),
        }};
    }}
    let reject := match handling {{
        Reject => true,
        Coerce => false,
    }};
    let string := match input {{
        Str(_) => true,
        _ => false,
    }};
    if reject && ! string {{
        return vm.ops.error({mismatch});
    }}
    let text <- vm.to_string(symbol, digits, input);
    {prefix}finish(vm, reject, allowed, text)
}}"""


def date(rule, prefix):
    r = Reader(rule)
    obj, hint = date_receiver(r)
    mode, options = r.match(f"Set {hint} to " + r"\? ValidateStringOption\(" + hint
                            + r", ~(reject|coerce)~, « (.+) », ~required~\)\.")
    choices = ", ".join(map(string_literal, options.split(", ")))
    test, first, left, right = r.match(f"If {hint} is (.+), let (" + PARAMETER.pattern
                                       + r") be (~string~|~number~)\. Otherwise, let \2 be (~string~|~number~)\.")
    if first in r.bound:
        raise ValueError(f"duplicate hint binding {first}")
    r.expect(f"Return ? OrdinaryToPrimitive({obj}, {first}).")
    r.finish()
    return f"""fn {prefix}date_hints → List<JSString> {{
    [{choices}]
}}

fn {prefix}date_to_primitive<S>(
    vm: Calls<S>,
    symbol: ℕ,
    digits: DecimalFormat,
    receiver, hint: Value,
) → Eval<S, Primitive> {{
    match receiver {{
        Object(obj) => {{
            let checked <- {prefix}validate_string_option(vm, symbol, digits, hint, {mode.title()}, Some({prefix}date_hints), Required);
            let first := if checked == Some({string_literal(test)}) {{ {HINTS[left]} }} else {{ {HINTS[right]} }};
            vm.ordinary_to_primitive(obj, first)
        }},
        _ => vm.ops.error(TypeError),
    }}
}}"""


def generate(snapshot):
    if hashlib.sha256(snapshot.encode("utf-8")).hexdigest() != SNAPSHOT_SHA256:
        raise ValueError("changed draft excerpt, check the full draft with --source")
    helper, method = correct(read_algorithms(snapshot, headers=SELECTED, productions={}), CORRECTIONS)
    code = "\n\n".join([TYPES, validate(helper, ""), date(method, "")])
    return f"""// Translated from tc39/ecma262@{REVISION}, spec.html.
// © 2026 Ecma International. See LICENSE-ECMA. Regenerate with scripts/ecma-import/draft.py --write.
import self::conversions;

namespace Draft {{
{indent(code, "    ")}
}}
"""


def indices(snapshot):
    if hashlib.sha256(snapshot.encode("utf-8")).hexdigest() != INDEX_PIN:
        raise ValueError("changed draft index excerpt, check the full draft with --source")
    helper, method = read_algorithms(snapshot, headers=INDICES, productions={})
    sizes = read_algorithms(snapshot, headers=SIZES, productions={})
    return f"""// Translated from tc39/ecma262@{REVISION}, spec.html.
// © 2026 Ecma International. See LICENSE-ECMA. Regenerate with scripts/ecma-import/draft.py --write.
import self::size_data;

namespace Draft {{
{indent(index_model.absolute(helper, method), "    ")}

{indent(size_model.draft_code(sizes), "    ")}
}}
"""


def compare_index(helper, method):
    proof = """theorem candidate_absolute_agrees<S>: candidate_to_absolute_index<S> = to_absolute_index<S> { Refl() }

theorem candidate_at_agrees<S>(vm: Calls<S>, symbol: ℕ, digits: DecimalFormat, policy: NumericText::Policy,
    receiver, index: Value, st: S):
    candidate_string_at(vm, symbol, digits, policy, receiver, index).run(st) =
    vm.string_at(symbol, digits, policy, receiver, index).run(st)
{
    at_agrees(vm, symbol, digits, policy, receiver, index, st)
}"""
    code = index_model.absolute(helper, method, "candidate_") + "\n\n" + proof
    return "namespace Draft {\n" + indent(code, "    ") + "\n}"


def compare_sizes(rules):
    # These calls refer to the candidate ToAbsoluteIndex definition
    # emitted by compare_index and to the candidate clamp below.
    proof = """theorem candidate_clamp_agrees(p: IntegerOrInfinity): candidate_clamp(p) = p.as_length() {
    clamp_agrees(p)
}

theorem candidate_length_agrees<S>(vm: Calls<S>, symbol: ℕ, policy: NumericText::Policy, x: Value, st: S):
    candidate_to_length(vm, symbol, policy, x).run(st) = Calls::to_length(vm, symbol, policy, x).run(st)
{
    length_agrees(vm, symbol, policy, x, st)
}

theorem candidate_array_length_agrees<S>(vm: Calls<S>, symbol: ℕ, policy: NumericText::Policy, obj: ℕ, st: S):
    candidate_length_of_array_like(vm, symbol, policy, obj).run(st) =
    Calls::length_of_array_like(vm, symbol, policy, obj).run(st)
{
    array_length_agrees(vm, symbol, policy, obj, st)
}

theorem candidate_get_length<S>: candidate_length_of_array_like<S> = length_of_array_like<S> { Refl() }

theorem candidate_array_at_agrees<S>(vm: Calls<S>, symbol: ℕ, digits: DecimalFormat, policy: NumericText::Policy,
    receiver, index: Value, st: S):
    candidate_array_at(vm, symbol, digits, policy, receiver, index).run(st) =
    Calls::array_at(vm, symbol, digits, policy, receiver, index).run(st)
{
    rw(candidate_array_at, candidate_get_length, candidate_absolute_agrees);
    array_at_agrees(vm, symbol, digits, policy, receiver, index, st)
}"""
    code = size_model.draft_code(rules, "candidate_") + "\n\n" + proof
    return "namespace Draft {\n" + indent(code, "    ") + "\n}"


def comparison(helper, method):
    """Compare the entire helper with the draft, and this use with the release.
    Every call in the new method refers to the candidate's own helper.
    """
    proof = """theorem candidate_option_agrees<S>: candidate_validate_string_option<S> = validate_string_option<S> {
    Refl()
}

theorem candidate_date_agrees<S>(vm: Calls<S>, symbol: ℕ, digits: DecimalFormat, receiver, hint: Value, s: S):
    candidate_date_to_primitive(vm, symbol, digits, receiver, hint).run(s) = vm.date_to_primitive(receiver, hint).run(s)
{
    date_agrees(vm, symbol, digits, receiver, hint, s)
}"""
    code = "\n\n".join([validate(helper, "candidate_"), date(method, "candidate_"), proof])
    return "namespace Draft {\n" + indent(code, "    ") + "\n}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, help="full spec.html at the pinned draft revision")
    parser.add_argument("--width-proposal", type=Path, help="spec.html at the pinned revision of TC39 #4058")
    parser.add_argument("--write", action="store_true", help="regenerate the model instead of comparing files")
    args = parser.parse_args()
    if args.source:
        raw = args.source.read_bytes()
        snapshot, index = extract(raw), extract(raw, INDICES | SIZES)
        widths = extract(raw, fixed_width.SELECTED)
        bits = extract(raw, bitwise_model.DRAFT)
        radix = extract(raw, radix_draft.SELECTED) + "\n" + truncation(raw.decode("utf-8")) + "\n"
    else:
        snapshot, index = (path.read_text(encoding="utf-8") for path in (SNAPSHOT, INDEX_SNAPSHOT))
        widths = fixed_width.SNAPSHOT.read_text(encoding="utf-8")
        bits = bitwise_model.SNAPSHOT.read_text(encoding="utf-8")
        radix = radix_draft.SNAPSHOT.read_text(encoding="utf-8")
    proposal = (width_notes.excerpt(args.width_proposal.read_bytes()) if args.width_proposal else
                width_notes.PROPOSAL.read_text(encoding="utf-8"))
    files = {width_notes.PROPOSAL: proposal, width_notes.DRAFT: width_notes.proposed(widths, proposal, REVISION),
             SNAPSHOT: snapshot, OUTPUT: generate(snapshot), INDEX_SNAPSHOT: index, INDEX_OUTPUT: indices(index),
             radix_draft.SNAPSHOT: radix, radix_draft.OUTPUT: radix_draft.generate(radix, REVISION),
             fixed_width.SNAPSHOT: widths, fixed_width.OUTPUT: fixed_width.generate(widths, REVISION),
             bitwise_model.SNAPSHOT: bits, bitwise_model.OUTPUT: bitwise_model.generate(bits, REVISION)}
    for path, text in files.items():
        if args.write:
            path.write_text(text, encoding="utf-8")
        elif path.read_bytes() != text.encode("utf-8"):
            raise ValueError(f"{path.name} is stale, review and regenerate with --write")
    print("ToFixedSizeInteger note: the draft quantifies over language values. "
          "TC39 #4058 restricts the claim to valid inputs. The algorithm is unchanged.")
    print(f"Draft {REVISION[:12]}: ValidateStringOption in Date, clamped ToLength and ToAbsoluteIndex in String and Array, ToFixedSizeInteger for Number and BigInt, SnapToInteger for BigInt formatting and inlined BigIntBitwiseOp")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError) as error:
        sys.exit(str(error))
