#!/usr/bin/env python3
"""Compare the draft's Date hint validation with the released built-in."""
import argparse
import hashlib
from pathlib import Path
import re
import sys
from textwrap import indent

from conversions import HINTS, date_receiver, string_literal
from references import Reader
from source import (DATE, DIRECTORY, HEADERS, PARAMETER, Correction, clauses, correct, read_algorithms)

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
CORRECTIONS: tuple[Correction, ...] = ()


def extract(raw):
    if hashlib.sha256(raw).hexdigest() != SPEC_SHA256:
        raise ValueError(f"expected unmodified spec.html at tc39/ecma262@{REVISION}")
    parts = clauses(raw.decode("utf-8"), SELECTED)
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
    parser.add_argument("--write", action="store_true", help="regenerate the model instead of comparing files")
    args = parser.parse_args()
    snapshot = extract(args.source.read_bytes()) if args.source else SNAPSHOT.read_text(encoding="utf-8")
    files = {SNAPSHOT: snapshot, OUTPUT: generate(snapshot)}
    for path, text in files.items():
        if args.write:
            path.write_text(text, encoding="utf-8")
        elif path.read_bytes() != text.encode("utf-8"):
            raise ValueError(f"{path.name} is stale, review and regenerate with --write")
    print(f"Draft {REVISION[:12]}: ValidateStringOption and Date.prototype[Symbol.toPrimitive]")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError) as error:
        sys.exit(str(error))
