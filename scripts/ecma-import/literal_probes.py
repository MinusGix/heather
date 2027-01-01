"""Small certificates for expensive string-literal reductions.

Heather checks the token parse and every proposed digit, bound and value.
The engine answers do not guide construction of the certificates.
"""
import re

from literal_cases import Nested, quote
from probe_results import Probe, bit


def glyph(d):
    if d.isdigit():
        return "D" + d
    return ("Upper" if d.isupper() else "Lower") + d.upper()


def digits(ds):
    result = f"DigitValue::Digits::One({glyph(ds[0])})"
    for d in ds[1:]:
        result = f"Next({result}, {glyph(d)})"
    return result


def brace(strict, text, ds):
    q = "Single" if text[0] == "'" else "Double"
    args = f"{strict}, {quote(text)}, {q}"
    n = int(ds, 16)
    if n < 65536:
        return f"small_brace({args}, {digits(ds)}, by decide, by decide, {n}, by omega, Refl(), Refl())"
    if n > 0x10ffff:
        return "Refl()"
    a, b = divmod(n - 0x10000, 1024)
    r = int(ds[:-2], 16) % 4
    return (f"wide_brace({args}, {digits(ds[:-2])}, {glyph(ds[-2])}, {glyph(ds[-1])}, by decide, by decide, "
            f"{a}, {b}, {r}, {0xd800 + a}, {0xdc00 + b}, Refl(), Refl(), by decide, Refl(), Refl(), Refl())")


def fixed(ds, constructor="DigitValue::unit"):
    return constructor + "(" + ", ".join(map(glyph, ds)) + ")"


PAIR = re.compile(r"""(['"])\\u([0-9a-fA-F]{4})(?:\\\n)?\\u([0-9a-fA-F]{4})\1""")
LINES = {"\n": "LF", "\r": "CR", "\r\n": "CRLF", "\u2028": "LS", "\u2029": "PS"}


def prelude(rows):
    seen = set()
    for case in rows:
        if case.kind == "observe" and (pair := PAIR.fullmatch(case.left)):
            for ds in pair.group(2, 3):
                if ds not in seen:
                    yield f"    theorem digits_{ds}: {fixed(ds)}.value = {int(ds, 16)} {{ Refl() }}"
                    seen.add(ds)


def proof(case):
    strict = bit(case.strict)
    text = case.left
    if case.kind == "raw":
        return f"verbatim({strict}, _, by decide)"
    if isinstance(text, Nested):
        ds = text.outer.removeprefix("\"'\\u").removesuffix("'\"")
        x, part = fixed(ds), fixed(ds, "Fixed")
        read = f"quoted({strict}, {quote(text.outer)}, {part}, {x}, Refl(), Refl())"
        return f"nested_single({strict}, {quote(text.outer)}, {quote(case.right)}, {x}, {read}, Refl(), by decide)"
    if case.kind == "observe":
        match = re.fullmatch(r"""(['"])\\u\{([0-9a-fA-F]+)\}\1""", text)
        if match:
            return brace(strict, text, match[2])
        if text[1:3] == "a\\" and text[-2] == "b" and text[3:-2] in LINES:
            q = "Single" if text[0] == "'" else "Double"
            return (f"continuation({strict}, {quote(text)}, {q}, {LINES[text[3:-2]]}, "
                    "StringLiteral::unit(97, by decide), StringLiteral::unit(98, by decide), Refl())")
        pair = PAIR.fullmatch(text)
        if pair:
            _, a, b = pair.groups()
            return (f"two({strict}, {quote(text)}, {fixed(a)}, {fixed(b)}, {int(a, 16)}, {int(b, 16)}, "
                    f"Refl(), digits_{a}, digits_{b})")
    return "Refl()"


def certificate(case):
    return [f"    {{ {proof(case)} }}"]


PROBE = Probe("literal_observations", "literal", "literal_certificates", "LiteralProbe", prelude=prelude,
              certificate=certificate)
