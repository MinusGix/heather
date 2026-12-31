"""Mathematical values shared by numeric strings and source text.

Read the separator-enabled alternatives too. The identifier grammar
selects HexDigits[~Sep], so the alternative with '_' must be unavailable.
"""
from dataclasses import dataclass
from html import unescape
import re

import syntax_grammar

NUMERIC = "sec-static-semantics-mv"
STRINGS = "sec-string-literals-static-semantics-mv"
KINDS = ("Binary", "Octal", "Decimal", "Hex")
GLYPHS = "0123456789abcdefABCDEF"
ALPHABETS = dict(zip(KINDS, (GLYPHS[:2], GLYPHS[:8], GLYPHS[:10], GLYPHS), strict=True))
SHAPES = {
    "NumericLiteralSeparator": ("`_`",),
    "HexEscapeSequence": ("`x` HexDigit HexDigit",),
    **{k + "Digit": (" ".join(f"`{c}`" for c in letters),) for k, letters in ALPHABETS.items()},
    **{k + "Digits": (k + "Digit", f"{k}Digits[?Sep] {k}Digit",
                       f"[+Sep] {k}Digits[+Sep] NumericLiteralSeparator {k}Digit") for k in KINDS},
}


def definition(node):
    if node.endswith("Digits"):
        return node + "[Sep] ::"
    if node.endswith("Digit"):
        return node + " :: one of"
    return node + " ::"


def validate(grammar):
    syntax_grammar.definitions(enumerate(grammar.splitlines(), 1), SHAPES, definition)


def digit_values(lines):
    """Derive the value and radix from the MV clauses, including upper-case hex."""
    values = {k + "Digit": {} for k in KINDS}
    bases, separated = {}, {}
    for number, line in lines.items():
        factor = re.fullmatch(r"The MV of <emu-grammar>((?:Binary|Octal|Decimal|Hex)Digit)s :: \1s "
                              r"(NumericLiteralSeparator )?\1</emu-grammar> is \(the MV of \|\1s\| × "
                              r"([0-9]+)\) (?:plus|\+) the MV of \|\1\|\.", line)
        if factor:
            name, separator, radix = factor.groups()
            table = separated if separator else bases
            if name in table:
                raise ValueError(f"duplicate MV of {name}s")
            table[name] = int(radix)
            continue
        m = re.fullmatch(r"The MV of (.+) is ([0-9]+)\.", line)
        if not m:
            raise ValueError(f"unsupported MV at line {number}")
        for grammar in m[1].split(" or of "):
            digit = re.fullmatch(r"<emu-grammar>([A-Za-z]+) :: `(.)`</emu-grammar>", grammar)
            if not digit:
                raise ValueError(f"unsupported digit at line {number}")
            name, char = digit.groups()
            if name in values:
                if char in values[name]:
                    raise ValueError(f"duplicate MV of {name} {char}")
                values[name][char] = int(m[2])
    for name, digits in values.items():
        if (name not in bases or bases[name] > len(digits) or bases[name] != separated.get(name)
                or set(digits.values()) != set(range(bases[name]))):
            raise ValueError(f"{name}: inconsistent digit values and positional multiplier")
    return values, bases


@dataclass(frozen=True)
class Rules:
    digits: tuple[int, ...]
    bases: tuple[int, ...]
    byte: tuple[int, int]
    quad: tuple[int, int, int, int]


def coefficients(expr, n):
    """Keep the ordinal of each digit and its place value. Accept both
    notations for addition and the commuted product in the draft.
    """
    names = ("first", "second", "third", "fourth")[:n]
    terms = re.split(r" (?:plus|\+) ", expr)
    if len(terms) != n or terms[-1] != f"the MV of the {names[-1]} |HexDigit|":
        raise ValueError("missing final hexadecimal digit")
    weights = []
    for ordinal, term in zip(names[:-1], terms[:-1], strict=True):
        arg = re.escape(f"the MV of the {ordinal} |HexDigit|")
        num = r"(0x[0-9a-fA-F]+|[1-9][0-9]*)"
        match = (re.fullmatch(rf"\({num} (?:times|×) {arg}\)", term)
                 or re.fullmatch(rf"\({arg} × {num}\)", term))
        if not match:
            raise ValueError(f"expected the {ordinal} hexadecimal digit")
        weights.append(int(match[1], 0))
    return (*weights, 1)


def items(section, text, total):
    start = text.index(section)
    heading = re.findall(r"<h1>(.*?)</h1>", section)
    entries = list(re.finditer(r"<li>\s*(.*?)\s*</li>", section, re.S))
    if (heading != ["Static Semantics: MV"] or len(entries) != total
            or section.count("<li") != total or section.count("</li>") != total
            or "<emu-alg" in section or section.count("<emu-grammar") != sum(e[1].count("<emu-grammar") for e in entries)):
        raise ValueError("unexpected structure of mathematical value rules")
    for entry in entries:
        yield 1 + text.count("\n", 0, start + entry.start(1)), " ".join(unescape(entry[1]).split())


def source(text):
    from source import clauses

    blocks, grammar = syntax_grammar.source(text, SHAPES, definition)
    sections = clauses(text, {NUMERIC: None, STRINGS: None})
    rows = {}
    for line, entry in items(sections[NUMERIC], text, 38):
        if re.search(r"<emu-grammar>(?:Binary|Octal|Decimal|Hex)Digits? ::", entry):
            rows[line] = entry
    if len(rows) != 24:
        raise ValueError("expected sixteen digit rows and eight positional steps")
    values, bases = digit_values(rows)
    hexes = values["HexDigit"]
    for k, letters in ALPHABETS.items():
        table = values[k + "Digit"]
        if table.keys() != set(letters) or any(table[c] != hexes.get(c) for c in table):
            raise ValueError(f"{k}: inconsistent digit definitions across bases")
    positions = {k: [n for n, row in rows.items() if "<emu-grammar>" + k + "Digits ::" in row]
                 for k in KINDS}
    symbols = [n for n, row in rows.items() if "<emu-grammar>HexDigit ::" in row]
    if len(symbols) != 16 or not all(len(ns) == 2 for ns in positions.values()):
        raise ValueError("missing digit or positional value locations")
    origins = {"grammar": grammar, "digits": symbols, "steps": positions}
    formulas = {}
    for line, entry in items(sections[STRINGS], text, 13):
        if "HexDigit" not in entry and "Hex4Digits" not in entry:
            continue
        m = re.fullmatch(r"The MV of <emu-grammar>(HexEscapeSequence|Hex4Digits) :: (.+)</emu-grammar> is (.+)\.", entry)
        if not m or m[1] in formulas:
            raise ValueError("unexpected hexadecimal escape value")
        node, rhs, expr = m.groups()
        if node == "Hex4Digits":
            expected, size = "HexDigit HexDigit HexDigit HexDigit", 4
        else:
            expected, size = SHAPES[node][0], 2
        if rhs != expected:
            raise ValueError(f"wrong production for the MV of {node}")
        formulas[node] = coefficients(expr, size)
        origins[node] = line
    if len(formulas) != 2:
        raise ValueError("missing hexadecimal escape formula")
    rules = Rules(tuple(hexes[c] for c in GLYPHS), tuple(bases[k + "Digit"] for k in KINDS),
                  formulas["HexEscapeSequence"], formulas["Hex4Digits"])
    return [*blocks, *sections.values()], origins, rules
