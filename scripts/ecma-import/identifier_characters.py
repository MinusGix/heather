"""The lexical character classes and the two escape early errors."""
from dataclasses import dataclass
import re

import digit_schema
import identifier_grammar as g

CLAUSE = "sec-identifier-names-static-semantics-early-errors"
NODES = ("IdentifierStart", "IdentifierPart")


@dataclass(frozen=True)
class Rule:
    node: str
    prop: str
    extras: tuple[int, ...]
    match: str
    negative: bool


def delimiters():
    def literal(s):
        if len(s) < 3 or s[0] != "`" or s[-1] != "`" or "`" in s[1:-1]:
            raise ValueError("expected an identifier terminal")
        return s[1:-1]

    slash, escape = g.LEXICAL["IdentifierStart"][1].split()
    fixed, brace = g.LEXICAL[escape]
    u, digits = fixed.split()
    opening, point, closing = brace.split()
    prefix = literal(u)
    if (g.LEXICAL["IdentifierPart"][1] != f"{slash} {escape}" or digits != "Hex4Digits"
            or point != "CodePoint" or not literal(opening).startswith(prefix)):
        raise ValueError("inconsistent identifier escape alternatives")
    keys = {"Backslash": literal(slash), "Indicator": prefix,
            "Opening": literal(opening)[len(prefix):], "Closing": literal(closing),
            "Separator": literal(digit_schema.SHAPES["NumericLiteralSeparator"][0])}
    if len(set(keys.values())) != len(keys) or any(len(c) != 1 for c in keys.values()):
        raise ValueError("expected distinct single character escape delimiters")
    return {k: ord(c) for k, c in keys.items()}


def characters(node, leaves=g.LEAVES, named=None):
    prop, *literals = leaves[node + "Char"]
    description, = leaves[prop]
    m = re.fullmatch(r"> any Unicode code point with the Unicode property “(ID_Start|ID_Continue)”", description)
    symbols = named or {}
    if not m or not all(c in symbols or re.fullmatch(r"`.`", c) for c in literals):
        raise ValueError(f"unsupported {node} character class")
    return m[1], tuple(symbols[c] if c in symbols else ord(c[1]) for c in literals)


def source(text):
    _, grammar = g.source(text)
    return errors(text, grammar)


def errors(text, grammar, *, leaves=g.LEAVES, named=None, article="the "):
    from source import clauses

    section = clauses(text, {CLAUSE: None})[CLAUSE]
    origin = text.index(section)
    start = re.match(r'\s*<emu-clause id="' + CLAUSE + r'">\s*<h1>Static Semantics: Early Errors</h1>', section)
    if not start:
        raise ValueError("unexpected identifier early error header")
    pos, locations, rules = start.end(), {}, []
    for node in NODES:
        entry = re.compile(r"\s*<emu-grammar>([^<]*)</emu-grammar>\s*<ul>\s*<li>\s*([^<]+)</li>\s*</ul>").match(section, pos)
        expected = f"{node} :: {g.LEXICAL[node][1]}"
        if not entry or " ".join(entry[1].split()) != expected:
            raise ValueError(f"expected an escape early error on {expected}")
        pos = entry.end()
        condition = re.fullmatch(
            rf"It is a Syntax Error if {re.escape(article)}IdentifierCodePoint of \|UnicodeEscapeSequence\| is (not )?some "
            r"Unicode code point matched by the \|(IdentifierStart|IdentifierPart)Char\| lexical grammar production\.",
            " ".join(entry[2].split()))
        if not condition:
            raise ValueError(f"unsupported {node} early error")
        prop, extras = characters(node, leaves, named)
        rules.append(Rule(node, prop, extras, condition[2], bool(condition[1])))
        locations[node] = {
            "class": grammar[node + "Char"], "property": grammar[leaves[node + "Char"][0]],
            "production": text.count("\n", 0, origin + entry.start(1)) + 1,
            "error": text.count("\n", 0, origin + entry.start(2)) + 1,
        }
    if section[pos:].strip() != "</emu-clause>":
        raise ValueError("extra identifier early error")
    return [section], locations, tuple(rules)
