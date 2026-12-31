"""The lexical character classes and the two escape early errors."""
from dataclasses import dataclass
import re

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


def characters(node):
    prop, *literals = g.LEAVES[node + "Char"]
    description, = g.LEAVES[prop]
    m = re.fullmatch(r"> any Unicode code point with the Unicode property “(ID_Start|ID_Continue)”", description)
    if not m or not all(re.fullmatch(r"`.`", c) for c in literals):
        raise ValueError(f"unsupported {node} character class")
    return m[1], tuple(ord(c[1]) for c in literals)


def source(text):
    from source import clauses

    section = clauses(text, {CLAUSE: None})[CLAUSE]
    origin = text.index(section)
    _, grammar = g.source(text)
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
            r"It is a Syntax Error if the IdentifierCodePoint of \|UnicodeEscapeSequence\| is (not )?some "
            r"Unicode code point matched by the \|(IdentifierStart|IdentifierPart)Char\| lexical grammar production\.",
            " ".join(entry[2].split()))
        if not condition:
            raise ValueError(f"unsupported {node} early error")
        prop, extras = characters(node)
        rules.append(Rule(node, prop, extras, condition[2], bool(condition[1])))
        locations[node] = {
            "class": grammar[node + "Char"], "property": grammar[g.LEAVES[node + "Char"][0]],
            "production": text.count("\n", 0, origin + entry.start(1)) + 1,
            "error": text.count("\n", 0, origin + entry.start(2)) + 1,
        }
    if section[pos:].strip() != "</emu-clause>":
        raise ValueError("extra identifier early error")
    return [section], locations, tuple(rules)
