"""Read consecutive production and early-error lists, preserving line ranges.

Read plain-text lists by default. The scope lists also contain notes,
inline grammar tests and a nested pair of normative-optional conditions.
Keep the latter inside the surrounding test.
"""
from dataclasses import dataclass
import re


@dataclass(frozen=True)
class Item:
    text: str
    first: int
    last: int


@dataclass(frozen=True)
class Group:
    production: Item
    items: tuple[Item, ...]


def read(text, clause):
    from source import clauses

    return groups(text, clause, clauses(text, {clause: None})[clause])


def groups(text, clause, section, *, detailed=False):
    start = text.index(section)
    offset = 1 + text.count("\n", 0, start)
    pos = 0

    def consume(pattern):
        nonlocal pos
        m = re.compile(r"\s*" + pattern).match(section, pos)
        if not m:
            line = offset + section.count("\n", 0, pos)
            raise ValueError(f"unexpected early error markup in {clause} at line {line}")
        pos = m.end()
        return m

    def item(match):
        return Item(" ".join(match[1].split()), offset + section.count("\n", 0, match.start(1)),
                    offset + section.count("\n", 0, match.end(1)))

    old = r'(?: oldids="[^"]+")?' if detailed else ""
    consume(r'<emu-clause id="' + re.escape(clause) + '"' + old + r'>\s*<h1>Static Semantics: Early Errors</h1>')
    entry = r"<li>\s*([^<]+?)\s*</li>"
    if detailed:
        nested = r"<ul normative-optional>(?:\s*<li>[^<]+</li>)+\s*</ul>"
        entry = rf"(?s:<li>\s*((?:{nested}|(?!</?(?:li|ul)\b).)+?)\s*</li>)"
    result = []
    while True:
        if detailed and re.compile(r"\s*<emu-note>").match(section, pos):
            consume(r"(?s:<emu-note>(?:(?!</?emu-note\b).)*</emu-note>)")
            continue
        if not re.compile(r"\s*<emu-grammar>").match(section, pos):
            break
        production = item(consume(r"<emu-grammar>\s*([^<]+?)\s*</emu-grammar>\s*<ul>"))
        tests = []
        while re.compile(r"\s*<li>").match(section, pos):
            tests.append(item(consume(entry)))
        consume(r"</ul>")
        if not tests:
            raise ValueError(f"missing early errors on {production.text}")
        result.append(Group(production, tuple(tests)))
    consume(r"</emu-clause>")
    if not result or section[pos:].strip():
        raise ValueError(f"incomplete early errors in {clause}")
    return result
