"""Read consecutive production and early-error lists, preserving line ranges.

For clauses with simple production groups and unnested list items.
Every element must be consumed. Callers check the productions and
interpret every sentence, including cover grammar requirements.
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

    section = clauses(text, {clause: None})[clause]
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

    consume(r'<emu-clause id="' + re.escape(clause) + r'">\s*<h1>Static Semantics: Early Errors</h1>')
    groups = []
    while re.compile(r"\s*<emu-grammar>").match(section, pos):
        production = item(consume(r"<emu-grammar>\s*([^<]+?)\s*</emu-grammar>\s*<ul>"))
        tests = []
        while re.compile(r"\s*<li>").match(section, pos):
            tests.append(item(consume(r"<li>\s*([^<]+?)\s*</li>")))
        consume(r"</ul>")
        if not tests:
            raise ValueError(f"missing early errors on {production.text}")
        groups.append(Group(production, tuple(tests)))
    consume(r"</emu-clause>")
    if not groups or section[pos:].strip():
        raise ValueError(f"incomplete early errors in {clause}")
    return groups
