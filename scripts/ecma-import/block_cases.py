"""Paired source programs and checked grammar terms for block entry."""
from dataclasses import dataclass
from itertools import product
import json

from conflict_cases import KINDS, ZERO, array, block, body, formal, hoist
from probe_results import bit
from source_terms import Fragment, definitions, make, name


ARITIES = {"empty": 0, "one": 1, "two": 2, "default": 1, "first": 0,
           "pattern": 2, "rest": 1, "only_rest": 0}
ESCAPES = ("f", r"\u0066", r"\u{066}")


def parameters(shape):
    first = make("OneFormal", formal("a"))

    def default(x):
        value = make("DefaultBinding", name(x), Fragment("Initializer", ("=", "0")))
        return make("Formal", make("NameElement", value))

    if shape == "empty":
        return make("NoFormals")
    if shape == "one":
        return make("Formals", first)
    if shape == "two":
        return make("Formals", make("AddFormal", first, formal("b")))
    if shape == "default":
        pair = make("AddFormal", first, default("b"))
        return make("Formals", make("AddFormal", pair, formal("c")))
    if shape == "first":
        return make("Formals", make("AddFormal", make("OneFormal", default("a")), formal("b")))
    if shape == "pattern":
        start = make("OneFormal", make("Formal", make("PatternElement", array("a"))))
        return make("CommaFormals", make("AddFormal", start, formal("b")))
    rest = make("FinalParameter", make("RestPattern", array("b")))
    if shape == "rest":
        return make("FormalsRest", first, rest)
    if shape == "only_rest":
        return make("JustRest", rest)
    raise ValueError(f"unknown formals {shape!r}")


def declaration(kind, word, shape):
    return hoist(kind, word, parameters(shape))


@dataclass(frozen=True)
class Case:
    number: int
    kind: str
    spelling: str
    shape: str
    strict: bool
    switch: bool
    previous: str | None

    def declarations(self):
        if self.previous:
            yield declaration(self.previous, "f", "empty")
        yield declaration(self.kind, self.spelling, self.shape)
        yield declaration("function", "g", "empty")

    def input(self):
        head = make("Stmt", make("Return", Fragment("ReturnStatement", ("return", "[", "f", ",", "g", "]", ";"))))
        *before, f, g = [make("Decl", make("DeclareHoistable", d)) for d in self.declarations()]
        if self.switch:
            start = make("OneCase", make("Case", ZERO, body(head, *before)))
            finish = make("OneCase", make("Case", Fragment("Expression", ("1",)), body(f, g)))
            tree = make("On", ZERO, make("DefaultBetween", start, make("EmptyDefault"), finish))
        else:
            tree = block(head, *before, f, g)
        return ('"use strict" ; ' if self.strict else "") + " ".join(tree.tokens)

    def term(self):
        return f"observe(mode, h, r, sample_{self.number})"

    def legacy(self):
        return not self.strict and self.kind == "function"

    def invalid(self):
        return self.previous is not None and (not self.legacy() or self.previous != "function")

    def __str__(self):
        return self.input()


def cases():
    number = 0
    for kind, shape in product(KINDS, ARITIES):
        for strict, switch in product((False, True), repeat=2):
            number += 1
            yield Case(number, kind, ESCAPES[number % 3], shape, strict, switch, None)
    # Spell the same name differently. Every pair is a collision,
    # including pairs of different kinds on opposite sides of default.
    for previous, kind in product(KINDS, repeat=2):
        for strict, switch in product((False, True), repeat=2):
            number += 1
            yield Case(number, kind, ESCAPES[1 + number % 2], "two", strict, switch, previous)


def prelude(rows):
    programs = {}
    for c in rows:
        if programs.setdefault(c.number, c) != c:
            raise ValueError("conflicting block program number")
    rows = programs.values()
    lines, tags = definitions(d for c in rows for d in c.declarations())
    yield from lines
    for c in rows:
        *earlier, f, g = [tags[d] for d in c.declarations()]
        prior = "None" if not earlier else f"Some({earlier[0]})"
        ident = f"sample_{c.number}"
        args = f"{bit(c.strict)}, {bit(c.switch)}, {prior}, {f}, {g}"
        yield f"    fn {ident} → Program {{ Program::mk({args}) }}"
        yield f"    theorem source_{c.number}: {ident}.input() = {json.dumps(c.input())} {{ Refl() }}"
        yield f"    theorem legacy_{c.number}: {ident}.legacy() = {bit(c.legacy())} {{ Refl() }}"


def certificate(c):
    args = f"mode, h, r, sample_{c.number}"
    if c.invalid():
        return [f"    {{ rejected({args}, Refl()) }}"]
    return [f"    {{ accepted({args}, Refl(), Refl(), Refl()).trans(Refl()) }}"]
