"""Render binding lists through the checked grammar used for parameter probes."""
from dataclasses import dataclass
from itertools import product
import json

import bound_grammar
from identifier_cases import FLAGS, Spelling, Use, escape
from parameter_cases import Tree, array, identifier, item, key, make, obj, sequence, short


@dataclass(frozen=True)
class Word:
    spelling: Spelling
    node = "Identifier"

    def source(self):
        return self.spelling.raw

    def value(self):
        return self.spelling.decoded

    def label(self):
        return "leaf_" + self.spelling.label()

    def term(self):
        return f"Id({self.label()}.value)"


@dataclass(frozen=True)
class Keyword:
    index: int
    node = "LetOrConst"

    def __post_init__(self):
        if self.index not in (0, 1):
            raise ValueError("expected let or const")

    def source(self):
        return bound_grammar.KEYWORDS[self.node][self.index].strip("`")

    def term(self, _=None):
        return ("Let", "Const")[self.index]


def fill(tree, words):
    """Substitute the same spelled name in the source and the certificate."""
    if tree.tag == "Id":
        return make("Id", Word(words[tree.children[0].spelling]))
    return make(tree.tag, *(fill(child, words) for child in tree.children))


def bare(name, present=True):
    return make("LexInit" if present else "LexName", identifier(name))


def pattern(tree):
    return make("LexPattern", tree)


def bindings(*items, **words):
    return fill(sequence("OneBinding", "AddBinding", items), words)


def initialized(tree):
    if tree.tag == "OneBinding":
        return tree.children[0].tag != "LexName"
    if tree.tag == "AddBinding":
        return tree.children[1].tag != "LexName" and initialized(tree.children[0])
    raise ValueError("expected a binding list")


@dataclass(frozen=True)
class Case:
    use: Use
    keyword: Keyword
    tree: Tree

    def __post_init__(self):
        if self.use.role != "Binding" or self.tree.node != "BindingList":
            raise ValueError("expected a lexical binding list in a binding context")

    def input(self):
        statement = make("LexDecl", self.keyword, self.tree).source()
        return self.use.enclose(statement)

    def __str__(self):
        return json.dumps(self.input(), ensure_ascii=True)

    def valid(self):
        names = tuple(self.tree.names())
        return ("let" not in names and len(set(names)) == len(names)
                and (self.keyword.index == 0 or initialized(self.tree)))

    def proposed(self):
        return self.valid() and all(self.use.permitted(word) for word in self.tree.names())

    def term(self):
        return f"declare({self.use.context()}, {self.keyword.term()}, {label(self.tree)})"


def contexts(module, broad):
    if module:
        yield Use("Binding", True, False, True, False, True)
        if broad:
            for gen, async_ in FLAGS:
                yield Use("Binding", True, gen, async_, True, True)
    else:
        for strict in (False, True):
            for gen, async_ in FLAGS if broad else ((False, False),):
                for nested in (False, True) if broad else (False,):
                    yield Use("Binding", strict, gen, async_, nested)


def spellings(word):
    return Spelling(word, word), Spelling(escape(word), word)


def lists():
    # Exercise both slots of a binding list, including a missing
    # initializer before an initialized binding and inside a long list.
    plain, _ = spellings("a")
    other = Spelling("b", "b")
    for flags in product((False, True), repeat=3):
        yield bindings(*(bare(n, flag) for n, flag in zip("xyz", flags, strict=True)),
                       x=plain, y=other, z=Spelling("c", "c")), False
    for empty in (array(), array(holes=True), obj(), obj(key(array())), array(item(obj()), holes=True)):
        yield bindings(pattern(empty)), False
        yield bindings(pattern(empty), pattern(empty)), False
    for word in ("a", "let", "yield", "await", "eval", "arguments", "if", "static", "async", "using", "key",
                 "𐐀", "a\u200c", "é", "e\u0301", "\u088f", "\u1c89"):
        for s in spellings(word):
            broad = word in ("let", "await", "yield", "arguments", "eval")
            for target in (bare("x"), pattern(obj(key("x"))), pattern(array(end="x", holes=True))):
                yield bindings(target, x=s), broad
            yield bindings(bare("x", False), x=s), False
    for word in ("a", "let", "eval", "arguments", "yield", "await", "𐐀", "key", "é", "e\u0301"):
        x, y = spellings(word)
        for left, right in ((x, y), (other, y)):
            for b in (bare("x"), bare("x", False)):
                yield bindings(b, pattern(obj(key("y"))), x=left, y=right), False
            for combined in (obj(key("x"), key("y")), obj(short("x"), end="y"),
                             array(item("x", True), end="y", holes=True),
                             array(item(obj(key("x", True))), end=array(item("y")))):
                yield bindings(pattern(combined), x=left, y=right), False
    # Normalization and case folding are both observable mistakes here.
    for x, y in (("é", "e\u0301"), ("a", "A"), ("a", "a\u200c"), ("letx", "Let")):
        yield bindings(bare("x"), bare("y"), x=Spelling(x, x), y=Spelling(y, y)), False
    yield bindings(bare("x"), pattern(array(item("y"))), x=plain, y=Spelling(r"\u0061", "a")), False


TREES = dict(lists())
LABELS = {tree: f"bindings_{i}" for i, tree in enumerate(TREES)}


def label(tree):
    return LABELS[tree]


def cases(module=False):
    result = [Case(c, Keyword(k), tree) for tree, broad in TREES.items() for c in contexts(module, broad)
              for k in (0, 1)]
    if len({case.input() for case in result}) != len(result):
        raise ValueError("repeated lexical declaration test")
    return result
