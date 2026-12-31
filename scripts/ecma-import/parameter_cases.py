"""Render the same checked binding derivation as source text and Heather.

Terminals, field types and optional children come from the importer.
Identifier spelling, Elision, Initializer and PropertyName are the
leaves chosen here. The initializer is always a single literal.
"""
from dataclasses import dataclass
import json
import re

from bound_model import LAYOUT, apply, constructors


CASES = {tag: (alt, tuple(fields.values())) for node in LAYOUT for alt, tag, fields in constructors(node)}
LEAVES = {"Elision": ",", "Initializer": "= 0", "PropertyName": "key"}
ESCAPES = {r"\u0061": "a", r"\u{61}": "a"}


@dataclass(frozen=True)
class Identifier:
    spelling: str
    node = "Identifier"

    def value(self):
        if self.spelling in ESCAPES:
            return ESCAPES[self.spelling]
        if not re.fullmatch("[a-z]", self.spelling):
            raise ValueError("unsupported identifier spelling")
        return self.spelling

    def term(self):
        return "JSString::ascii(" + json.dumps(self.value()) + ")"

    def source(self):
        self.value()
        return self.spelling

    def names(self):
        yield self.value()


@dataclass(frozen=True)
class Tree:
    tag: str
    children: tuple = ()

    def __post_init__(self):
        if self.tag not in CASES or CASES[self.tag][1] != tuple(t.node for t in self.children):
            raise ValueError(f"incorrect children for {self.tag}")

    @property
    def node(self):
        return CASES[self.tag][0].node

    def term(self):
        return apply(self.tag, [x.term() for x in self.children])

    def source(self):
        alt, _ = CASES[self.tag]
        pending = iter(self.children)
        tokens = []
        for word in alt.rhs.split():
            if word == "[empty]":
                continue
            if word.startswith("`") and word.endswith("`"):
                tokens.append(word[1:-1])
            elif word in LEAVES:
                tokens.append(LEAVES[word])
            else:
                child = next(pending, None)
                if child is None or child.node != word:
                    raise ValueError(f"unsupported rendering of {word} in {self.tag}")
                tokens.append(child.source())
        if next(pending, None) is not None:
            raise ValueError("unprinted binding child")
        return " ".join(tokens)

    def names(self):
        # Only used as a conjecture for the parameter projections below.
        for node in self.children:
            yield from node.names()


def make(tag, *children):
    return Tree(tag, children)


def identifier(name):
    return make("Id", Identifier(name))


def item(binding, default=False):
    if isinstance(binding, str):
        return make("NameElement", make("DefaultBinding" if default else "PlainBinding", identifier(binding)))
    return make("DefaultElement" if default else "PatternElement", binding)


def rest(binding):
    if isinstance(binding, str):
        return make("RestName", identifier(binding))
    return make("RestPattern", binding)


def sequence(first, more, elements):
    one, *others = elements
    result = make(first, one)
    for other in others:
        result = make(more, result, other)
    return result


def array(*items, end=None, holes=False, comma=False):
    suffix = (rest(end),) if end is not None else ()
    if not items:
        body = "Holes" if holes else "EmptyArray"
        if suffix:
            body = "HolesRest" if holes else "ArrayRest"
        return make("ArrayPattern", make(body, *suffix))
    elements = sequence("OneElement", "AddElement",
                        (x if x.node == "BindingElisionElement" else make("AtIndex", x) for x in items))
    if holes:
        tag = "ElementsHolesRest" if suffix else "ElementsHoles"
    elif suffix:
        tag = "ElementsRest"
    else:
        tag = "CommaElements" if comma else "Elements"
    return make("ArrayPattern", make(tag, elements, *suffix))


def obj(*items, end=None, comma=False):
    suffix = (make("RestProperty", identifier(end)),) if end is not None else ()
    if not items:
        return make("ObjectPattern", make("ObjectRest" if suffix else "EmptyObject", *suffix))
    fields = sequence("OneProperty", "AddProperty", items)
    tag = "PropertiesRest" if suffix else "CommaProperties" if comma else "Properties"
    return make("ObjectPattern", make(tag, fields, *suffix))


def short(name, default=False):
    return make("Shorthand", item(name, default).children[0])


def key(binding, default=False):
    return make("Keyed", item(binding, default))


def formals(*items, end=None, comma=False):
    suffix = (make("FinalParameter", rest(end)),) if end is not None else ()
    if comma and (suffix or not items):
        raise ValueError("a trailing comma needs a regular list")
    if not items:
        return make("JustRest" if suffix else "NoFormals", *suffix)
    params = sequence("OneFormal", "AddFormal", (make("Formal", p) for p in items))
    tag = "FormalsRest" if suffix else "CommaFormals" if comma else "Formals"
    return make(tag, params, *suffix)


def elements(tree):
    if tree.tag in ("Formals", "CommaFormals", "FormalsRest"):
        yield from elements(tree.children[0])
    elif tree.tag == "AddFormal":
        yield from elements(tree.children[0])
        yield tree.children[1].children[0]
    elif tree.tag == "OneFormal":
        yield tree.children[0].children[0]
    elif tree.tag not in ("JustRest", "NoFormals"):
        raise ValueError("expected formal parameters")


def examples():
    a, b, z = item("a"), item("b"), item("z")
    escaped = item(r"\u0061")
    default, other = item("a", True), item("b", True)
    empty, pair = item(obj()), item(array(a, b))
    yield formals()
    for args in (
        (a,), (default,), (a, b), (a, a), (a, escaped), (a, default), (a, other, z),
        (default, b), (default, a), (pair, b), (empty, empty, a),
        (item(obj(key("x"), key("x"))),), (item(array(a, escaped)),),
    ):
        yield formals(*args)
        yield formals(*args, comma=True)
    for last in ("a", "b", array(), obj(), array(a), obj(short("a")), obj(key("a"), end="a"),
                 array(a, escaped), array(a, end=array(a)), array(a, end=array(b)), array(end="b")):
        yield formals(end=last)
        yield formals(a, end=last)
    yield formals(a, b, a, end="z")
    yield formals(a, other, end=array(b))
    yield formals(default, end=array(b))
    yield formals(item(obj(key("a", True))), end=array())
    yield formals(item(array(a), True), b)
    yield formals(item(array(default)), b)
    yield formals(item(obj(short("a", True), end="z")))
    yield formals(item(obj(short("a"), key("b"), comma=True)))
    yield formals(item(obj(short("a"), key("a"))))
    yield formals(item(obj(key("a"), key("b"))))
    yield formals(item(obj(end="a")))
    yield formals(item(array(holes=True)))
    yield formals(item(array(holes=True, end="a")))
    yield formals(item(array(a, comma=True)))
    yield formals(item(array(a, holes=True)))
    yield formals(item(array(a, holes=True, end="a")))
    yield formals(item(array(a, make("AfterHoles", other), end="z")))
    yield formals(item(obj(key(array(a, make("AfterHoles", other))), end="z")), end=array(item("w")))
    yield formals(item(obj(key(obj(short("a"))), key(array(escaped)))))
    yield formals(item(obj(key("x"))), a, item(r"\u{61}"), comma=True)
    yield formals(item(r"\u0061"), end=r"\u{61}")
    # The construction in Parsed::independent, with distinct and repeated leaves.
    for n in (0, 1, 2, 5):
        for last in (a, b):
            yield formals(*([empty] * n), end=array(a, end=array(last, end=array())))
