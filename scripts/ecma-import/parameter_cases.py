"""Render the same checked binding derivation as source text and Heather.

Terminals, field types and optional children come from the importer.
Identifiers, elisions and the expressions inside default and property
names are leaves. Both computed and literal property names have syntax.
"""
from dataclasses import dataclass
import json
import re

from bound_model import KEY_LAYOUT, LAYOUT, apply, constructors
from digit_model import glyph


CASES = {tag: (alt, tuple(fields.values())) for node in (*KEY_LAYOUT, *LAYOUT)
         for alt, tag, fields in constructors(node)}
LEAVES = {"Elision": ",", "Initializer": "= 0", "IdentifierName": "key", "StringLiteral": '"key"',
          "NumericLiteral": "0", "AssignmentExpression": "0"}
# This suite uses only single lower-case ASCII names. Preserve the
# lexical alternative, letter case and every digit, including zeroes.
SPELLING = re.compile(r"([a-z])|\\u([a-fA-F0-9]{4})|\\u\{([a-fA-F0-9]+)\}")


@dataclass(frozen=True)
class Identifier:
    spelling: str
    node = "Identifier"

    def parse(self):
        m = SPELLING.fullmatch(self.spelling)
        if m:
            direct, four, braced = m.groups()
            n = ord(direct) if direct else int(four or braced, 16)
            if ord("a") <= n <= ord("z"):
                return m.lastindex, n, four or braced
        raise ValueError("unsupported identifier spelling")

    def value(self):
        # Only proposes a duplicate flag. The proof uses the grammar.
        return chr(self.parse()[1])

    def proposed_tree(self):
        kind, n, text = self.parse()
        if kind == 1:
            return f"Begin(Initial(Identifiers::code({n})))"
        digits = [glyph(c) for c in text]
        if kind == 2:
            token = apply("DigitValue::short", digits)
        else:
            first, *tail = digits
            tree = f"DigitValue::Digits::One({first})"
            for d in tail:
                tree = f"DigitValue::Digits::Next({tree}, {d})"
            token = f"DigitValue::braced({tree})"
        return f"Begin(InitialEscape({token}))"

    def source(self):
        self.value()
        return self.spelling

    def term(self):
        # Keep the exact spelling in the proof, including the backslash.
        source = json.dumps(self.source())
        return f"IdentifierText::binding(IdentifierText::checked({source}, {self.proposed_tree()}, Refl()))"

    def label(self):
        return "word_" + self.source().encode("ascii").hex()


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

    def term(self, leaf=Identifier.term):
        if self.tag == "Id":
            return leaf(self.children[0])
        return apply(self.tag, [x.term(leaf) for x in self.children])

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

    def bindings(self):
        if self.tag == "Id":
            yield self.children[0]
        else:
            for node in self.children:
                yield from node.bindings()

    def names(self):
        # Only used as a conjecture for the parameter projections below.
        for word in self.bindings():
            yield word.value()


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


def key(binding, default=False, *, kind="IdentifierKey"):
    name = make("DynamicName" if kind == "ExpressionKey" else "StaticName", make(kind))
    return make("Keyed", name, item(binding, default))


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
    # All four PropertyName spellings bind the same name. Only the
    # computed one contributes an expression, even for a literal 0.
    for kind in ("IdentifierKey", "StringKeyName", "NumberKeyName", "ExpressionKey"):
        yield formals(item(obj(key("a", kind=kind))))
    yield formals(end=array(end=obj(key("a", kind="ExpressionKey"))))
    # The construction in Parsed::independent, with distinct and repeated leaves.
    for n in (0, 1, 2, 5):
        for last in (a, b):
            yield formals(*([empty] * n), end=array(a, end=array(last, end=array())))
