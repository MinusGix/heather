"""Resolve the parameter SDOs against the defining and supplemental grammars.

The grammar schema below specifies the parse node shapes we can represent.
Optional Initializer gives two targets, with the same production index.
Indices in ESMeta refer to the *defining* grammar, not the order of cases in
a semantics clause. Keep every implicit edge, even through parentheses.
"""
from dataclasses import dataclass
from html import unescape
import re


SIMPLE = "IsSimpleParameterList"
HAS = "HasInitializer"
COUNT = "ExpectedArgumentCount"
OPS = (SIMPLE, HAS, COUNT)
RETURNS = {SIMPLE: "a Boolean", HAS: "a Boolean", COUNT: "a non-negative integer"}
METHOD = {"sec-static-semantics-" + op.lower(): op for op in OPS}
HEADERS = {clause: f"Static Semantics: {op} ( ): {RETURNS[op]}" for clause, op in METHOD.items()}

NAME = "SingleNameBinding"
ELEMENT = "BindingElement"
PARAM = "FormalParameter"
LIST = "FormalParameterList"
FORMALS = "FormalParameters"
UNIQUE = "UniqueFormalParameters"
SETTER = "PropertySetParameterList"
HEAD = "ArrowFormalParameters"
ARROW = "ArrowParameters"
ASYNC = "AsyncArrowBindingIdentifier"
ASYNC_HEAD = "AsyncArrowHead"
COVER = "CoverCallExpressionAndAsyncArrowHead"
REFINED = {"CoverParenthesizedExpressionAndArrowParameterList": HEAD, COVER: ASYNC_HEAD}

# Alternatives, in order. Check the flags as well as each nonterminal.
YA = "[?Yield, ?Await]"
INIT = " Initializer[+In, ?Yield, ?Await]?"
SHAPES = {
    NAME: ("BindingIdentifier" + YA + INIT,),
    ELEMENT: (NAME + YA, "BindingPattern" + YA + INIT),
    PARAM: (ELEMENT + YA,),
    LIST: (PARAM + YA, f"{LIST}{YA} `,` {PARAM}{YA}"),
    FORMALS: ("[empty]", "FunctionRestParameter" + YA, LIST + YA, f"{LIST}{YA} `,`",
              f"{LIST}{YA} `,` FunctionRestParameter{YA}"),
    UNIQUE: (FORMALS + YA,),
    SETTER: (PARAM + "[~Yield, ~Await]",),
    HEAD: (f"`(` {UNIQUE}{YA} `)`",),
    ARROW: ("BindingIdentifier" + YA, f"CoverParenthesizedExpressionAndArrowParameterList{YA} #parencover"),
    ASYNC: ("BindingIdentifier[?Yield, +Await]",),
    ASYNC_HEAD: (f"`async` [no LineTerminator here] {HEAD}[~Yield, +Await]",),
    COVER: (f"MemberExpression{YA} Arguments{YA}",),
}

# Each entry is one emu-alg. Only the zero case has two alternatives.
TARGETS = {
    SIMPLE: ((ELEMENT, 1, 0), (ELEMENT, 1, 1), (NAME, 0, 0), (NAME, 0, 1),
             (FORMALS, 0), (FORMALS, 1), (FORMALS, 4), (LIST, 1), (PARAM, 0),
             (ARROW, 0), (ARROW, 1), (ASYNC, 0), (COVER, 0)),
    HAS: ((ELEMENT, 1, 0), (ELEMENT, 1, 1), (NAME, 0, 0), (NAME, 0, 1), (LIST, 1)),
    COUNT: ((FORMALS, (0, 1)), (FORMALS, 4), (LIST, 0), (LIST, 1), (ARROW, 0), (ARROW, 1),
            (SETTER, 0), (ASYNC, 0)),
}

CHAIN = ('A <dfn variants="chain productions">chain production</dfn> is a production that has exactly '
         'one nonterminal symbol on its right-hand side along with zero or more terminal symbols.')
DELEGATION = ("Unless explicitly specified otherwise, all chain productions have an implicit definition "
              "for every operation that might be applied to that production's left-hand side nonterminal. "
              "The implicit definition simply reapplies the same operation with the same parameters, if any, "
              "to the chain production's sole right-hand side nonterminal and then returns the result.")


@dataclass(frozen=True)
class Alternative:
    node: str
    index: int
    sub: int = 0

    @property
    def rhs(self):
        raw = SHAPES[self.node][self.index]
        if raw.endswith(INIT):
            raw = raw.removesuffix(INIT) + (" Initializer" if self.sub else "")
        elif self.sub:
            raise ValueError(f"invalid optional part on {self}")
        return re.sub(r"\[[+?~][^\]]+\]| #\w+", "", raw)

    @property
    def children(self):
        return tuple(re.findall(r"[A-Z][a-zA-Z]+", re.sub(r"\[.*?\]|`.*?`", "", self.rhs)))

    def target(self, op):
        return f"{self.node}[{self.index},{self.sub}].{op}"


def variants(node):
    for i, rhs in enumerate(SHAPES[node]):
        yield Alternative(node, i)
        if rhs.endswith(INIT):
            yield Alternative(node, i, 1)


def grouped(node, indices, sub=0):
    if isinstance(indices, int):
        indices = (indices,)
    return tuple(Alternative(node, i, sub) for i in indices)


def key(group):
    return group[0].node + " : " + " / ".join(alt.rhs for alt in group)


def normalize(body):
    # A multi-line production can specify several alternatives for one block.
    left, sep, right = body.strip().partition(":")
    lines = [" ".join(s.split()) for s in right.splitlines() if s.strip()]
    if not sep or not lines or "/" in body:
        raise ValueError("expected a parameter production")
    return left.strip() + " : " + " / ".join(lines)


GROUPS = {op: {key(grouped(*row)): grouped(*row) for row in TARGETS[op]} for op in OPS}
PRODUCTIONS = {c: {prod: group[0].target(op) for prod, group in GROUPS[op].items()}
               for c, op in METHOD.items()}
EXPLICIT = {(op, alt): group[0] for op in OPS for group in GROUPS[op].values() for alt in group}


def definition(node):
    params = {SETTER: "", ASYNC: "[Yield]", ASYNC_HEAD: ""}.get(node, "[Yield, Await]")
    return f"{node}{params} :"


def validate(grammar):
    """Require the same alternatives, order, flags and optionality in either grammar."""
    definitions(enumerate(grammar.splitlines(), 1))


def definitions(lines):
    found = {}
    origins = {}
    current = None
    for number, raw in lines:
        line = " ".join(raw.split())
        if not line or line.startswith("//"):
            continue
        if m := re.match(r"([A-Za-z]+)(?:\[.*?\])? :+", line):
            current = None
            if (node := m[1]) in SHAPES:
                if line != definition(node) or node in found:
                    raise ValueError(f"duplicate or changed definition of {node}")
                current = node
                found[node] = []
                origins[node] = [number]
        elif current:
            found[current].append(line)
            origins[current].append(number)
    for node, expected in SHAPES.items():
        if tuple(found.get(node, ())) != expected:
            raise ValueError(f"{node}: missing or changed grammar alternatives")
    return origins


def source(text):
    """Select complete grammar blocks so an omitted alternative cannot become a default."""
    blocks = []
    lines = []
    wanted = re.compile(r"^ *(?:" + "|".join(SHAPES) + r")(?:\[.*?\])? :", re.M)
    for match in re.finditer(r'<emu-grammar type="definition">(.+?)</emu-grammar>', text, re.S):
        if wanted.search(match[1]):
            blocks.append(match[0])
            start = 1 + text.count("\n", 0, match.start(1))
            lines.extend(enumerate(unescape(match[1]).splitlines(), start))
    origins = definitions(lines)
    for name, rule in (("chain", CHAIN), ("delegation", DELEGATION)):
        paras = list(re.finditer(r"<p>" + re.escape(rule) + r".*?</p>", text))
        if len(paras) != 1:
            raise ValueError("missing or ambiguous chain production rule")
        blocks.append(paras[0][0])
        origins[name] = 1 + text.count("\n", 0, paras[0].start())
    return "\n\n".join(blocks), origins


def excerpt(text):
    return source(text)[0]
