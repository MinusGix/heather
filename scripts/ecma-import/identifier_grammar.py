"""Lexical and syntactic alternatives for the three identifier operations."""
from dataclasses import dataclass
import re

import syntax_grammar

POINT, POINTS, STRING = OPS = "IdentifierCodePoint", "IdentifierCodePoints", "StringValue"
METHOD = {"sec-identifiercodepoint": POINT, "sec-identifiercodepoints": POINTS, "sec-static-semantics-stringvalue": STRING}
RESULT = {POINT: "a code point", POINTS: "a List of code points", STRING: "a String"}
HEADERS = {c: f"Static Semantics: {op} ( ): {RESULT[op]}" for c, op in METHOD.items()}

LEXICAL = {
    "IdentifierStart": ("IdentifierStartChar", "`\\` UnicodeEscapeSequence"),
    "IdentifierPart": ("IdentifierPartChar", "`\\` UnicodeEscapeSequence"),
    "UnicodeEscapeSequence": ("`u` Hex4Digits", "`u{` CodePoint `}`"),
    "IdentifierName": ("IdentifierStart", "IdentifierName IdentifierPart"),
    "PrivateIdentifier": ("`#` IdentifierName",),
}
KEYWORDS = ("IdentifierReference", "BindingIdentifier", "LabelIdentifier")
CONDITIONAL = ("Identifier", "[~Yield] `yield`", "[~Await] `await`")
SHAPES = {
    **LEXICAL,
    "Identifier": ("IdentifierName but not ReservedWord",),
    KEYWORDS[0]: CONDITIONAL,
    KEYWORDS[1]: ("Identifier", "`yield`", "`await`"),
    KEYWORDS[2]: CONDITIONAL,
    "ModuleExportName": ("IdentifierName", "StringLiteral"),
}
LEAVES = {
    "IdentifierStartChar": ("UnicodeIDStart", "`$`", "`_`"),
    "IdentifierPartChar": ("UnicodeIDContinue", "`$`"),
    "UnicodeIDStart": ("> any Unicode code point with the Unicode property “ID_Start”",),
    "UnicodeIDContinue": ("> any Unicode code point with the Unicode property “ID_Continue”",),
    "Hex4Digits": ("HexDigit HexDigit HexDigit HexDigit",),
    "CodePoint": ("HexDigits[~Sep] [> but only if the MV of |HexDigits| ≤ 0x10FFFF]",),
}


def definition(node):
    if node in LEXICAL or node in LEAVES:
        return node + " ::"
    return node + ("[Yield, Await]" if node in KEYWORDS else "") + " :"


def source(text):
    return syntax_grammar.source(text, {**SHAPES, **LEAVES}, definition)


def validate(grammar):
    # ESMeta elides the article and one space in the grammar restriction.
    code = LEAVES["CodePoint"][0].replace("the MV", "MV").replace("| ≤", "|≤")
    syntax_grammar.definitions(enumerate(grammar.splitlines(), 1),
                               {**SHAPES, **LEAVES, "CodePoint": (code,)}, definition)


@dataclass(frozen=True)
class Alternative:
    node: str
    index: int
    rhs: str
    sub: int = 0

    def target(self, op):
        return f"{self.node}[{self.index},0].{op}"

    @property
    def lhs(self):
        return self.node + (" ::" if self.node in LEXICAL else " :")


def variants(node):
    for i, rhs in enumerate(SHAPES[node]):
        yield Alternative(node, i, re.sub(r"^\[~(?:Yield|Await)\] ", "", rhs))


def normalize(body):
    """Keep the colon count and the LHS of each alternative.

    StringValue groups both alternatives of IdentifierName and also
    groups three *different* syntactic nonterminals per keyword.
    """
    lines = []
    lhs = None
    empty = False
    for raw in body.splitlines():
        line = " ".join(raw.split())
        if not line:
            continue
        if m := re.fullmatch(r"([A-Za-z]+ ::?)(?: (.+))?", line):
            if empty:
                raise ValueError("empty identifier production")
            lhs, line = m.groups()
            if not line:
                empty = True
                continue
        if not lhs or "/" in line:
            raise ValueError("expected an identifier production")
        lines.append(lhs + " " + line)
        empty = False
    if empty or not lines:
        raise ValueError("empty identifier production")
    return " / ".join(lines)


def groups():
    for node in ("IdentifierStart", "IdentifierPart", "UnicodeEscapeSequence"):
        for alt in variants(node):
            if node == "UnicodeEscapeSequence" or alt.index == 0:
                yield POINT, (alt,)
    for alt in variants("IdentifierName"):
        yield POINTS, (alt,)
    yield STRING, tuple(variants("IdentifierName"))
    for i in (1, 2):
        yield STRING, tuple(tuple(variants(node))[i] for node in KEYWORDS)
    for node in ("Identifier", "PrivateIdentifier", "ModuleExportName"):
        yield STRING, (tuple(variants(node))[-1],)


GROUPS = {op: {" / ".join(a.lhs + " " + a.rhs for a in group): group
               for method, group in groups() if method == op} for op in OPS}
PRODUCTIONS = {c: {key: group[0].target(op) for key, group in GROUPS[op].items()} for c, op in METHOD.items()}
EXPLICIT = {a.target(op): group[0] for op in OPS for group in GROUPS[op].values() for a in group}
