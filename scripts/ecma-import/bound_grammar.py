"""Bind BoundNames cases to concrete alternatives of the defining grammar.

Keep the order, optional parts and grammar parameters in the source contract.
Only after checking it do we erase the flags and lookahead for SDO matching.
"""
from dataclasses import dataclass
from itertools import product
import re

import parameter_grammar as params
import syntax_grammar

OP = "BoundNames"
OPS = (OP,)
CLAUSE = "sec-static-semantics-boundnames"
METHOD = {CLAUSE: OP}
HEADERS = {CLAUSE: "Static Semantics: BoundNames ( ): a List of Strings"}

YA = params.YA
IYA = "[?In, ?Yield, ?Await]"
BINDING = "BindingIdentifier" + YA
PATTERN = "BindingPattern" + YA
DEFAULT = "[+Default] "
NO_LINE = "[no LineTerminator here] "
IMPORTS = ("ImportDeclaration", "ImportClause", "ImportedDefaultBinding", "NameSpaceImport",
           "NamedImports", "ImportsList", "ImportSpecifier", "ImportedBinding", "ExportDeclaration")
LOOKAHEAD = "[lookahead ∉ { `function`, `async` [no LineTerminator here] `function`, `class` }] "


def declaration(prefix, args, body):
    suffix = f"`(` FormalParameters{args} `)` `{{` {body} `}}`"
    return (prefix + BINDING + " " + suffix, DEFAULT + prefix + suffix)


def series(left, item, flags=YA):
    return (item + flags, left + flags + " `,` " + item + flags)


def binding(ident, pattern):
    return (BINDING + ident, PATTERN + pattern)


SHAPES = {
    **params.SHAPES,
    "BindingIdentifier": ("Identifier", "`yield`", "`await`"),
    "LexicalDeclaration": ("LetOrConst BindingList" + IYA + " `;`",),
    "BindingList": series("BindingList", "LexicalBinding", IYA),
    "LexicalBinding": binding(" Initializer" + IYA + "?", " Initializer" + IYA),
    "VariableStatement": ("`var` VariableDeclarationList[+In, ?Yield, ?Await] `;`",),
    "VariableDeclarationList": series("VariableDeclarationList", "VariableDeclaration", IYA),
    "VariableDeclaration": binding(" Initializer" + IYA + "?", " Initializer" + IYA),
    "BindingPattern": ("ObjectBindingPattern" + YA, "ArrayBindingPattern" + YA),
    "ObjectBindingPattern": (
        "`{` `}`", f"`{{` BindingRestProperty{YA} `}}`", f"`{{` BindingPropertyList{YA} `}}`",
        f"`{{` BindingPropertyList{YA} `,` BindingRestProperty{YA}? `}}`",
    ),
    "ArrayBindingPattern": (
        f"`[` Elision? BindingRestElement{YA}? `]`", f"`[` BindingElementList{YA} `]`",
        f"`[` BindingElementList{YA} `,` Elision? BindingRestElement{YA}? `]`",
    ),
    "BindingRestProperty": ("`...` " + BINDING,),
    "BindingRestElement": ("`...` " + BINDING, "`...` " + PATTERN),
    "BindingPropertyList": series("BindingPropertyList", "BindingProperty"),
    "BindingElementList": series("BindingElementList", "BindingElisionElement"),
    "BindingElisionElement": ("Elision? BindingElement" + YA,),
    "BindingProperty": ("SingleNameBinding" + YA, f"PropertyName{YA} `:` BindingElement{YA}"),
    "ForDeclaration": ("LetOrConst ForBinding" + YA,),
    "ForBinding": (BINDING, PATTERN),
    "CatchParameter": (BINDING, PATTERN),
    "FunctionRestParameter": ("BindingRestElement" + YA,),
    "Declaration": ("HoistableDeclaration[?Yield, ?Await, ~Default]", "ClassDeclaration[?Yield, ?Await, ~Default]",
                    "LexicalDeclaration[+In, ?Yield, ?Await]"),
    "HoistableDeclaration": tuple(n + "[?Yield, ?Await, ?Default]" for n in
                                 ("FunctionDeclaration", "GeneratorDeclaration",
                                  "AsyncFunctionDeclaration", "AsyncGeneratorDeclaration")),
    "FunctionDeclaration": declaration("`function` ", "[~Yield, ~Await]", "FunctionBody[~Yield, ~Await]"),
    "GeneratorDeclaration": declaration("`function` `*` ", "[+Yield, ~Await]", "GeneratorBody"),
    "AsyncFunctionDeclaration": declaration("`async` " + NO_LINE + "`function` ", "[~Yield, +Await]",
                                            "AsyncFunctionBody"),
    "AsyncGeneratorDeclaration": declaration("`async` " + NO_LINE + "`function` `*` ", "[+Yield, +Await]",
                                             "AsyncGeneratorBody"),
    "ClassDeclaration": (f"`class` {BINDING} ClassTail{YA}", DEFAULT + "`class` ClassTail" + YA),
    "ImportDeclaration": ("`import` ImportClause FromClause WithClause? `;`",
                          "`import` ModuleSpecifier WithClause? `;`"),
    "ImportClause": ("ImportedDefaultBinding", "NameSpaceImport", "NamedImports",
                     "ImportedDefaultBinding `,` NameSpaceImport", "ImportedDefaultBinding `,` NamedImports"),
    "ImportedDefaultBinding": ("ImportedBinding",),
    "NameSpaceImport": ("`*` `as` ImportedBinding",),
    "NamedImports": ("`{` `}`", "`{` ImportsList `}`", "`{` ImportsList `,` `}`"),
    "ImportsList": series("ImportsList", "ImportSpecifier", ""),
    "ImportSpecifier": ("ImportedBinding", "ModuleExportName `as` ImportedBinding"),
    "ImportedBinding": ("BindingIdentifier[~Yield, +Await]",),
    "ExportDeclaration": (
        "`export` ExportFromClause FromClause WithClause? `;`", "`export` NamedExports `;`",
        "`export` VariableStatement[~Yield, +Await]", "`export` Declaration[~Yield, +Await]",
        "`export` `default` HoistableDeclaration[~Yield, +Await, +Default]",
        "`export` `default` ClassDeclaration[~Yield, +Await, +Default]",
        "`export` `default` " + LOOKAHEAD + "AssignmentExpression[+In, ~Yield, +Await] `;`",
    ),
}


# Retain property-key syntax for ContainsExpression. These three
# productions contribute no BoundNames of their own.
PROPERTY = {
    "LiteralPropertyName": ("IdentifierName", "StringLiteral", "NumericLiteral"),
    "ComputedPropertyName": ("`[` AssignmentExpression[+In, ?Yield, ?Await] `]`",),
    "PropertyName": ("LiteralPropertyName", "ComputedPropertyName" + YA),
}
KEYWORDS = {"LetOrConst": ("`let`", "`const`")}


def definition(node):
    if node in KEYWORDS or node == "LiteralPropertyName":
        return node + " :"
    if node in params.SHAPES:
        return params.definition(node)
    if node in IMPORTS:
        return node + " :"
    if node in ("LexicalDeclaration", "BindingList", "LexicalBinding", "VariableDeclarationList", "VariableDeclaration"):
        return node + "[In, Yield, Await] :"
    if node in ("HoistableDeclaration", "ClassDeclaration") or node.endswith(("GeneratorDeclaration", "FunctionDeclaration")):
        return node + "[Yield, Await, Default] :"
    return node + "[Yield, Await] :"


def source(text):
    blocks, lines = syntax_grammar.source(text, {**SHAPES, **KEYWORDS}, definition)
    # Record the keyword lines under IsConstantDeclaration, not BoundNames.
    return blocks, {n: lines[n] for n in SHAPES}


def validate(grammar):
    # ESMeta prints ∉ as <! and removes the spaces inside lookahead braces.
    notation = LOOKAHEAD.replace("∉ { ", "<! {").replace(" }]", "}]")
    adjusted = tuple(rhs.replace(LOOKAHEAD, notation) for rhs in SHAPES["ExportDeclaration"])
    syntax_grammar.definitions(enumerate(grammar.splitlines(), 1),
                               {**SHAPES, **KEYWORDS, "ExportDeclaration": adjusted}, definition)


@dataclass(frozen=True)
class Alternative:
    node: str
    index: int
    sub: int
    rhs: str
    method: str = OP

    @property
    def children(self):
        return tuple(re.findall(r"[A-Z][a-zA-Z]+", re.sub(r"`[^`]+`", "", self.rhs)))

    @property
    def target(self):
        return f"{self.node}[{self.index},{self.sub}].{self.method}"


def variants(node, shapes=None, method=OP):
    """The last optional symbol varies fastest in the ESMeta sub-index.
    Only the optional rest changes the *SDO production*. The other
    optional parts select different targets within a single algorithm.
    """
    for i, raw in enumerate(SHAPES[node] if shapes is None else shapes):
        rhs = raw.replace(LOOKAHEAD, "").replace(NO_LINE, "").removeprefix(DEFAULT)
        words = re.sub(r"\[[+?~][^\]]+\]| #\w+", "", rhs).split()
        count = sum(word.endswith("?") for word in words)
        for j, bits in enumerate(product((False, True), repeat=count)):
            choices = iter(bits)
            case, actual = [], []
            for word in words:
                if not word.endswith("?"):
                    case.append(word)
                    actual.append(word)
                    continue
                present = next(choices)
                name = word[:-1]
                if present:
                    actual.append(name)
                if name in ("BindingRestElement", "BindingRestProperty"):
                    if present:
                        case.append(name)
                else:
                    case.append(word)
            yield " ".join(case), Alternative(node, i, j, " ".join(actual), method)


def groups():
    for node in SHAPES:
        cases = {}
        for rhs, alt in variants(node):
            cases.setdefault(rhs, []).append(alt)
        # The first two export alternatives share one empty-list body.
        if node == "ExportDeclaration":
            first, second, *rest = cases
            cases = {first + " / " + second: cases[first] + cases[second], **{s: cases[s] for s in rest}}
        for rhs, targets in cases.items():
            # The export rules spell the operation out even on chains.
            # Others delegate only when *every* instance has a sole
            # child with this operation. A cover is not a refinement.
            if node != "ExportDeclaration" and all(len(t.children) == 1 and t.children[0] in SHAPES for t in targets):
                continue
            yield node + " : " + rhs, tuple(targets)


GROUPS = dict(groups())
PRODUCTIONS = {CLAUSE: {key: alts[0].target for key, alts in GROUPS.items()}}
EXPLICIT = {t.target: alts[0] for alts in GROUPS.values() for t in alts}
