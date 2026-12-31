"""Check the explicit resource management extension on common parse trees.

Compare the concrete RHSs rather than carrying production indices across
editions. Eight definitions change, including two optional commas.
"""
import re

import bound_grammar as g
import syntax_grammar
from parameter_grammar import normalize

USING = ("UsingDeclaration : `using` BindingList `;` / AwaitUsingDeclaration : / "
         "CoverAwaitExpressionAndAwaitUsingDeclarationHead BindingList `;`")
LOOK = "[lookahead ∉ { `using`, `await` }] "
SHAPES = {
    **g.SHAPES,
    "LexicalDeclaration": (
        "LetOrConst BindingList[?In, ?Yield, ?Await, +Pattern] `;`",
        "UsingDeclaration" + g.IYA, "[+Await] AwaitUsingDeclaration[?In, ?Yield]",
    ),
    "UsingDeclaration": ("`using` " + g.NO_LINE + "BindingList[?In, ?Yield, ?Await, ~Pattern] `;`",),
    "AwaitUsingDeclaration": ("CoverAwaitExpressionAndAwaitUsingDeclarationHead[?Yield] " + g.NO_LINE
                              + "BindingList[?In, ?Yield, +Await, ~Pattern] `;`",),
    "BindingList": g.series("BindingList", "LexicalBinding", "[?In, ?Yield, ?Await, ?Pattern]"),
    "LexicalBinding": (g.SHAPES["LexicalBinding"][0], "[+Pattern] " + g.SHAPES["LexicalBinding"][1]),
    "ForDeclaration": (
        "LetOrConst ForBinding[?Yield, ?Await, +Pattern]",
        "[+Using] `using` " + g.NO_LINE + "ForBinding[?Yield, ?Await, ~Pattern]",
        "[+Using, +Await] `await` " + g.NO_LINE + "`using` " + g.NO_LINE + "ForBinding[?Yield, +Await, ~Pattern]",
    ),
    "ForBinding": (g.BINDING, "[+Pattern] " + g.PATTERN),
    "ExportDeclaration": tuple(rhs.replace("`export` Declaration", "`export` " + LOOK + "Declaration")
                               for rhs in g.SHAPES["ExportDeclaration"]),
    "ObjectBindingPattern": (
        *g.SHAPES["ObjectBindingPattern"][:2],
        f"`{{` BindingPropertyList{g.YA} `,`? `}}`",
        f"`{{` BindingPropertyList{g.YA} `,` BindingRestProperty{g.YA} `}}`",
    ),
    "NamedImports": ("`{` `}`", "`{` ImportsList `,`? `}`"),
}
EXTRA = {
    ("LexicalDeclaration", "UsingDeclaration"), ("LexicalDeclaration", "AwaitUsingDeclaration"),
    ("UsingDeclaration", "`using` BindingList `;`"),
    ("AwaitUsingDeclaration", "CoverAwaitExpressionAndAwaitUsingDeclarationHead BindingList `;`"),
    ("ForDeclaration", "`using` ForBinding"), ("ForDeclaration", "`await` `using` ForBinding"),
}


def definition(node):
    return {
        "ForBinding": "ForBinding[Yield, Await, Pattern] :",
        "ForDeclaration": "ForDeclaration[Yield, Await, Using] :",
        "BindingList": "BindingList[In, Yield, Await, Pattern] :",
        "LexicalBinding": "LexicalBinding[In, Yield, Await, Pattern] :",
        "UsingDeclaration": "UsingDeclaration[In, Yield, Await] :",
        "AwaitUsingDeclaration": "AwaitUsingDeclaration[In, Yield] :",
    }.get(node, g.definition(node))


def check(text):
    syntax_grammar.source(text, {**SHAPES, **g.KEYWORDS}, definition)
    common = {(n, alt.rhs) for n in g.SHAPES for _, alt in g.variants(n)}
    actual = [(n, alt.rhs) for n, shapes in SHAPES.items()
              for _, alt in g.variants(n, [rhs.replace(LOOK, "") for rhs in shapes])]
    if len(actual) != len(set(actual)) or set(actual) != common | EXTRA:
        raise ValueError("unexpected draft BoundNames dispatch")


def extension(clause, op=g.OP):
    groups = [m for m in re.finditer(r"<emu-grammar>(.*?)</emu-grammar>\s*<emu-alg>(.*?)</emu-alg>",
                                     clause, re.S) if normalize(m[1]) == USING]
    if not groups:
        return False
    result = {g.OP: "the BoundNames of |BindingList|", "IsConstantDeclaration": "*true*"}[op]
    if len(groups) != 1 or groups[0][2].strip() != f"1. Return {result}.":
        raise ValueError(f"changed {op} of using declarations")
    return True


# Both new explicit rules return the names of their BindingList.
# Both for-heads are chains with ForBinding as their only child.
PROOF = """// BoundNames checked on common trees and six additional alternatives.
theorem candidate_using(xs: List<JSString>): xs = Names::lex_decl_0_0(xs) { Refl() }

theorem candidate_using_for(xs: List<JSString>): xs = Names::for_decl_0_0(xs) { Refl() }

theorem candidate_using_constant: true = Constant::keyword_1_0 { Refl() }"""
