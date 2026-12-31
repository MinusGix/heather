"""Scope queries in the main ECMAScript grammar, excluding Annex B.

Keep the flags and lookahead in the source contract. The rules operate
on concrete alternatives, including the positions of absent optionals.
"""
from dataclasses import replace
import re

import bound_grammar as bindings
import syntax_grammar

TESTS = {"<emu-grammar>Statement : LabelledStatement</emu-grammar>": ("Statement", "LabelledStatement"),
         "<emu-grammar>Declaration : HoistableDeclaration</emu-grammar>": ("Declaration", "HoistableDeclaration")}
LN, LD = "LexicallyDeclaredNames", "LexicallyScopedDeclarations"
VN, VD = "VarDeclaredNames", "VarScopedDeclarations"
TLN, TLD, TVN, TVD = ("TopLevel" + op for op in (LN, LD, VN, VD))
OPS = LN, LD, VN, VD, TLN, TLD, TVN, TVD
METHOD = {"sec-static-semantics-" + op.lower(): op for op in OPS}
HEADERS = {c: f"Static Semantics: {op} ( ): a List of " + ("Strings" if op.endswith("Names") else "Parse Nodes")
           for c, op in METHOD.items()}

YA = bindings.YA
YAR = "[?Yield, ?Await, ?Return]"
EXPR = "Expression[+In, ?Yield, ?Await]"
TEST = f"`(` {EXPR} `)`"
STMT = "Statement" + YAR
TAIL = f"{EXPR}? `;` {EXPR}? `)` {STMT}"
LIST = "StatementList" + YAR
CLAUSES = "CaseClauses" + YAR
BLOCK = "Block" + YAR
NO_LET = "[lookahead != `let` `[`] "
NO_ASYNC = "[lookahead ∉ { `let`, `async` `of` }] "
NO_AWAIT_LET = "[lookahead != `let`] "
SHARED = ("VariableStatement", "VariableDeclarationList", "ExportDeclaration")


def for_in_of(extended=False):
    for await_, head, exclude in (("", "in", NO_LET), ("", "of", NO_ASYNC), ("`await` ", "of", NO_AWAIT_LET)):
        start = ("[+Await] " if await_ else "") + "`for` " + await_ + "`(` "
        end = f" `{head}` " + ("" if head == "in" else "Assignment") + EXPR + " `)` " + STMT
        flags = "[?Yield, ?Await, +Pattern]" if extended else YA
        decl = "ForDeclaration" + YA
        if extended:
            decl = ("ForDeclaration[?Yield, ?Await, ~Using]" if head == "in" else
                    "[lookahead != `using` `of`] ForDeclaration[?Yield, ?Await, +Using]")
        for left in (exclude + "LeftHandSideExpression" + YA, "`var` ForBinding" + flags, decl):
            yield start + left + end


STATEMENTS = {
    "Statement": (
        "BlockStatement" + YAR, "VariableStatement" + YA, "EmptyStatement", "ExpressionStatement" + YA,
        "IfStatement" + YAR, "BreakableStatement" + YAR, "ContinueStatement" + YA, "BreakStatement" + YA,
        "[+Return] ReturnStatement" + YA, "WithStatement" + YAR, "LabelledStatement" + YAR, "ThrowStatement" + YA,
        "TryStatement" + YAR, "DebuggerStatement",
    ),
    "BreakableStatement": ("IterationStatement" + YAR, "SwitchStatement" + YAR),
    "BlockStatement": (BLOCK,),
    "Block": ("`{` " + LIST + "? `}`",),
    "StatementList": ("StatementListItem" + YAR, LIST + " StatementListItem" + YAR),
    "StatementListItem": (STMT, "Declaration" + YA),
    "IfStatement": (f"`if` {TEST} {STMT} `else` {STMT}", f"`if` {TEST} {STMT} [lookahead != `else`]"),
    "IterationStatement": tuple(n + "Statement" + YAR for n in ("DoWhile", "While", "For", "ForInOf")),
    "DoWhileStatement": (f"`do` {STMT} `while` {TEST} `;`",),
    "WhileStatement": (f"`while` {TEST} {STMT}",),
    "ForStatement": (
        f"`for` `(` {NO_LET}Expression[~In, ?Yield, ?Await]? `;` {TAIL}",
        f"`for` `(` `var` VariableDeclarationList[~In, ?Yield, ?Await] `;` {TAIL}",
        f"`for` `(` LexicalDeclaration[~In, ?Yield, ?Await] {TAIL}",
    ),
    "ForInOfStatement": tuple(for_in_of()),
    "WithStatement": (f"`with` {TEST} {STMT}",),
    "SwitchStatement": (f"`switch` {TEST} CaseBlock{YAR}",),
    "CaseBlock": ("`{` " + CLAUSES + "? `}`", "`{` " + CLAUSES + "? DefaultClause" + YAR + " " + CLAUSES + "? `}`"),
    "CaseClauses": ("CaseClause" + YAR, CLAUSES + " CaseClause" + YAR),
    "CaseClause": (f"`case` {EXPR} `:` {LIST}?",),
    "DefaultClause": (f"`default` `:` {LIST}?",),
    "LabelledStatement": (f"LabelIdentifier{YA} `:` LabelledItem{YAR}",),
    "LabelledItem": (STMT, "FunctionDeclaration[?Yield, ?Await, ~Default]"),
    "TryStatement": (f"`try` {BLOCK} Catch{YAR}", f"`try` {BLOCK} Finally{YAR}",
                     f"`try` {BLOCK} Catch{YAR} Finally{YAR}"),
    "Catch": (f"`catch` `(` CatchParameter{YA} `)` {BLOCK}", f"`catch` {BLOCK}"),
    "Finally": (f"`finally` {BLOCK}",),
}

BODIES = {
    "FunctionBody": ("FunctionStatementList" + YA,),
    "FunctionStatementList": ("StatementList[?Yield, ?Await, +Return]?",),
    "ConciseBody": ("[lookahead != `{`] ExpressionBody[?In, ~Await]", "`{` FunctionBody[~Yield, ~Await] `}`"),
    "GeneratorBody": ("FunctionBody[+Yield, ~Await]",),
    "AsyncGeneratorBody": ("FunctionBody[+Yield, +Await]",),
    "ClassStaticBlockBody": ("ClassStaticBlockStatementList",),
    "ClassStaticBlockStatementList": ("StatementList[~Yield, +Await, ~Return]?",),
    "AsyncFunctionBody": ("FunctionBody[~Yield, +Await]",),
    "AsyncConciseBody": ("[lookahead != `{`] ExpressionBody[?In, +Await]", "`{` AsyncFunctionBody `}`"),
    "Script": ("ScriptBody?",),
    "ScriptBody": ("StatementList[~Yield, ~Await, ~Return]",),
    "Module": ("ModuleBody?",),
    "ModuleBody": ("ModuleItemList",),
    "ModuleItemList": ("ModuleItem", "ModuleItemList ModuleItem"),
    "ModuleItem": ("ImportDeclaration", "ExportDeclaration", "StatementListItem[~Yield, +Await, ~Return]"),
}
SHAPES = {**STATEMENTS, **BODIES, **{n: bindings.SHAPES[n] for n in SHARED}}


def definition(node):
    if node in SHARED:
        return bindings.definition(node)
    if node in STATEMENTS:
        return node + "[Yield, Await, Return] :"
    if node in ("FunctionBody", "FunctionStatementList"):
        return node + "[Yield, Await] :"
    if node.endswith("ConciseBody"):
        return node + "[In] :"
    return node + " :"


def source(text, extended=False):
    shapes = SHAPES
    if extended:
        import bound_draft
        shapes = {**SHAPES, "ForInOfStatement": tuple(for_in_of(True)),
                  "ExportDeclaration": bound_draft.SHAPES["ExportDeclaration"]}
    return syntax_grammar.source(text.partition("<emu-annex ")[0], shapes, definition)


def validate(grammar):
    def notation(s):
        s = re.sub(r"\[lookahead != (.*?)\]", r"[lookahead <! {\1}]", s)
        return s.replace("∉ { ", "<! {").replace(" }]", "}]")

    shapes = {n: tuple(map(notation, v)) for n, v in SHAPES.items()}
    main = grammar.partition("<Productions for Web>")[0]
    syntax_grammar.definitions(enumerate(main.splitlines(), 1), shapes, definition)


def spelling(rhs):
    # The ExportDeclaration restriction has its own nested annotation.
    return re.sub(r"\[lookahead [^\]]+\] ?", "", rhs.replace(bindings.LOOKAHEAD, ""))


def cases(node, method=""):
    shapes = tuple(map(spelling, SHAPES[node]))
    for case, alt in bindings.variants(node, shapes, method):
        if node in ("Block", "FunctionStatementList", "ClassStaticBlockStatementList", "Script", "Module") or (
                node == "CaseBlock" and alt.index == 0):
            if not alt.rhs:
                alt = replace(alt, rhs="[empty]")
            case = alt.rhs
        yield case, alt


def variants(node):
    for _, alt in cases(node):
        yield alt


# Shared receivers have a lexical and a variable view. Only a short
# prefix of the statement grammar has a separate top-level view.
BOTH = set(BODIES) | {"Block", "StatementList", "StatementListItem", "CaseBlock", "CaseClauses", "CaseClause",
                      "DefaultClause", "LabelledStatement", "LabelledItem"}
TOP = {"StatementList", "StatementListItem"}
LABELS = {"LabelledStatement", "LabelledItem", "Statement"}
VAR = set(STATEMENTS) | set(BODIES) | {"VariableStatement"}
DOMAIN = {LN: BOTH, LD: BOTH | {"ExportDeclaration"}, VN: VAR, VD: VAR | {"VariableDeclarationList"},
          TLN: TOP, TLD: TOP, TVN: TOP | LABELS, TVD: TOP | LABELS}


# Most single-child productions are implicit. These ones are explicit,
# either to change the query on entry to a body, to handle labelled
# statements, or to spell out delegation in a module.
def explicit_chain(op, node, case):
    if case == "StatementList" and node in ("ClassStaticBlockStatementList", "FunctionStatementList", "ScriptBody"):
        return True
    if op == LN and node == "ModuleItem" and case == "StatementListItem":
        return True
    return op in (TVN, TVD) and node in ("StatementListItem", "LabelledItem") and case == "Statement"


def delegate(op, alt):
    if len(alt.children) == 1 and alt.children[0] in DOMAIN[op]:
        return alt.children[0]


def outside(op, alt):
    # The only top-level query on Statement is guarded by the label
    # test. The empty alternatives here have no applicable rule.
    return ((op in (TVN, TVD) and alt.node == "Statement" and alt.rhs != "LabelledStatement")
            or (op in (LN, VN) and alt.node == "Module" and not alt.children)
            or (op == LD and alt.node == "Block" and not alt.children))


def block_key(alt):
    # The same rule can cover several grammar alternatives.
    if alt.node == "Statement":
        return 0
    if alt.node == "ForInOfStatement":
        return int("ForBinding" in alt.children)
    if alt.node == "ExportDeclaration" and alt.index < 3:
        return 0
    return alt.index, alt.sub


def groups(op):
    for node in SHAPES:
        if node not in DOMAIN[op]:
            continue
        by_rhs = {}
        for case, alt in cases(node, op):
            if not outside(op, alt):
                by_rhs.setdefault(case, []).append(alt)
        # A rule with '?' supplies all variants together. Do not
        # delegate a single instance of it, e.g. a lone DefaultClause.
        blocks = {}
        for case, alts in by_rhs.items():
            if all(delegate(op, a) for a in alts) and not explicit_chain(op, node, case):
                continue
            blocks.setdefault(block_key(alts[0]), {})[case] = alts
        for block in blocks.values():
            yield node + " : " + " / ".join(block), tuple(a for group in block.values() for a in group)


GROUPS = {op: dict(groups(op)) for op in OPS}
PRODUCTIONS = {c: {prod: group[0].target for prod, group in GROUPS[op].items()} for c, op in METHOD.items()}
EXPLICIT = {a.target: group[0] for op in OPS for group in GROUPS[op].values() for a in group}
