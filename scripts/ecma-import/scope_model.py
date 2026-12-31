"""Compile the eight scope queries into one indexed fold of the grammar."""
from collections import Counter
from dataclasses import dataclass
import re

from bound_grammar import Alternative
import bound_model as names
from bound_model import apply
from parameter_model import indent, require
import scope_grammar as g
from scope_steps import Call, Expr, Join, Ref, SELF, Single, When, result
from source import DIRECTORY
from syntax_families import target

RULES = DIRECTORY / "scope_rules.hthr"
OUTPUT = DIRECTORY / "scopes.hthr"

NAMES = "List<JSString>"
ITEMS = "List<Scope::Item>"
RULE = {g.LN: "lex_names", g.LD: "lex_decls", g.VN: "var_names", g.VD: "var_decls",
        g.TLN: "top_lex_names", g.TLD: "top_lex_decls", g.TVN: "top_var_names", g.TVD: "top_var_decls"}
FOLD = {node: "Both" if node in g.BOTH else "Entries" for node in g.SHAPES if node not in g.SHARED}
FOLD.update(StatementList="Levels", StatementListItem="Levels", Statement="Selection", Block="BlockInfo",
            LabelledItem="Label", LabelledStatement="Label", Module="ModuleInfo")
# Reuse the existing binding trees at these leaves, including the
# projections needed for early errors on loops and catch clauses.
LEAVES = {"Declaration", "FunctionDeclaration", "VariableDeclaration", "ClassDeclaration", "HoistableDeclaration",
          "ImportDeclaration", "ForDeclaration", "ForBinding", "LexicalDeclaration", "CatchParameter"} | set(g.SHARED)
OUTPUT_TYPE = {op: NAMES if op.endswith("Names") else ITEMS for op in g.OPS}
OUTPUT_TYPE.update(BoundNames=NAMES, DeclarationPart="Part::Node")


def site(alt, op):
    if alt.node not in g.DOMAIN[op] or g.outside(op, alt):
        return None
    key = target(alt, op)
    if key in g.EXPLICIT:
        return {"target": key, "rule": g.EXPLICIT[key].target}
    child = g.delegate(op, alt)
    require(child, f"missing definition for {key}")
    return {"target": key, "delegate": child}


def routes():
    for node in g.SHAPES:
        for alt in g.variants(node):
            yield alt, {op: s for op in g.OPS if (s := site(alt, op))}


def slots(alt):
    # Count occurrences before choosing optional parts. In a switch
    # with no leading cases, the trailing CaseClauses still has ordinal 2.
    rhs = g.spelling(g.SHAPES[alt.node][alt.index])
    words = re.sub(r"`[^`]+`|\[[+?~][^\]]+\]", "", rhs).split()
    counts = Counter(w.removesuffix("?") for w in words)
    seen = Counter()
    n = sum(w.endswith("?") for w in words)
    active = []
    for w in words:
        name = w.removesuffix("?")
        seen[name] += 1
        if w.endswith("?"):
            n -= 1
            if not (alt.sub & (1 << n)):
                continue
        active.append(Ref(name, seen[name] if counts[name] > 1 else 0))
    require(tuple(r.node for r in active) == alt.children, f"inconsistent child numbering for {alt}")
    return tuple(r for r in active if r.node in FOLD or r.node in LEAVES)


def projection(node, op, x):
    """Select an answer that the grammar supplies without a guard."""
    require(node in g.DOMAIN[op], f"{op} not selected on {node}")
    if node == "VariableDeclarationList":
        return x
    if node == "ExportDeclaration":
        return f"exports({x})"
    ty = FOLD.get(node, "Entries")
    if op in (g.TLN, g.TLD, g.TVN, g.TVD):
        require(ty in ("Levels", "Label"), f"unguarded top-level query on {node}")
        x += ".top"
        ty = "Both" if ty == "Levels" else "Entries"
    elif ty in ("Label", "Levels"):
        x += ".ordinary"
        ty = "Both"
    if ty == "Both":
        x += ".lexical" if op in (g.LN, g.LD, g.TLN, g.TLD) else ".variable"
    elif ty == "Selection":
        x += ".variable()"
    elif ty == "BlockInfo":
        require(op != g.LD, "lexical declarations require a nonempty block")
        if op != g.LN:
            x += ".variable"
    else:
        require(ty == "Entries", f"invalid projection on {node}")
    return x + (".names" if OUTPUT_TYPE[op] == NAMES else ".declarations")


@dataclass(frozen=True)
class Argument:
    ref: Ref
    name: str
    type: str
    optional: bool


def arguments(group, op):
    # Require the same argument layout for all targets of a block.
    # A nonterminal allowed to be absent will need a presence test.
    rows = [slots(a) for a in group]
    full = max(rows, key=len)
    for i, ref in enumerate(full):
        node = ref.node
        if node in FOLD:
            ty = "Scope::" + FOLD[node]
        elif node == "VariableDeclarationList" and op == g.VD:
            ty = ITEMS
        else:
            ty = "Names::" + node
        optional = any(ref not in r for r in rows)
        if optional:
            ty = f"Option<{ty}>"
        yield Argument(ref, "xyz"[i], ty, optional)


MATCH = {("Declaration", "HoistableDeclaration"): "DeclareHoistable",
         ("Statement", "LabelledStatement"): "Labelled",
         ("ExportDeclaration", "VariableStatement"): "ExportVar"}


class Compiler:
    def __init__(self, group, op):
        self.group = group
        self.op = op
        self.args = {a.ref: a for a in arguments(group, op)}
        self.used = set()
        self.variable_query = False

    def lookup(self, base, refined, optional=False):
        if base in refined:
            require(not optional, "second test of an already present child")
            return refined[base]
        arg = self.args.get(base)
        require(arg and arg.optional == optional, f"missing, ambiguous or unguarded {base}")
        self.used.add(base)
        return arg.name

    def call(self, expr, refined):
        node, op = expr.base.node, expr.op
        x = self.lookup(expr.base, refined)
        if op == "BoundNames":
            require(node in names.LAYOUT and node in LEAVES, f"invalid BoundNames receiver {node}")
            return f"Names::{names.function(node)}({x})"
        if op == "DeclarationPart":
            require(node in ("Declaration", "HoistableDeclaration"), "invalid DeclarationPart receiver")
            return f"Part::{names.function(node)}({x})"
        if node == "Statement" and op in (g.TVN, g.TVD):
            # This is the one permitted implicit top-level Statement
            # call. Matching its sole child justifies the delegation.
            require(Ref("LabelledStatement") in refined, "unguarded top-level Statement")
            return projection("LabelledStatement", op, refined[Ref("LabelledStatement")])
        if node == "VariableStatement":
            require(expr.base in refined, "expected a variable export")
            self.variable_query = True
            x = f"query({x})"
        if node == "VariableDeclarationList":
            require(self.op == g.VD, "wrong variable-list argument type")
        return projection(node, op, x)

    def single(self, item, refined):
        if isinstance(item, Call):
            inner = self.emit(item, "Part::Node", refined)
            return f"Inner({inner})"
        if item == SELF:
            require(all(a.node == "ExportDeclaration" and a.index == 6 for a in self.group),
                    "this ExportDeclaration must be a default expression")
            return "DefaultExport"
        require(isinstance(item, Ref), "expected a parse node")
        x = self.lookup(item, refined)
        if item.node == "FunctionDeclaration":
            return f"Inner(Function({x}))"
        if item.node == "ClassDeclaration":
            return f"Inner(Class({x}))"
        tag = {"Declaration": "Whole", "VariableDeclaration": "Variable", "ForBinding": "Iteration"}.get(item.node)
        require(tag, f"invalid declaration node {item.node}")
        return f"{tag}({x})"

    def emit(self, expr, ty, refined):
        if isinstance(expr, Call):
            require(OUTPUT_TYPE.get(expr.op) == ty, f"expected {ty} from {expr.op}")
            return self.call(expr, refined)
        if isinstance(expr, Single):
            require(ty == ITEMS, "expected a singleton node list")
            return "[" + self.single(expr.item, refined) + "]"
        if isinstance(expr, Join):
            require(ty in (NAMES, ITEMS), "expected a list result")
            if not expr.items:
                return "[]"
            args = [self.emit(i, ty, refined) for i in expr.items]
            return " ++ ".join(f"({v})" if v.startswith("match ") else v for v in args)
        require(isinstance(expr, When) and not refined, "unsupported scope condition")
        base = expr.base
        x = self.lookup(base, refined, optional=not expr.child)
        if expr.child:
            tag = MATCH.get((base.node, expr.child))
            require(tag, "unsupported grammar test")
            child = Ref(expr.child)
        else:
            tag, child = "Some", base
        body = self.emit(expr.yes, ty, {child: "inside"})
        fallback = self.emit(expr.no, ty, {})
        argument = "inside" if re.search(r"\binside\b", body) else "_"
        return f"match {x} {{\n" + indent(f"{tag}({argument}) => {body},\n_ => {fallback},") + "\n}"


def snake(node):
    return re.sub(r"(?<!^)(?=[A-Z])", "_", node).lower()


@dataclass(frozen=True)
class Branch:
    alt: Alternative
    expr: Expr
    args: tuple[Argument, ...]
    query: bool
    body: str

    @property
    def name(self):
        a = self.alt
        return f"Scope::{RULE[a.method]}_{snake(a.node)}_{a.index}_{a.sub}"

    @property
    def params(self):
        params = [a.name + ": " + a.type for a in self.args]
        if self.query:
            params.append("query: Names::VariableStatement → Scope::Entries")
        return params

    def emit(self):
        head = f"fn {apply(self.name, self.params)} → {OUTPUT_TYPE[self.alt.method]}"
        if len(head) + 2 > 120:
            args = indent(",\n".join(self.params) + ",")
            head = f"fn {self.name}(\n{args}\n) → {OUTPUT_TYPE[self.alt.method]}"
        if "\n" not in self.body and len(head) + len(self.body) < 111:
            return head + " { " + self.body + " }"
        return head + " {\n" + indent(self.body) + "\n}"


def compile_rule(group, op, expr):
    compiler = Compiler(group, op)
    body = compiler.emit(expr, OUTPUT_TYPE[op], {})
    args = tuple(a for a in compiler.args.values() if a.ref in compiler.used)
    return Branch(group[0], expr, args, compiler.variable_query, body)


def read(rule):
    op = g.METHOD[rule.clause]
    return compile_rule(g.GROUPS[op][rule.production], op, result(rule.steps, {})), {}


# Keep expression presence and all source alternatives distinguishable.
# The three for-head optionals are ordered initializer, test, update.
TAGS = {
    "Statement": ("AsBlock AsVariable Empty Expression AsIf AsBreakable Continue Break Return AsWith "
                  "AsLabel Throw AsTry Debugger"),
    "BreakableStatement": "Loop Switch",
    "BlockStatement": "Braces",
    "Block": "EmptyBlock NonemptyBlock",
    "StatementList": "One Add",
    "StatementListItem": "Stmt Decl",
    "IfStatement": "IfElse IfThen",
    "IterationStatement": "DoLoop WhileLoop ForLoop EachLoop",
    "DoWhileStatement": "DoWhile",
    "WhileStatement": "While",
    "ForStatement": ("ForEmpty ForUpdate ForTest ForTestUpdate ForInit ForInitUpdate ForInitTest ForInitTestUpdate "
                     "ForVar ForVarUpdate ForVarTest ForVarTestUpdate ForLex ForLexUpdate ForLexTest ForLexTestUpdate"),
    "ForInOfStatement": "ForIn VarIn LexIn ForOf VarOf LexOf AwaitOf AwaitVarOf AwaitLexOf",
    "WithStatement": "With",
    "SwitchStatement": "On",
    "CaseBlock": "NoCases Cases OnlyDefault DefaultFirst DefaultLast DefaultBetween",
    "CaseClauses": "OneCase AddCase",
    "CaseClause": "EmptyCase Case",
    "DefaultClause": "EmptyDefault Default",
    "LabelledStatement": "LabelOf",
    "LabelledItem": "Nested LabelFunction",
    "TryStatement": "TryCatch TryFinally TryBoth",
    "Catch": "CatchWith CatchAlone",
    "Finally": "Always",
    "FunctionBody": "Function",
    "FunctionStatementList": "EmptyBody Body",
    "ConciseBody": "ArrowExpression ArrowBlock",
    "GeneratorBody": "Generator",
    "AsyncGeneratorBody": "AsyncGenerator",
    "ClassStaticBlockBody": "StaticBlock",
    "ClassStaticBlockStatementList": "EmptyStatic Static",
    "AsyncFunctionBody": "AsyncFunction",
    "AsyncConciseBody": "AsyncExpression AsyncBlock",
    "Script": "EmptyScript ScriptOf",
    "ScriptBody": "ScriptList",
    "Module": "EmptyModule ModuleOf",
    "ModuleBody": "ModuleList",
    "ModuleItemList": "OneModuleItem AddModuleItem",
    "ModuleItem": "Import Export Local",
}


def constructors(node):
    alts = g.variants(node)
    if node in g.SHARED:
        for alt, (original, tag, fields) in zip(alts, names.constructors(node), strict=True):
            require(alt.rhs == original.rhs and tuple(r.node for r in slots(alt)) == tuple(fields.values()),
                    f"changed binding projection for {node}")
            yield alt, tag, slots(alt)
    else:
        for alt, tag in zip(alts, TAGS[node].split(), strict=True):
            yield alt, tag, slots(alt)


def syntax():
    require(TAGS.keys() == FOLD.keys(), "missing scope grammar constructor")
    kinds, trees, values = [], [], []
    for node, ty in FOLD.items():
        kinds.append(node + ",")
        values.append(f"{node} => {ty},")
        for _, tag, refs in constructors(node):
            fields = []
            for ref, x in zip(refs, "xyz"):
                t = f"Tree({ref.node})" if ref.node in FOLD else "Names::" + ref.node
                fields.append(f"{x}: {t}")
            trees.append(f"{apply(tag, fields)}: Tree({node}),")
    return ("inductive Kind {\n" + indent("\n".join(kinds)) + "\n}\n\n"
            "inductive Tree: Kind → Sort {\n" + indent("\n".join(trees)) + "\n}\n\n"
            "fn Result(k: Kind) → Sort {\n    match k {\n" + indent(indent("\n".join(values))) + "\n    }\n}")


def argument(fields, ref, op):
    value = fields[ref]
    if ref.node == "VariableDeclarationList" and op == g.VD:
        return f"variables({value})"
    if ref.node == "VariableStatement":
        return f"variable_statement({value})"
    return value


def dispatch_call(op, method, fields, branches):
    if "delegate" in method:
        node = method["delegate"]
        ref = Ref(node)
        return projection(node, op, argument(fields, ref, op))
    rule = branches[method["rule"]]
    args = []
    for arg in rule.args:
        if arg.ref not in fields:
            require(arg.optional, f"missing argument for {method['target']}")
            args.append("None")
        else:
            x = argument(fields, arg.ref, op)
            args.append(f"Some({x})" if arg.optional else x)
    if rule.query:
        args.append("variable_statement")
    return apply(rule.name.removeprefix("Scope::"), args)


def pair(x, y):
    line = f"⟨{x}, {y}⟩"
    if len(line) <= 90 and "\n" not in line:
        return line
    return "⟨\n" + indent(x + ",\n" + y + ",") + "\n⟩"


def combine(alt, fields, branches):
    node = alt.node
    pending = {op: method for op in g.OPS if (method := site(alt, op))}

    def get(op):
        return dispatch_call(op, pending.pop(op), fields, branches)

    def maybe(op):
        if op not in pending:
            require(g.outside(op, alt), f"missing result for {op} on {node}")
            return "None"
        return f"Some({get(op)})"

    def var():
        return pair(get(g.VN), get(g.VD))

    def ordinary():
        return pair(pair(get(g.LN), get(g.LD)), var())

    def top_var():
        return pair(get(g.TVN), get(g.TVD))

    ty = FOLD.get(node)
    if node == "VariableDeclarationList":
        value = get(g.VD)
    elif node == "ExportDeclaration":
        value = get(g.LD)
    elif ty == "Levels":
        value = pair(ordinary(), pair(pair(get(g.TLN), get(g.TLD)), top_var()))
    elif ty == "Label":
        value = pair(ordinary(), top_var())
    elif ty == "Selection":
        if g.TVN in pending:
            # One child supplies all four answers. Retain its lexical
            # information for the grammar test in StatementListItem.
            require(pending.keys() == {g.VN, g.VD, g.TVN, g.TVD}
                    and all(s.get("delegate") == "LabelledStatement" for s in pending.values()),
                    "unexpected labelled Statement dispatch")
            pending.clear()
            value = "Labelled(" + fields[Ref("LabelledStatement")] + ")"
        else:
            value = "Ordinary(" + var() + ")"
    elif ty == "BlockInfo":
        value = f"⟨{get(g.LN)}, {maybe(g.LD)}, {var()}⟩"
    elif ty == "ModuleInfo":
        value = pair(pair(maybe(g.LN), get(g.LD)), pair(maybe(g.VN), get(g.VD)))
    elif ty == "Both":
        value = ordinary()
    else:
        require(node == "VariableStatement" or ty == "Entries", "unknown scope result")
        value = var()
    require(not pending, f"unused results at {node}")
    return value


def arm(alt, tag, refs, branches):
    require(len(refs) <= 3, "unexpected number of scope arguments")
    fields = dict(zip(refs, "xyz"))
    value = combine(alt, fields, branches)
    args, folded = [], []
    for ref, x in fields.items():
        used = x if re.search(rf"\b{x}\b", value) else "_"
        if ref.node in FOLD:
            folded.append(used)
            args.append("_")
        else:
            args.append(used)
    pattern = apply(tag, args)
    if folded:
        pattern += " with (" + ", ".join(folded) + ")"
    sep = " => "
    if "\n" not in value and len(pattern) + len(value) > 98:
        sep, value = " =>\n", indent(value)
    return pattern + sep + value + ","


SHARED = {"VariableDeclarationList": ("variables", "List<Item>"),
          "VariableStatement": ("variable_statement", "Entries"),
          "ExportDeclaration": ("exports", "List<Item>")}


def functions(rules):
    branches = {}
    for rule in rules:
        branch, _ = read(rule)
        require(rule.name == branch.alt.target and rule.name not in branches, f"wrong or repeated {rule.name}")
        branches[rule.name] = branch
    require(branches.keys() == {a.target for a in g.EXPLICIT.values()}, "incomplete set of scope rules")

    parts = {}
    for node in (*SHARED, *FOLD):
        arms = "\n".join(arm(a, tag, refs, branches) for a, tag, refs in constructors(node))
        if node in SHARED:
            name, ty = SHARED[node]
            arms = f"fn {name}(tree: Names::{node}) → {ty} {{\n    match tree {{\n" + indent(indent(arms)) + "\n    }\n}"
            parts[node] = indent(arms)
        else:
            parts[node] = indent(indent(indent(arms)))
    return parts


def dispatch(rules):
    parts = functions(rules)
    shared = "\n\n".join(parts[n] for n in SHARED)
    fold = "\n".join(parts[n] for n in FOLD)
    return ("namespace Scope {\n" + shared + "\n\n" + indent(syntax()) + "\n\n"
            "    fn fold({ k: Kind }, tree: Tree(k)) → Result(k) {\n        match tree {\n" + fold + "\n        }\n    }\n}")
