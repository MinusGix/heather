"""Compile BoundNames into rules and a typed fold of the binding grammar."""
from dataclasses import dataclass
import re

import bound_grammar as g
from parameter_grammar import REFINED
from parameter_model import indent, require
from source import DIRECTORY, PARAMETER

RULES = DIRECTORY / "bound_rules.hthr"
OUTPUT = DIRECTORY / "bound_names.hthr"
# Function name and constructor names in grammar order. Argument types
# come from the grammar, independently of which children the rule reads.
LAYOUT = {
    "BindingIdentifier": "identifier Id YieldId AwaitId",
    "SingleNameBinding": "single PlainBinding DefaultBinding",
    "BindingElement": "element NameElement PatternElement DefaultElement",
    "BindingPattern": "pattern ObjectPattern ArrayPattern",
    "ObjectBindingPattern": "object_pattern EmptyObject ObjectRest Properties CommaProperties PropertiesRest",
    "ArrayBindingPattern": ("array_pattern EmptyArray ArrayRest Holes HolesRest Elements CommaElements "
                            "ElementsRest ElementsHoles ElementsHolesRest"),
    "BindingRestElement": "rest RestName RestPattern",
    "BindingRestProperty": "rest_property RestProperty",
    "BindingPropertyList": "properties OneProperty AddProperty",
    "BindingProperty": "binding_property Shorthand Keyed",
    "BindingElementList": "elements OneElement AddElement",
    "BindingElisionElement": "elided AtIndex AfterHoles",
    "FunctionRestParameter": "end FinalParameter",
    "FormalParameter": "formal Formal",
    "FormalParameterList": "series OneFormal AddFormal",
    "FormalParameters": "formals NoFormals JustRest Formals CommaFormals FormalsRest",
    "UniqueFormalParameters": "unique Unique",
    "PropertySetParameterList": "setter SetParameter",
    "ArrowFormalParameters": "head Parens",
    "ArrowParameters": "arrow ShortArrow ArrowGroup",
    "AsyncArrowBindingIdentifier": "async_id AsyncId",
    "AsyncArrowHead": "async_head AsyncHead",
    "CoverCallExpressionAndAsyncArrowHead": "async_cover RefinedCall",
    "ForBinding": "for_binding ForName ForPattern",
    "ForDeclaration": "for_decl ForDecl",
    "CatchParameter": "catch_param CatchName CatchPattern",
    "LexicalBinding": "lexical LexName LexInit LexPattern",
    "BindingList": "bindings OneBinding AddBinding",
    "LexicalDeclaration": "lex_decl LexDecl",
    "VariableDeclaration": "variable VarName VarInit VarPattern",
    "VariableDeclarationList": "variables OneVariable AddVariable",
    "VariableStatement": "statement VarStatement",
    "FunctionDeclaration": "function_decl NamedFunction UnnamedFunction",
    "GeneratorDeclaration": "generator NamedGenerator UnnamedGenerator",
    "AsyncFunctionDeclaration": "async_decl NamedAsync UnnamedAsync",
    "AsyncGeneratorDeclaration": "async_generator NamedAsyncGen UnnamedAsyncGen",
    "ClassDeclaration": "class_decl NamedClass UnnamedClass",
    "HoistableDeclaration": "hoistable HoistFunction HoistGenerator HoistAsync HoistAsyncGen",
    "Declaration": "declaration DeclareHoistable DeclareClass DeclareLexical",
    "ImportedBinding": "imported ImportName",
    "ImportedDefaultBinding": "imported_default ImportDefault",
    "NameSpaceImport": "star NamespaceAlias",
    "ImportSpecifier": "specifier DirectImport AliasImport",
    "ImportsList": "imports OneImport AddImport",
    "NamedImports": "named EmptyImports SomeImports CommaImports",
    "ImportClause": "clause DefaultOnly StarOnly NamedOnly DefaultStar DefaultNamed",
    "ImportDeclaration": "import_decl ImportFrom ImportWith SideEffect SideEffectWith",
    "ExportDeclaration": ("export_decl ExportFrom ExportWith ExportNamed ExportVar ExportDecl "
                          "DefaultHoistable DefaultClass DefaultExpression"),
}
# Only the syntax of the property name is kept. Nothing here
# evaluates the key, an initializer or the input value.
KEY_LAYOUT = {
    "LiteralPropertyName": "IdentifierKey StringKeyName NumberKeyName",
    "ComputedPropertyName": "ExpressionKey",
    "PropertyName": "StaticName DynamicName",
}
IDENT = "Identifier"
NAMES = "List<JSString>"


def function(node):
    return LAYOUT[node].split()[0]


def children(alt):
    """Keep every child with BoundNames, including parameters of a
    declaration, and the keyword shared with IsConstantDeclaration.
    A cover carries its successfully refined production.
    """
    if alt.node in REFINED:
        return (REFINED[alt.node],)
    return tuple(REFINED.get(c, c) for c in alt.children if c in LAYOUT or c in REFINED
                 or c in g.KEYWORDS or c in g.PROPERTY or c == IDENT)


def apply(name, args):
    return name + "(" + ", ".join(args) + ")" if args else name


@dataclass(frozen=True)
class Branch:
    alt: g.Alternative
    deps: tuple[str, ...]
    expression: str

    @property
    def name(self):
        return f"Names::{function(self.alt.node)}_{self.alt.index}_{self.alt.sub}"

    @property
    def arguments(self):
        return tuple("value" if n == IDENT else function(n) + "_names" for n in self.deps)

    @property
    def parameters(self):
        return tuple(arg + ": " + ("JSString" if dep == IDENT else NAMES)
                     for arg, dep in zip(self.arguments, self.deps, strict=True))

    def emit(self):
        args = self.parameters
        header = "fn " + apply(self.name, args) + " → " + NAMES
        if len(header) > 118:
            header = "fn " + self.name + "(\n" + indent(",\n".join(args)) + ",\n) → " + NAMES
        if "\n" not in header and len(header + self.expression) < 110:
            return header + " { " + self.expression + " }"
        return header + " {\n" + indent(self.expression) + "\n}"


def literal(token):
    require(token == r"\*default\*" or token in ("yield", "await"), "unsupported binding name literal")
    return 'JSString::ascii("' + token.replace("\\", "") + '")'


def read(rule):
    """Keep child order and local list identity, including the list
    mutated by the negative membership guard on export default.
    """
    group = g.GROUPS[rule.production]
    var = PARAMETER.pattern
    token = r'\*"([^"]+)"\*'
    deps, after = [], {}
    bound = {}
    covers = {}
    result = None
    appended = False

    def invoke(base):
        if base.startswith("|"):
            node = base[1:-1]
            require(all(t.children.count(node) == 1 for t in group), f"no unique child {node}")
        else:
            node = covers.get(base)
        require(node in LAYOUT and all(node in children(t) for t in group),
                f"unavailable BoundNames receiver {base}")
        require(node not in deps, "second invocation on the same child")
        deps.append(node)
        return function(node) + "_names"

    for i, step in enumerate(rule.steps, 1):
        require(result is None, "unreachable step after BoundNames result")
        if m := re.fullmatch(rf"1\. Let ({var}) be (.+)\.", step):
            name, expr = m.groups()
            require(name not in bound and name not in covers, f"duplicate binding {name}")
            if cover := re.fullmatch(r"the \|([A-Za-z]+)\| that is covered by \|([A-Za-z]+)\|", expr):
                node, code = cover.groups()
                require(REFINED.get(code) == node and all(code in a.children or code == a.node for a in group),
                        "invalid BoundNames refinement")
                covers[name] = node
                after[i] = {name: node}
            else:
                call = re.fullmatch(r"the BoundNames of (\|[A-Za-z]+\|)", expr)
                require(call, "expected BoundNames of a child")
                bound[name] = invoke(call[1])
                after[i] = {name: "List<String>"}
        elif m := re.fullmatch(rf"1\. If ({var}) does not include the element {token}, "
                               rf"append {token} to ({var})\.", step):
            name, tested, added, dest = m.groups()
            require(not appended and tested == added and name == dest and name in bound,
                    "mismatched BoundNames test and append")
            bound[name] = f"Names::append_missing({bound[name]}, {literal(added)})"
            appended = True
        elif m := re.fullmatch(r"1\. Return (.+)\.", step):
            expr = m[1]
            if expr == "a new empty List":
                result = "[]"
            elif expr == "a List whose sole element is the StringValue of |Identifier|":
                require(not deps and all(IDENT in t.children for t in group), "unavailable Identifier")
                deps.append(IDENT)
                result = "[value]"
            elif q := re.fullmatch(rf"« {token} »", expr):
                result = "[" + literal(q[1]) + "]"
            elif q := re.fullmatch(rf"the BoundNames of (\|[A-Za-z]+\||{var})", expr):
                result = invoke(q[1])
            elif q := re.fullmatch(rf"the list-concatenation of ({var}) and ({var})", expr):
                require(q[1] in bound and q[2] in bound, "unbound list concatenation")
                result = bound[q[1]] + " ++ " + bound[q[2]]
            else:
                require(expr in bound, f"unrecognized BoundNames result {expr}")
                result = bound[expr]
        else:
            raise ValueError(f"unsupported BoundNames step {step}")
    require(result is not None, "missing BoundNames result")
    return Branch(group[0], tuple(deps), result), after


def constructors(node):
    if node in KEY_LAYOUT:
        cases = KEY_LAYOUT[node].split()
        variants = g.variants(node, g.PROPERTY[node])
    else:
        cases = LAYOUT[node].split()[1:]
        variants = g.variants(node)
    for (_, alt), tag in zip(variants, cases, strict=True):
        children_ = children(alt)
        fields = dict(zip(("x", "y")[:len(children_)], children_, strict=True))
        yield alt, tag, fields


def components():
    """Only a cycle really needs a Heather mutual block. Sort the
    strongly connected components in child-before-parent order.
    """
    require(LAYOUT.keys() == g.SHAPES.keys(), "incomplete binding syntax")
    reach = {node: {node} | {t for _, _, fields in constructors(node) for t in fields.values() if t in LAYOUT}
             for node in LAYOUT}
    for via in LAYOUT:
        for deps in reach.values():
            if via in deps:
                deps.update(reach[via])
    todo = list(LAYOUT)
    while todo:
        node = min(todo, key=lambda n: len(reach[n]))
        group = tuple(n for n in todo if n in reach[node] and node in reach[n])
        yield group
        todo = [n for n in todo if n not in group]


def datatype(node):
    arms = []
    for _, tag, fields in constructors(node):
        args = [x + ": " + ("JSString" if t == IDENT else t) for x, t in fields.items()]
        arms.append(apply(tag, args) + ",")
    return "inductive " + node + " {\n" + indent("\n".join(arms)) + "\n}"


def delegate(alt):
    require(len(alt.children) == 1 and alt.children[0] in LAYOUT,
            f"no definition or valid chain for {alt.target}")
    return alt.children[0]


def functions(rules):
    branches = {}
    for rule in rules:
        branch, _ = read(rule)
        require(branch.alt not in branches, f"duplicate {branch.alt.target}")
        branches[branch.alt] = branch
    require(branches.keys() == set(g.EXPLICIT.values()), "incomplete BoundNames")
    parts = {}
    for node in LAYOUT:
        arms = []
        for alt, tag, fields in constructors(node):
            if alt.target in g.EXPLICIT:
                branch = branches[g.EXPLICIT[alt.target]]
                deps = branch.deps
                name = branch.name.removeprefix("Names::")
            else:
                deps = (delegate(alt),)
                name = None
            bindings = {t: x for x, t in fields.items()}
            require(len(bindings) == len(fields), f"ambiguous child at {alt.target}")
            args = [bindings[t] if t == IDENT else apply(function(t), [bindings[t]]) for t in deps]
            value = apply(name, args) if name else args[0]
            pattern = apply(tag, [x if t in deps else "_" for x, t in fields.items()])
            arms.append(f"{pattern} => {value},")
        body = "match tree {\n" + indent("\n".join(arms)) + "\n}"
        parts[node] = indent(f"fn {function(node)}(tree: {node}) → {NAMES} {{\n" + indent(body) + "\n}")
    return parts


def dispatch(rules):
    fns = functions(rules)
    parts = [indent("inductive LetOrConst {\n    Let,\n    Const,\n}")]
    parts.extend(indent(datatype(n)) for n in KEY_LAYOUT)
    for group in components():
        types = "\n\n".join(datatype(n) for n in group)
        if len(group) > 1:
            types = "mutual {\n" + indent(types) + "\n}"
        parts.append(indent(types))
        parts.extend(fns[n] for n in group)
    return "namespace Names {\n" + "\n\n".join(parts) + "\n}"


def routes():
    for node in LAYOUT:
        for alt, _, _ in constructors(node):
            site = {"target": alt.target}
            if alt.target in g.EXPLICIT:
                site["rule"] = g.EXPLICIT[alt.target].target
            else:
                site["delegate"] = delegate(alt)
            yield alt, {g.OP: site}
