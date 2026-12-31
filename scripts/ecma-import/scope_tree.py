"""Read the scope queries from ESMeta, preserving ordinals and guards."""
import scope_grammar as g
from scope_model import apply, read
from scope_steps import Call, Join, Ref, SELF, Single, When
from structured import block, reference, require, unwrap, variable
import syntax_trees


def collect(found, name, head, obj):
    syntax_trees.collect(g, found, name, head, obj)


def child(expr, *, present=False):
    nt = unwrap(expr, "NonterminalLiteral")
    order = nt["ordinal"]
    require(order is None or type(order) is int and order in (1, 2), "unexpected scope child ordinal")
    require(nt["flags"] == [] and nt["hasArticle"] is (present or order is not None),
            "unexpected scope child qualification")
    return Ref(nt["name"], order or 0)


def expression(expr, local):
    if "ReferenceExpression" in expr:
        key = reference(expr)
        require(key in local, "missing or reused scope binding")
        return local.pop(key)
    if "InvokeSyntaxDirectedOperationExpression" in expr:
        call = unwrap(expr, "InvokeSyntaxDirectedOperationExpression")
        require(call["args"] == [] and call["prefix"] == "the" and call["tag"] == {"None": {}},
                "expected a nullary scope call")
        return Call(call["name"], child(call["base"]))
    if "ListConcatExpression" in expr:
        args = unwrap(expr, "ListConcatExpression")["exprs"]
        require(len(args) in (2, 3), "expected two or three scope lists")
        return Join(tuple(expression(e, local) for e in args))
    form = unwrap(expr, "ListExpression")["form"]
    if "EmptyList" in form:
        require(unwrap(form, "EmptyList") == {"isNewUsed": True, "typeDesc": None}, "expected new empty list")
        return Join()
    if "SoleElement" in form:
        element = unwrap(form, "SoleElement")["entry"]
    else:
        element, = unwrap(form, "LiteralSyntax")["entries"]
    if "ThisParseNodeLiteral" in element:
        base = unwrap(element, "ThisParseNodeLiteral")["desc"]
        require(child(base) == Ref("ExportDeclaration"), "expected the export itself")
        return Single(SELF)
    if "NonterminalLiteral" in element:
        return Single(child(element))
    return Single(expression(element, local))


def condition(cond):
    if "ProductionCondition" in cond:
        c = unwrap(cond, "ProductionCondition")
        node = child(c["ntLiteral"])
        require(node == Ref(c["lhsName"]), "grammar guard on a different child")
        return node, c["rhsName"]
    c = unwrap(cond, "PredicateCondition")
    require(c["negation"] is False and c["op"] == {"Present": {}}, "expected a presence test")
    return child(c["expr"], present=True), ""


# ESMeta 0.7.3 leaves just these three tests as prose. Check the entire
# sentence at its exact target, then read the fallback structurally.
EXPORTS = {
    g.LN: ("a new empty List", Join()),
    g.VN: ("the BoundNames of |ExportDeclaration|", Call("BoundNames", Ref("ExportDeclaration"))),
    g.VD: ("the VarScopedDeclarations of |VariableStatement|", Call(g.VD, Ref("VariableStatement"))),
}


def export_test(step, alt, prose):
    require((alt.node, alt.index, alt.sub) == ("ModuleItem", 1, 0) and alt.method in EXPORTS,
            "unexpected prose in scope tree")
    expr = unwrap(unwrap(step, "YetStep")["expr"], "YetExpression")
    answer, value = EXPORTS[alt.method]
    sentence = f"If |ExportDeclaration| is `export` |VariableStatement|, return {answer}."
    require(expr == {"str": sentence, "block": None}, "changed export variable guard")
    prose.append(sentence)
    return value


def binding(step, local):
    data = unwrap(step, "LetStep")
    return variable(data["variable"]), expression(data["expr"], local)


def tree(alt, steps, prose):
    local = {}
    while steps:
        step, *steps = steps
        if "ReturnStep" in step:
            result = expression(unwrap(step, "ReturnStep")["expr"], local)
            require(not steps and not local, "unreachable scope step or unused binding")
            return result
        if "YetStep" in step:
            require(not local and not prose, "unexpected position of export guard")
            yes = export_test(step, alt, prose)
            return When(Ref("ExportDeclaration"), "VariableStatement", yes, tree(alt, steps, prose))
        if "IfStep" in step:
            guard = unwrap(step, "IfStep")
            base, tag = condition(guard["cond"])
            if guard["elseStep"] is None:
                require(not local, "unexpected bindings before scope guard")
                then = tree(alt, block(guard["thenStep"]), prose)
                return When(base, tag, then, tree(alt, steps, prose))
            key, then = binding(guard["thenStep"], {})
            other, otherwise = binding(guard["elseStep"], {})
            require(key == other and not tag, "inconsistent optional scope binding")
            value = When(base, tag, then, otherwise)
        else:
            key, value = binding(step, local)
        require(key not in local, "duplicate scope variable")
        local[key] = value
    raise ValueError("missing scope return")


# Interpret the reference by its position in this concrete production,
# independently of the ecmarkup compiler's slot enumeration and fold.
def present(alt, ref):
    if ref == Ref("StatementList"):
        require(alt.node in ("CaseClause", "DefaultClause") and alt.index == 0, "unexpected optional statement list")
        return alt.sub == 1
    require(alt.node == "CaseBlock" and alt.index == 1 and ref.node == "CaseClauses"
            and ref.ordinal in (1, 2), "unexpected optional case list")
    return bool(alt.sub & (2 if ref.ordinal == 1 else 1))


BINDINGS = {
    "Declaration": "declaration", "ExportDeclaration": "export_decl", "ForBinding": "for_binding",
    "FunctionDeclaration": "function_decl", "HoistableDeclaration": "hoistable", "ImportDeclaration": "import_decl",
    "VariableDeclarationList": "variables",
}


def invoke(call, values):
    node, op = call.base.node, call.op
    x = values[call.base]
    if op == "BoundNames":
        return f"Names::{BINDINGS[node]}({x})"
    if op == "DeclarationPart":
        return f"Part::{BINDINGS[node]}({x})"
    if node == "VariableDeclarationList":
        require(op == g.VD, "expected a variable declaration list")
        return x
    lexical = op in (g.LN, g.LD, g.TLN, g.TLD)
    namespace = "lexical" if lexical else "variable"
    field = "names" if op in (g.LN, g.VN, g.TLN, g.TVN) else "declarations"
    top = op in (g.TLN, g.TLD, g.TVN, g.TVD)
    level = "top" if top else "ordinary"
    if node == "Statement":
        path = values[Ref("LabelledStatement")] + ".top" if top else x + ".variable()"
    elif node in ("LabelledItem", "LabelledStatement"):
        path = x + ".top" if top else f"{x}.ordinary.{namespace}"
    elif node in ("StatementList", "StatementListItem"):
        path = f"{x}.{level}.{namespace}"
    elif node in ("CaseBlock", "CaseClause", "CaseClauses", "DefaultClause", "ModuleItem", "ModuleItemList", "Block"):
        path = f"{x}.{namespace}"
    elif node == "VariableStatement":
        path = f"query({x})"
    else:
        require(node in ("Catch", "Finally"), f"unexpected scope call on {node}")
        path = x
    return f"{path}.{field}"


def interpret(expr, values):
    if isinstance(expr, Call):
        return invoke(expr, values)
    if isinstance(expr, Join):
        return " ++ ".join(interpret(x, values) for x in expr.items) or "[]"
    if isinstance(expr, Single):
        x = expr.item
        if x == SELF:
            return "[DefaultExport]"
        if isinstance(x, Call):
            return f"[Inner({invoke(x, values)})]"
        pattern = {"Declaration": "Whole({})", "FunctionDeclaration": "Inner(Function({}))",
                   "ClassDeclaration": "Inner(Class({}))", "ForBinding": "Iteration({})",
                   "VariableDeclaration": "Variable({})"}[x.node]
        return "[" + pattern.format(values[x]) + "]"
    require(isinstance(expr, When), "invalid scope branch")
    if not expr.child:
        return interpret(expr.yes if expr.base in values else expr.no, values)
    tag = {"LabelledStatement": "Labelled", "HoistableDeclaration": "DeclareHoistable",
           "VariableStatement": "ExportVar"}[expr.child]
    yes = interpret(expr.yes, {**values, Ref(expr.child): "value"})
    no = interpret(expr.no, values)
    return f"match {values[expr.base]} {{ {tag}(value) => {yes}, _ => {no}, }}"


def witness(rule, alt, parsed, prose=()):
    expected, _ = read(rule)
    reviewed = []
    actual = tree(alt, block(parsed["body"]), reviewed)
    require(reviewed == list(prose) and actual == expected.expr,
            f"scope expression or prose differs for {alt.target}")
    require(alt in g.GROUPS[alt.method][rule.production], "different scope production")

    # Specialize the branch to the concrete optional children. The RHS
    # has no Option match and uses the ESMeta reference ordinals.
    params, args, values = [], [], {}
    for arg in expected.args:
        if arg.optional and not present(alt, arg.ref):
            args.append("None")
            continue
        require(arg.ref.node in alt.children, f"absent child in {alt.target}")
        values[arg.ref] = arg.name
        ty = arg.type.removeprefix("Option<").removesuffix(">") if arg.optional else arg.type
        params.append(f"{arg.name}: {ty}")
        args.append(f"Some({arg.name})" if arg.optional else arg.name)
    if expected.query:
        params.append("query: Names::VariableStatement → Scope::Entries")
        args.append("query")
    name = f"esmeta_{alt.node}_{alt.index}_{alt.sub}_{alt.method}"
    return (f"// {alt.target}\ntheorem {apply(name, params)}:\n"
            f"    {apply(expected.name, args)} = {interpret(actual, values)}\n{{ Refl() }}")
