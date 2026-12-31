"""Check individual ESMeta BoundNames trees, also for optional children."""
import bound_grammar as g
from bound_model import Branch, apply, read
from parameter_grammar import REFINED
from parameter_tree import nonterminal
from structured import block, reference, require, unwrap, variable


def collect(found, name, head, obj):
    if "SyntaxDirectedOperationHead" not in head:
        return
    data = unwrap(head, "SyntaxDirectedOperationHead")
    if data["methodName"] != g.OP:
        return
    target = unwrap(data["target"], "Target")
    node, i, sub = target["lhsName"], target["idx"], target["subIdx"]
    require(data["isStatic"] is True and data["withParams"] == [] and data["retTy"] == "a List of Strings",
            "expected the nullary, static BoundNames operation")
    require(type(i) is type(sub) is int and name == f"{node}[{i},{sub}].BoundNames", "incorrect binding target")
    require(name in g.EXPLICIT and name not in found, f"unexpected BoundNames target {name}")
    found[name] = obj


def tree(alt, body):
    deps = []
    lists = {}
    nodes = {}
    prose = []

    def invoke(expr, method="BoundNames"):
        site = unwrap(expr, "InvokeSyntaxDirectedOperationExpression")
        require(site["name"] == method and site["prefix"] == "the"
                and site["tag"] == {"None": {}} and site["args"] == [], f"expected the {method} SDO")
        base = site["base"]
        if "NonterminalLiteral" in base:
            receiver = nonterminal(base)
            require(receiver in alt.children, "binding reference to missing child")
        else:
            receiver = nodes[reference(base)]
        require((receiver == "Identifier") == (method == "StringValue"), "incorrect identifier operation")
        deps.append(receiver)
        return f"x{len(deps)}"

    steps = block(body)
    while steps and "LetStep" in steps[0]:
        binding = unwrap(steps.pop(0), "LetStep")
        name = variable(binding["variable"])
        require(name not in lists and name not in nodes, "duplicate binding")
        expr = binding["expr"]
        if "CoveredByExpression" in expr:
            covered = unwrap(expr, "CoveredByExpression")
            code, node = nonterminal(covered["code"]), nonterminal(covered["rule"])
            require((code in alt.children or code == alt.node) and REFINED.get(code) == node,
                    "invalid arrow refinement")
            nodes[name] = node
        else:
            lists[name] = invoke(expr)
    if steps and "YetStep" in steps[0]:
        # ESMeta 0.7.3 does not parse the two negative membership guards.
        # Check the exact prose, including both references to the same
        # local, then compare a direct membership split with the emitter.
        require(alt.node == "ExportDeclaration" and alt.index in (4, 5), "unexpected prose guard")
        guard = unwrap(unwrap(steps.pop(0), "YetStep")["expr"], "YetExpression")
        local, = lists
        mark = r'*"\*default\*"*'
        sentence = f"If _{local}_ does not include the element {mark}, append {mark} to _{local}_."
        require(guard == {"str": sentence, "block": None}, "changed export default guard")
        prose.append(sentence)
        xs = lists[local]
        item = 'JSString::ascii("*default*")'
        lists[local] = (f"match mem_dec(Restricted::dec_eq, {item}, {xs}) {{\n"
                        f"        Inl(_) => {xs},\n        Inr(_) => {xs} ++ [{item}],\n    }}")
    last, = steps
    expr = unwrap(last, "ReturnStep")["expr"]
    if "ListExpression" in expr:
        form = unwrap(expr, "ListExpression")["form"]
        if "LiteralSyntax" in form:
            item, = unwrap(form, "LiteralSyntax")["entries"]
            value = unwrap(item, "StringLiteral")
            require(value["form"] == {"SyntaxLiteral": {}} and value["s"] in {"yield", "await", "*default*"},
                    "unexpected binding name")
            result = '[JSString::ascii("' + value["s"] + '")]'
        elif "SoleElement" in form:
            result = "[" + invoke(unwrap(form, "SoleElement")["entry"], "StringValue") + "]"
        else:
            require(form == {"EmptyList": {"isNewUsed": True, "typeDesc": None}}, "expected a new empty list")
            result = "[]"
    elif "ListConcatExpression" in expr:
        left, right = unwrap(expr, "ListConcatExpression")["exprs"]
        result = lists[reference(left)] + " ++ " + lists[reference(right)]
    elif "ReferenceExpression" in expr:
        result = lists[reference(expr)]
    else:
        result = invoke(expr)
    return Branch(alt, tuple(deps), result), prose


def witness(rule, alt, parsed, prose):
    expected, _ = read(rule)
    actual, reviewed = tree(alt, parsed["body"])
    require(actual.deps == expected.deps and reviewed == prose, f"binding inputs or prose differ for {alt.target}")
    args = [f"x{i}" for i in range(1, len(actual.deps) + 1)]
    fields = [name + (": JSString" if t == "Identifier" else ": List<JSString>")
              for name, t in zip(args, actual.deps, strict=True)]
    label = "esmeta_" + actual.name.split("::")[1]
    return (f"// {alt.target}\ntheorem {apply(label, fields)}:\n"
            f"    {apply(expected.name, args)} = {actual.expression}\n{{ Refl() }}")
