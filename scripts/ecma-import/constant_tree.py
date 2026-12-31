"""Check the ESMeta result for each concrete IsConstantDeclaration target."""
import constant_grammar as g
from constant_model import read
from parameter_tree import literal, nonterminal
from structured import block, require, unwrap


def collect(found, name, head, obj):
    if "SyntaxDirectedOperationHead" not in head:
        return
    data = unwrap(head, "SyntaxDirectedOperationHead")
    if data["methodName"] != g.OP:
        return
    target = unwrap(data["target"], "Target")
    node, i, sub = target["lhsName"], target["idx"], target["subIdx"]
    require(data["isStatic"] is True and data["withParams"] == [] and data["retTy"] == "a Boolean",
            f"expected the static Boolean {g.OP} operation with no arguments")
    require(type(i) is type(sub) is int and name == f"{node}[{i},{sub}].{g.OP}", "wrong declaration target")
    require(name in g.EXPLICIT and name not in found, f"unexpected {g.OP} target {name}")
    found[name] = obj


def witness(rule, alt, parsed):
    expected, _ = read(rule)
    step, = block(parsed["body"])
    expr = unwrap(step, "ReturnStep")["expr"]
    args = inputs = ""
    if "InvokeSyntaxDirectedOperationExpression" in expr:
        call = unwrap(expr, "InvokeSyntaxDirectedOperationExpression")
        require(call["name"] == g.OP and call["prefix"] is None
                and call["tag"] == {"None": {}} and call["args"] == [], f"expected {g.OP} call")
        node = nonterminal(call["base"])
        require(node == expected.child and alt.children.count(node) == 1, "wrong declaration receiver")
        args, inputs, value = "(b)", "(b: Bool)", "b"
    else:
        require(expected.child is None, "missing declaration receiver")
        value = literal(expr)
    label = f"esmeta_constant_{alt.node}_{alt.index}_{alt.sub}"
    return (f"// {alt.target}\ntheorem {label}{inputs}:\n"
            f"    {expected.name}{args} = {value}\n{{ Refl() }}")
