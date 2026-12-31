"""Check the ESMeta result for each concrete IsConstantDeclaration target."""
import constant_grammar as g
from constant_model import read
from parameter_tree import literal, nonterminal
import syntax_trees
from structured import block, require, unwrap


def collect(found, name, head, obj):
    syntax_trees.collect(g, found, name, head, obj)


def witness(rule, alt, parsed, prose=()):
    require(not prose, f"{rule.name}: expected structured steps")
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
