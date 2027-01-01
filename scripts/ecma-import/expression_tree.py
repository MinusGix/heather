"""Independently decode ESMeta's parameter-expression step trees."""
from bound_model import apply
import expression_grammar as g
from expression_model import Branch, function, read
from parameter_grammar import REFINED
from parameter_tree import literal, nonterminal
import syntax_trees
from structured import block, reference, require, unwrap, variable


def collect(found, name, head, obj):
    syntax_trees.collect(g, found, name, head, obj)


def tree(alt, body):
    deps, refinements, lets = [], {}, {}

    def boolean(expr):
        if "ReferenceExpression" in expr:
            var = reference(expr)
            require(var in lets, "unknown Boolean in expression test")
            return lets[var]
        if "InvokeSyntaxDirectedOperationExpression" not in expr:
            return literal(expr)
        call = unwrap(expr, "InvokeSyntaxDirectedOperationExpression")
        require(call["prefix"] is None and call["tag"] == {"None": {}} and call["args"] == [],
                "expected a nullary expression test")
        base = call["base"]
        if "NonterminalLiteral" in base:
            node = nonterminal(base)
            require(alt.children.count(node) == 1, "missing or ambiguous expression-test receiver")
        else:
            node = refinements.get(reference(base))
        require(node in g.DOMAIN and g.DOMAIN[node] == call["name"], "wrong expression-test method")
        if node not in deps:
            deps.append(node)
        return function(node) + "_test"

    def returned(step):
        return boolean(unwrap(step, "ReturnStep")["expr"])

    steps = block(body)
    while steps and "LetStep" in steps[0]:
        binding = unwrap(steps.pop(0), "LetStep")
        name = variable(binding["variable"])
        require(name not in lets and name not in refinements, "duplicate expression-test binding")
        expr = binding["expr"]
        if "CoveredByExpression" in expr:
            covered = unwrap(expr, "CoveredByExpression")
            node, rule = nonterminal(covered["code"]), nonterminal(covered["rule"])
            require(alt.children.count(node) == 1 and REFINED.get(node) == rule, "wrong expression-test refinement")
            refinements[name] = rule
        else:
            lets[name] = boolean(expr)
    if len(steps) == 2:
        guard = unwrap(steps[0], "IfStep")
        require(guard["elseStep"] is None, "unexpected alternate expression test")
        cond = unwrap(guard["cond"], "IsAreCondition")
        require(cond["negation"] is False, "negated expression test")
        x, = cond["left"]
        y, = cond["right"]
        test = ("! " if literal(y) == "false" else "") + boolean(x)
        value = f"if {test} {{ {returned(guard['thenStep'])} }} else {{ {returned(steps[1])} }}"
    else:
        result, = steps
        value = returned(result)
    return Branch(alt, tuple(deps), value)


def witness(rule, alt, parsed, prose=()):
    require(not prose, f"{rule.name}: expected structured steps")
    expected, _ = read(rule)
    branch = tree(alt, parsed["body"])
    require(branch.deps == expected.deps and branch.value == expected.value, f"step trees differ for {alt.target}")
    theorem = "esmeta_expression_" + branch.name.split("::")[1]
    return (f"// {alt.target}\ntheorem {apply(theorem, branch.parameters)}:\n"
            f"    {apply(expected.name, branch.arguments)} = {branch.value}\n{{ Refl() }}")
