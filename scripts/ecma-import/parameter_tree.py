"""Independent reader for ESMeta's parameter SDO trees, including both zero targets."""
import parameter_grammar as g
from parameter_model import Branch, Dependency, RESULT, read
from structured import block, reference, require, unwrap, variable


def collect(found, name, head, obj):
    if "SyntaxDirectedOperationHead" not in head:
        return
    data = unwrap(head, "SyntaxDirectedOperationHead")
    op = data["methodName"]
    if op not in g.OPS:
        return
    target = unwrap(data["target"], "Target")
    alt = g.Alternative(target["lhsName"], target["idx"], target["subIdx"])
    require(data["isStatic"] is True and data["withParams"] == [], "expected a nullary static SDO")
    # ESMeta uses the broader math type for non-negative integers.
    ty = "a math value" if op == g.COUNT else "a Boolean"
    require(data["retTy"] == ty, f"unexpected SDO result for {name}")
    require(type(alt.index) is type(alt.sub) is int and name == alt.target(op), "wrong grammar target")
    require((op, alt) in g.EXPLICIT and (op, alt) not in found, f"unexpected parameter target {name}")
    found[op, alt] = obj


def nonterminal(value):
    nt = unwrap(value, "NonterminalLiteral")
    require(nt["ordinal"] is None and nt["flags"] == [] and nt["hasArticle"] is False,
            "unexpected qualification of parameter node")
    return nt["name"]


def literal(expr):
    if expr == {"TrueLiteral": {}}:
        return "true"
    require(expr == {"FalseLiteral": {}}, "expected Boolean literal")
    return "false"


def number(expr):
    value = unwrap(expr, "DecimalMathValueLiteral")["n"]
    require(type(value) is int and value >= 0, "expected non-negative integer")
    return str(value)


def tree(op, alt, body):
    inputs = []
    named = {}
    counts = {}

    def invoke(expr, ty):
        site = unwrap(expr, "InvokeSyntaxDirectedOperationExpression")
        method = site["name"]
        require(site["tag"] == {"None": {}} and site["args"] == [], "expected a nullary SDO")
        require(RESULT.get(method) == ty and site["prefix"] == ("the" if ty == "ℕ" else None),
                "incorrect result or prefix")
        base = site["base"]
        if "NonterminalLiteral" in base:
            node = nonterminal(base)
            require(node in alt.children, "unavailable child")
        else:
            node = named[reference(base)]
        arg = Dependency(node, method)
        if arg not in inputs:
            inputs.append(arg)
        return arg.name

    def condition(cond):
        if "CompoundCondition" in cond:
            both = unwrap(cond, "CompoundCondition")
            require(both["op"] in ({"Or": {}}, {"And": {}}), "expected or/and")
            token = " || " if "Or" in both["op"] else " && "
            return condition(both["left"]) + token + condition(both["right"])
        test = unwrap(cond, "IsAreCondition")
        require(test["negation"] is False, "unexpected negated parameter test")
        lhs, = test["left"]
        rhs, = test["right"]
        return ("! " if literal(rhs) == "false" else "") + invoke(lhs, "Bool")

    def returned(step):
        expr = unwrap(step, "ReturnStep")["expr"]
        if "InvokeSyntaxDirectedOperationExpression" in expr:
            return invoke(expr, RESULT[op])
        if op != g.COUNT:
            return literal(expr)
        if "DecimalMathValueLiteral" in expr:
            return number(expr)
        if "BinaryExpression" in expr:
            data = unwrap(expr, "BinaryExpression")
            require(data["op"] == {"Add": {}}, "expected addition")
            return counts[reference(data["left"])] + " + " + number(data["right"])
        return counts[reference(expr)]

    steps = block(body)
    while steps and "LetStep" in steps[0]:
        binding = unwrap(steps.pop(0), "LetStep")
        var = variable(binding["variable"])
        require(var not in counts and var not in named, "duplicate parameter binding")
        expr = binding["expr"]
        if "CoveredByExpression" in expr:
            covered = unwrap(expr, "CoveredByExpression")
            node = nonterminal(covered["code"])
            rule = nonterminal(covered["rule"])
            require((node == alt.node or node in alt.children) and g.REFINED.get(node) == rule,
                    "incorrect covered production")
            named[var] = rule
        else:
            counts[var] = invoke(expr, "ℕ")
    if len(steps) == 2:
        guard = unwrap(steps[0], "IfStep")
        require(guard["elseStep"] is None, "unexpected alternate branch")
        test = condition(guard["cond"])
        early = returned(guard["thenStep"])
        value = f"if {test} {{ {early} }} else {{ {returned(steps[1])} }}"
    else:
        last, = steps
        value = returned(last)
    return Branch(op, alt, tuple(inputs), value)


def witness(rule, alt, parsed, prose=()):
    require(not prose, f"{rule.name}: expected structured steps")
    expected, _ = read(rule)
    branch = tree(expected.op, alt, parsed["body"])
    require(branch.deps == expected.deps and branch.expression == expected.expression,
            f"parameter step trees differ for {alt.target(expected.op)}")
    args = ", ".join(f"{dep.name}: {RESULT[dep.op]}" for dep in branch.deps)
    params = "(" + args + ")" if args else ""
    actuals = "(" + ", ".join(dep.name for dep in branch.deps) + ")" if args else ""
    name = "esmeta_" + branch.name.split("::")[1]
    return (f"// {alt.target(expected.op)}\ntheorem {name}{params}:\n"
            f"    {expected.name}{actuals} = {branch.expression}\n{{ Refl() }}")
