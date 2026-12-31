"""A second translation of the identifier branches from ESMeta's JSON."""
from dataclasses import replace
import re

import identifier_grammar as g
from identifier_model import Branch, LEAVES, RESULT, apply, read
from parameter_tree import nonterminal
from structured import block, reference, require, unwrap, variable


def collect(found, name, head, obj):
    if "SyntaxDirectedOperationHead" not in head:
        return
    data = unwrap(head, "SyntaxDirectedOperationHead")
    op = data["methodName"]
    if op not in g.OPS:
        return
    target = unwrap(data["target"], "Target")
    node, i, sub = target["lhsName"], target["idx"], target["subIdx"]
    require(data["isStatic"] is True and data["withParams"] == [] and data["retTy"] == g.RESULT[op],
            f"expected nullary static {op} returning {g.RESULT[op]}")
    require(type(i) is type(sub) is int and name == f"{node}[{i},{sub}].{op}", "incorrect identifier target")
    require(name in g.EXPLICIT and name not in found, f"unexpected identifier target {name}")
    found[name] = obj


def structured_part(rule, prose):
    """Compare only structured calls here. The tree reader below must
    account for each prose step, including the calls it contains.
    """
    lines = tuple(line for line in rule.steps if line[3:] not in prose)
    require(len(lines) + len(prose) == len(rule.steps), "expected whole identifier steps in prose")
    return replace(rule, steps=lines)


def tree(op, alt, body):
    deps, env, prose = [], {}, []

    def arg(node, method):
        deps.append((node, method))
        return f"x{len(deps) - 1}"

    def invoke(expr, method):
        call = unwrap(expr, "InvokeSyntaxDirectedOperationExpression")
        require(call["name"] == method and call["prefix"] == "the"
                and call["tag"] == {"None": {}} and call["args"] == [], f"expected the {method} SDO")
        child = nonterminal(call["base"])
        return arg(child, method)

    def sentence(step):
        expr = unwrap(unwrap(step, "YetStep")["expr"], "YetExpression")
        require(expr["block"] is None, "expected a single identifier step")
        prose.append(expr["str"])
        return expr["str"]

    def local(expr, method):
        key = reference(expr)
        require(key in env and env[key][1] == method, f"expected a bound {method} value")
        return env[key][0]

    def sole(expr):
        form = unwrap(expr, "ListExpression")["form"]
        item, = unwrap(form, "LiteralSyntax")["entries"]
        return "[" + local(item, g.POINT) + "]"

    steps = block(body)
    if op == g.POINT:
        only, = steps
        text = sentence(only)
        if alt.node == "UnicodeEscapeSequence":
            node = ("Hex4Digits", "CodePoint")[alt.index]
            require(text == f"Return the code point whose numeric value is the MV of |{node}|.", "changed escape MV")
            value = arg(node, "MV")
            result = f"UTF16::point({value})" if node == "Hex4Digits" else value
        else:
            node = alt.node + "Char"
            require(text == f"Return the code point matched by |{node}|.", "changed matched character")
            result = arg(node, "matched")
        return Branch(op, alt, tuple(deps), result), prose
    if op == g.POINTS and alt.index == 1:
        text = sentence(steps.pop(0))
        m = re.fullmatch(r"Let _([A-Za-z0-9]+)_ be the IdentifierCodePoints of the derived \|IdentifierName\|\.", text)
        require(m, "expected recursion on the derived IdentifierName")
        env[m[1]] = arg("IdentifierName", g.POINTS), g.POINTS
    while steps and "LetStep" in steps[0]:
        binding = unwrap(steps.pop(0), "LetStep")
        name = variable(binding["variable"])
        require(name not in env, "duplicate identifier binding")
        method = g.POINT if op == g.POINTS else g.POINTS
        env[name] = invoke(binding["expr"], method), method
    last, = steps
    expr = unwrap(last, "ReturnStep")["expr"]
    if op == g.POINTS:
        if "ListConcatExpression" in expr:
            left, right = unwrap(expr, "ListConcatExpression")["exprs"]
            result = local(left, g.POINTS) + " ++ " + sole(right)
        else:
            result = sole(expr)
    elif "InvokeAbstractOperationExpression" in expr:
        call = unwrap(expr, "InvokeAbstractOperationExpression")
        require(call["name"] == "CodePointsToString" and call["tag"] == {"None": {}}, "expected CodePointsToString")
        source, = call["args"]
        result = "UTF16::encode_all(" + local(source, g.POINTS) + ")"
    elif "StringLiteral" in expr:
        value = unwrap(expr, "StringLiteral")
        require(value["form"] == {"SyntaxLiteral": {}} and value["s"] in {"yield", "await"}, "expected a keyword")
        result = 'JSString::ascii("' + value["s"] + '").value'
    elif "StringConcatExpression" in expr:
        mark, text = unwrap(expr, "StringConcatExpression")["exprs"]
        require(unwrap(mark, "HexLiteral") == {"hex": 35, "hasCodeUnitDescription": False,
                                                "isUnicodePrefix": False, "name": "NUMBER SIGN"}, "expected #")
        result = "[CodeUnit::literal(35), .." + invoke(text, g.STRING) + "]"
    elif alt.node == "ModuleExportName":
        result = invoke(expr, "SV") + ".value"
    else:
        result = invoke(expr, g.STRING)
    return Branch(op, alt, tuple(deps), result), prose


def witness(rule, alt, parsed, prose):
    expected, _ = read(rule)
    actual, reviewed = tree(expected.op, alt, parsed["body"])
    target = alt.target(expected.op)
    require(actual.deps == expected.deps and reviewed == prose, f"identifier inputs or prose differ for {target}")
    args = [f"x{i}" for i in range(len(actual.deps))]
    fields = [x + ": " + (LEAVES[n] if n in LEAVES else RESULT[method])
              for x, (n, method) in zip(args, actual.deps, strict=True)]
    label = "esmeta_identifier_" + actual.name
    return (f"// {target}\ntheorem {apply(label, fields)}:\n"
            f"    {apply('Identifiers::' + expected.name, args)} = {actual.expression}\n{{ Refl() }}")
