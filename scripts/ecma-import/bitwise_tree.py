"""Read ESMeta's bitwise expressions and the nested loop step tree.

Four steps are YetExpression nodes in ESMeta 0.7.3. Match their complete
text at the original position and distinguish the calls found there from
the three calls represented as invocations in the JSON.
"""
import re

from structured import block, operation, reference, require, substeps, unwrap, variable


def natural(node):
    literal = unwrap(node, "DecimalMathValueLiteral")
    require(literal.keys() == {"n"} and type(literal["n"]) is int and literal["n"] in (0, 1, 2),
            "expected a small mathematical integer")
    return literal["n"]


def bit(node):
    n = natural(node)
    require(n < 2, "expected a binary digit")
    return "true" if n else "false"


def returned(node):
    return unwrap(node, "ReturnStep")["expr"]


def code(node):
    token = unwrap(node, "CodeLiteral")["code"]
    require(token in ("&", "|", "^"), "expected a bitwise operator")
    return token


def witness(rule, body):
    names = {key.strip("_"): value.strip("_") for key, value in rule.parameters}
    steps = block(body)
    if rule.name.startswith("BigInt::"):
        step, = steps
        name, args = operation(returned(step))
        require(name == "BigIntBitwiseOp" and len(args) == 3, "expected a bitwise call")
        op = {"&": "BAnd", "|": "BOr", "^": "BXor"}[code(args[0])]
        a, b = (names[reference(n)] for n in args[1:])
        method = "bitwise_" + rule.name.split("bitwise")[1].lower()
        return f"""theorem ESMeta::{method}(x, y: ℤ):
    JSBigInt::{method}(x, y) = JSBigInt::bitwise({op}, {a}, {b})
{{ Refl() }}"""

    def operand(cond):
        test = unwrap(cond, "BinaryCondition")
        require(test["op"] == {"Eq": {}}, "expected a digit equality")
        name = names[reference(test["left"])]
        return name if bit(test["right"]) == "true" else "! " + name

    expr = bit(returned(steps.pop()))
    for node in reversed(steps):
        branch = unwrap(node, "IfStep")
        require(branch["elseStep"] is None, "unexpected alternative in digit test")
        cond = unwrap(branch["cond"], "CompoundCondition")
        require(cond["op"] in ({"And": {}}, {"Or": {}}), "unknown connective")
        op = "&&" if "And" in cond["op"] else "||"
        pred = f"{operand(cond['left'])} {op} {operand(cond['right'])}"
        result = bit(returned(branch["thenStep"]))
        expr = f"if {pred} {{ {result} }} else {{ {expr} }}"
    method = "binary_" + rule.name.removeprefix("Binary").lower()
    return f"""theorem ESMeta::{method}(x, y: Bool): JSBigInt::{method}(x, y) = {expr}
{{ Refl() }}"""


def ref(node):
    return f"_{reference(node)}_"


def expr(node):
    if "DecimalMathValueLiteral" in node:
        return str(natural(node))
    if "ReferenceExpression" in node:
        return ref(node)
    if "ConversionExpression" in node:
        c = unwrap(node, "ConversionExpression")
        if c["op"] == {"ToMath": {}} and c["form"] == {"SyntaxLiteral": {}}:
            return f"ℝ({ref(c['expr'])})"
        require(c["op"] == {"ToBigInt": {}} and c["form"] == {"Text": {"article": "the", "pre": "for"}},
                "unknown conversion")
        return f"the BigInt value for {ref(c['expr'])}"
    if "ExponentiationExpression" in node:
        power = unwrap(node, "ExponentiationExpression")
        return f"{natural(power['base'])}<sup>{ref(power['power'])}</sup>"
    if "InvokeAbstractOperationExpression" in node:
        name, args = operation(node)
        return f"{name}({', '.join(map(expr, args))})"
    term = unwrap(node, "BinaryExpression")
    op, = term["op"]
    require(term["op"][op] == {}, "unexpected binary operator arguments")
    right = expr(term["right"])
    if op == "Div":
        return f"({expr(term['left'])}) / {right}"
    token = {"Mod": "modulo", "Sub": "-", "Add": "+"}[op]
    return f"{ref(term['left'])} {token} {right}"


def condition(node):
    if "BinaryCondition" in node:
        test = unwrap(node, "BinaryCondition")
        require(test["op"] == {"NEq": {}}, "expected a nonzero sign test")
        return f"{ref(test['left'])} ≠ {natural(test['right'])}"
    test = unwrap(node, "IsAreCondition")
    left, = test["left"]
    right, = test["right"]
    require(test["negation"] is False, "expected a positive operator test")
    return f"{ref(left)} is `{code(right).replace('&', '&amp;')}`"


def loop(rule, body, prose):
    lines = []
    excerpts = []
    embedded = []

    def walk(node, depth=0, alt=False):
        prefix = "  " * depth + "1. "
        kind, = node
        data = node[kind]
        if kind == "IfStep":
            start = "Else if " if alt else "If "
            lines.append(prefix + start + condition(data["cond"]) + ", then")
            for child in block(data["thenStep"]):
                walk(child, depth + 1)
            other = data["elseStep"]
            if other is not None:
                if "IfStep" in other:
                    walk(other, depth, True)
                else:
                    lines.append(prefix + "Else,")
                    for child in block(other):
                        walk(child, depth + 1)
        elif kind == "YetStep":
            fragment = unwrap(data["expr"], "YetExpression")
            text = fragment["str"]
            excerpts.append(text)
            lines.append(prefix + text)
            if fragment["block"] is not None:
                require(depth == 0 and text.startswith("Repeat, until "), "unexpected prose block")
                for child in substeps(fragment["block"]):
                    walk(child, depth + 1)
            else:
                match = re.fullmatch(r"Set (_\w+_) to \1 \+ 2<sup>_\w+_</sup> × (BinaryAnd|BinaryOr|BinaryXor)\(_\w+_, _\w+_\)\.", text)
                require(depth == 2 and match, "unexpected prose in digit dispatch")
                embedded.append(("operation", match[2], "", 2))
        elif kind == "SetStep":
            lines.append(prefix + f"Set _{variable(data['ref'])}_ to {expr(data['expr'])}.")
        elif kind == "LetStep":
            lines.append(prefix + f"Let _{variable(data['variable'])}_ be {expr(data['expr'])}.")
        elif kind == "AssertStep":
            lines.append(prefix + f"Assert: {condition(data['cond'])}.")
        elif kind == "NoteStep":
            lines.append(prefix + f"NOTE: {data['note']}")
        elif kind == "ReturnStep":
            lines.append(prefix + f"Return {expr(data['expr'])}.")
        else:
            raise ValueError(f"unexpected bitwise step {kind}")

    for step in block(body):
        walk(step)
    require(excerpts == prose and len(prose) == 4 and len(embedded) == 3, "unexpected bitwise prose")
    for i, (line, expected) in enumerate(zip(lines, rule.steps, strict=True), 1):
        require(line == expected, f"bitwise step {i}: JSON produced {line!r}, expected {expected!r}")
    return embedded
