"""Interpret ESMeta's BigInt expression trees directly as Int applications."""
from arithmetic_model import NAMES
from structured import block, reference, require, unwrap


def term(node, names):
    if "ReferenceExpression" in node:
        name = reference(node)
        require(name in names, f"unbound BigInt operand {name!r}")
        return names[name]
    if "BigIntLiteral" in node:
        n = unwrap(node, "BigIntLiteral")["bigInt"]
        require(type(n) is int and n >= 0, "expected a BigInt literal magnitude")
        return f"OfNat({n})"
    if "UnaryExpression" in node:
        expr = unwrap(node, "UnaryExpression")
        require(expr["op"] == {"Neg": {}}, "unknown BigInt unary operation")
        return f"Int::neg({term(expr['expr'], names)})"
    expr = unwrap(node, "BinaryExpression")
    for op, name in (("Add", "add"), ("Sub", "sub"), ("Mul", "mul")):
        if expr["op"] == {op: {}}:
            return f"Int::{name}({term(expr['left'], names)}, {term(expr['right'], names)})"
    raise ValueError("unknown BigInt binary operation")


def witness(rule, body):
    names = {arg.strip("_"): local.strip("_") for arg, local in rule.parameters}

    def result(node):
        return term(unwrap(node, "ReturnStep")["expr"], names)

    *guards, final = block(body)
    value = result(final)
    for guard in reversed(guards):
        step = unwrap(guard, "IfStep")
        cond = unwrap(step["cond"], "BinaryCondition")
        require(cond["op"] == {"Eq": {}} and step["elseStep"] is None, "expected BigInt equality guard")
        test = f"{term(cond['left'], names)} == {term(cond['right'], names)}"
        value = f"if {test} {{ {result(step['thenStep'])} }} else {{ {value} }}"
    method = NAMES[rule.name.removeprefix("BigInt::")]
    args = ", ".join(names.values())
    return f"""theorem ESMeta::bigint_{method}({args}: ℤ):
    JSBigInt::{method}({args}) = ({value})
{{ Refl() }}"""
