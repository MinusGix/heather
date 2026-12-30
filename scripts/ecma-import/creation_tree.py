"""Reconstruct constructor steps from ESMeta, including inline branch joins."""
from object_tree import access, condition, expression
from structured import block, require, unwrap, variable


def simple(node):
    kind, = node
    data = node[kind]
    if kind == "LetStep":
        return f"Let _{variable(data['variable'])}_ be {expression(data['expr'])}."
    if kind == "SetStep":
        ref = data["ref"]
        target = access(ref) if "Access" in ref else f"_{variable(ref)}_"
        return f"Set {target} to {expression(data['expr'])}."
    if kind == "ThrowStep":
        return f"Throw a *{data['name']}* exception."
    if kind == "ReturnStep":
        return f"Return {expression(data['expr'])}."
    raise ValueError(f"unsupported constructor statement {kind}")


def steps(body, prose):
    # Check the unparsed fragments against the same numbered source
    # consumed by the constructor reader. Do not treat them as parsed.
    reviewed = []
    lines = []

    def branch(prefix, step, depth):
        if "BlockStep" in step:
            lines.append("  " * depth + "1. " + prefix)
            walk(step, depth + 1)
        else:
            text = simple(step)
            lines.append("  " * depth + "1. " + prefix.removesuffix(" then") + " " + text[0].lower() + text[1:])

    def raw(expr):
        data = unwrap(expr, "YetExpression")
        require(data["block"] is None, "embedded steps in constructor prose")
        reviewed.append(data["str"])
        return data["str"]

    def walk(tree, depth):
        for step in block(tree):
            kind, = step
            data = step[kind]
            if kind == "IfStep":
                branch("If " + condition(data["cond"]) + ", then", data["thenStep"], depth)
                if data["elseStep"] is not None:
                    cfg = unwrap(data["elseConfig"], "ElseConfig")
                    require(cfg == {"newLine": True, "keyword": "else", "comma": True}, "unexpected else")
                    branch("Else,", data["elseStep"], depth)
                continue
            if kind == "YetStep":
                text = raw(data["expr"])
            elif kind == "AssertStep":
                text = "Assert: " + raw(unwrap(data["cond"], "ExpressionCondition")["expr"]) + "."
            elif kind == "NoteStep":
                text = "NOTE: " + data["note"]
            else:
                text = simple(step)
            lines.append("  " * depth + "1. " + text)

    walk(body, 0)
    require(reviewed == prose, "unaccounted constructor prose")
    return tuple(lines)
