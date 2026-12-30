"""Reconstruct constructor and buffer steps from ESMeta, including inline branch joins."""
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
    if kind == "PerformStep":
        return f"Perform {expression(data['expr'])}."
    if kind == "AppendStep":
        ref = data["ref"]
        target = access(ref) if "Access" in ref else f"_{variable(ref)}_"
        return f"Append {expression(data['elem'])} to {target}."
    if kind == "ThrowStep":
        return f"Throw a *{data['name']}* exception."
    if kind == "ReturnStep":
        return f"Return {expression(data['expr'])}."
    raise ValueError(f"unsupported constructor statement {kind}")


def steps(body, prose, *, index_loop=False):
    # Check the unparsed fragments against the same numbered source
    # consumed by the source reader. Do not treat them as parsed.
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
                test = condition(data["cond"])
                if data["elseStep"] is not None and unwrap(data["elseConfig"], "ElseConfig") == {
                        "newLine": False, "keyword": "else", "comma": False}:
                    yes, no = (simple(data[k]) for k in ("thenStep", "elseStep"))
                    require(yes.startswith("Let ") and no.startswith("Let "), "expected two bindings")
                    text = f"If {test}, l{yes[1:-1]}; else l{no[1:]}"
                    lines.append("  " * depth + "1. " + text)
                    continue
                branch("If " + test + ", then", data["thenStep"], depth)
                if data["elseStep"] is not None:
                    cfg = unwrap(data["elseConfig"], "ElseConfig")
                    require(cfg == {"newLine": True, "keyword": "else", "comma": True}, "unexpected else")
                    branch("Else,", data["elseStep"], depth)
                continue
            if kind == "YetStep":
                opaque = unwrap(data["expr"], "YetExpression")
                if index_loop and opaque["block"] is not None:
                    require(opaque["str"].startswith("For each index "), "unexpected unparsed loop")
                    reviewed.append(opaque["str"])
                    lines.append("  " * depth + "1. " + opaque["str"])
                    walk({"BlockStep": {"block": opaque["block"]}}, depth + 1)
                    continue
                text = raw(data["expr"])
            elif kind == "AssertStep":
                if "ExpressionCondition" in data["cond"]:
                    test = raw(unwrap(data["cond"], "ExpressionCondition")["expr"])
                else:
                    test = condition(data["cond"])
                    if test.startswith("the "):
                        test = "T" + test[1:]
                text = "Assert: " + test + "."
            elif kind == "NoteStep":
                text = "NOTE: " + data["note"]
            else:
                text = simple(step)
            lines.append("  " * depth + "1. " + text)

    walk(body, 0)
    require(reviewed == prose, "unaccounted prose")
    return tuple(lines)
