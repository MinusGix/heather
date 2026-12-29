"""Recover the input to the Reference Record reader using ESMeta nodes.

The reference reader consumes numbered lines, so reconstruct their
structure, including inline throws and the anchor on the ToObject step.
ESMeta does not retain the trailing cross reference to Environment Records.
"""
from object_tree import access, condition, expression
from structured import require, unwrap, variable


def reference_steps(body, *, allocation=False):
    def descend(node, prefix=""):
        steps = unwrap(unwrap(node, "BlockStep")["block"], "StepBlock")["steps"]
        for item in steps:
            sub = unwrap(item, "SubStep")
            anchor = ""
            if sub["directive"] is not None:
                directive = unwrap(sub["directive"], "Directive")
                require(directive["name"] == "id", "unexpected directive")
                name, = directive["values"]
                anchor = f'[id="{name}"] '
            step = sub["step"]
            lead = prefix + "1. " + anchor
            if "IfStep" in step:
                guard = unwrap(step, "IfStep")
                require(guard["elseStep"] is None, "unexpected else")
                test = condition(guard["cond"])
                then = guard["thenStep"]
                if "BlockStep" in then:
                    yield lead + f"If {test}, then"
                    yield from descend(then, prefix + "  ")
                else:
                    require(set(then) <= {"ThrowStep", "ReturnStep", "SetStep"}, "unexpected inline step")
                    action = statement(then)
                    yield lead + f"If {test}, " + action[0].lower() + action[1:]
            else:
                yield lead + statement(step)

    def statement(node):
        kind, = node
        data = node[kind]
        if allocation and kind == "YetStep":
            # The ToObject reader checks each whole wrapper sentence,
            # including type, internal slot and the value being stored.
            sentence = unwrap(data["expr"], "YetExpression")
            require(sentence["block"] is None, "unexpected block in wrapper description")
            return sentence["str"]
        if kind == "ThrowStep":
            return "Throw a *" + data["name"] + "* exception."
        if kind == "LetStep":
            return f"Let _{variable(data['variable'])}_ be " + expression(data["expr"]) + "."
        if kind == "SetStep":
            ref = data["ref"]
            target = f"_{variable(ref)}_" if "Variable" in ref else access(ref)
            return "Set " + target + " to " + expression(data["expr"]) + "."
        if kind == "AssertStep":
            return "Assert: " + condition(data["cond"]) + "."
        if kind == "NoteStep":
            return "NOTE: " + data["note"]
        if kind in ("ReturnStep", "PerformStep"):
            return kind.removesuffix("Step") + " " + expression(data["expr"]) + "."
        raise ValueError(f"unsupported reference node {kind}")

    return tuple(descend(body))
