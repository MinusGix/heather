"""Recover the input to the Reference Record reader using ESMeta nodes.

The reference reader consumes numbered lines, so reconstruct their
structure, including inline throws and the anchor on the ToObject step.
ESMeta does not retain the trailing cross reference to Environment Records.
"""
from object_tree import access, condition, expression
from structured import require, unwrap, variable


def reference_steps(body, *, allocation=False, optional=None, replacement=False):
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
            if optional and "YetStep" in step:
                require(not prefix and not anchor, "unexpected nested optional step")
                yield from optional(unwrap(unwrap(step, "YetStep")["expr"], "YetExpression"))
            elif "IfStep" in step:
                yield from conditional(step, lead + "If ", prefix)
            elif "RepeatStep" in step:
                loop = unwrap(step, "RepeatStep")
                if loop["cond"] == {"NoCondition": {}}:
                    yield lead + "Repeat,"
                else:
                    test = unwrap(loop["cond"], "While")["cond"]
                    yield lead + "Repeat, while " + condition(test) + ","
                yield from descend(loop["body"], prefix + "  ")
            elif "ForEachIntegerStep" in step:
                loop = unwrap(step, "ForEachIntegerStep")
                require(loop["lowInclusive"] is True and loop["highInclusive"] is False
                        and loop["ascending"] is True, "expected an ascending half-open interval")
                high = unwrap(loop["high"], "MathFuncExpression")
                require(high["op"] == {"Min": {}}, "expected minimum string length")
                x, y = map(expression, high["args"])
                var = f"_{variable(loop['variable'])}_"
                yield (lead + f"For each integer {var} such that {expression(loop['low'])} ≤ {var} &lt; "
                       f"min({x}, {y}), in ascending order, do")
                yield from descend(loop["body"], prefix + "  ")
            elif "ForEachStep" in step:
                loop = unwrap(step, "ForEachStep")
                kinds = {None: "element", "a Private Name": "Private Name", "a Private Element": "PrivateElement",
                         "a Record { [[Key]], [[Value]] }": "Record { [[Key]], [[Value]] }"}
                require(loop["ty"] in kinds and loop["forward"] is True, "expected forward iteration")
                kind = kinds[loop["ty"]]
                yield lead + f"For each {kind} _{variable(loop['variable'])}_ of {expression(loop['expr'])}, do"
                yield from descend(loop["body"], prefix + "  ")
            else:
                yield lead + statement(step)

    def conditional(step, lead, prefix):
        guard = unwrap(step, "IfStep")
        test, then = condition(guard["cond"]), guard["thenStep"]
        if "BlockStep" in then:
            yield lead + f"{test}, then"
            yield from descend(then, prefix + "  ")
        else:
            require(set(then) <= {"ThrowStep", "ReturnStep", "SetStep"}, "unexpected inline step")
            action = statement(then)
            yield lead + f"{test}, " + action[0].lower() + action[1:]
        other = guard["elseStep"]
        if other is not None:
            nested = "IfStep" in other
            require(unwrap(guard["elseConfig"], "ElseConfig") ==
                    {"newLine": True, "keyword": "else", "comma": not nested}, "unexpected else markup")
            if nested:
                yield from conditional(other, prefix + "1. Else if ", prefix)
            else:
                yield prefix + "1. Else,"
                yield from descend(other, prefix + "  ")

    def statement(node):
        kind, = node
        data = node[kind]
        if replacement and kind == "YetStep":
            # Set.prototype.{clear,delete}. The source reader checks
            # the slot and loop binding before emitting a vacancy.
            sentence = unwrap(data["expr"], "YetExpression")
            require(sentence["block"] is None and sentence["str"].startswith("Replace the element of "),
                    "expected an element replacement without a block")
            return sentence["str"]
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
        if kind == "AppendStep":
            return f"Append {expression(data['elem'])} to {access(data['ref'])}."
        if kind == "SetStep":
            ref = data["ref"]
            target = f"_{variable(ref)}_" if "Variable" in ref else access(ref)
            return "Set " + target + " to " + expression(data["expr"]) + "."
        if kind == "AssertStep":
            return "Assert: " + condition(data["cond"]) + "."
        if kind == "NoteStep":
            return "NOTE: " + data["note"]
        if kind == "ReturnStep" and "ReturnIfAbruptExpression" in data["expr"]:
            wrapped = unwrap(data["expr"], "ReturnIfAbruptExpression")
            if wrapped["check"] is False:
                return "Return ! " + expression(wrapped["expr"]) + "."
        if kind in ("ReturnStep", "PerformStep"):
            return kind.removesuffix("Step") + " " + expression(data["expr"]) + "."
        raise ValueError(f"unsupported reference node {kind}")

    return tuple(descend(body))
