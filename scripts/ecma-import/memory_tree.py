"""Compare the release projection's five operations with the ESMeta trees.

Retain the block of an unparsed loop. Its header is prose but its body
can still contain structured nodes such as AddStep.
"""
from collections import Counter
from textwrap import dedent

from creation_tree import simple
from dependencies import Call, scan, signature
import memory_model as memory
from object_tree import access, expression
from structured import block, require, unwrap, variable

PROSE = {
    "EventSet": (0, 2),
    "SharedDataBlockEventSet": (0, 1, 2),
    "HostEventSet": (0,),
    "ComposeWriteEventBytes": (3, 5, 8),
    "ValueOfReadEvent": (0, 1),
}


def term(node):
    if "BinaryExpression" in node:
        expr = unwrap(node, "BinaryExpression")
        require(expr["op"] == {"Sub": {}}, "expected subtraction of the write position")
        return f"{expression(expr['left'])} - {expression(expr['right'])}"
    if "InvokeMethodExpression" in node:
        call = unwrap(node, "InvokeMethodExpression")
        require(call["tag"] == {"None": {}}, "unexpected tag on ModifyOp")
        return access(call["access"]) + "(" + ", ".join(map(expression, call["args"])) + ")"
    if "ReferenceExpression" in node:
        ref = unwrap(node, "ReferenceExpression")["ref"]
        if "IndexLookup" in ref:
            index = unwrap(ref, "IndexLookup")
            if "Access" in index["base"]:
                return f"{access(index['base'])}[{expression(index['index'])}]"
    return expression(node)


def steps(body):
    lines, prose = [], []

    def opaque(expr, *, loop=False):
        part = unwrap(expr, "YetExpression")
        require(loop == (part["block"] is not None), "unexpected embedded block")
        prose.append(len(lines))
        return part["str"]

    def visit(node, depth):
        def emit(line):
            lines.append("  " * depth + "1. " + line)

        for step in block(node):
            kind, = step
            data = step[kind]
            if kind == "YetStep":
                nested = unwrap(data["expr"], "YetExpression")["block"]
                line = opaque(data["expr"], loop=nested is not None)
                require((nested is not None) == line.startswith("For each Memory event "), "missing loop body")
                emit(line)
                if nested is not None:
                    visit({"BlockStep": {"block": nested}}, depth + 1)
            elif kind == "ForEachStep":
                ty = data["ty"]
                require(ty in (None, "an Agent Events Record") and data["forward"] is True, "changed iteration")
                item = "element" if ty is None else ty.removeprefix("an ")
                emit(f"For each {item} _{variable(data['variable'])}_ of {expression(data['expr'])}, do")
                visit(data["body"], depth + 1)
            elif kind == "AddStep":
                emit(f"Add {expression(data['elem'])} to _{variable(data['ref'])}_.")
            elif kind == "LetStep":
                emit(f"Let _{variable(data['variable'])}_ be {term(data['expr'])}.")
            elif kind in ("AssertStep", "IfStep"):
                cond = opaque(unwrap(data["cond"], "ExpressionCondition")["expr"])
                if kind == "AssertStep":
                    emit(f"Assert: {cond}.")
                else:
                    emit(f"If {cond}, then")
                    visit(data["thenStep"], depth + 1)
                    config = unwrap(data["elseConfig"], "ElseConfig")
                    require(config == {"newLine": True, "keyword": "else", "comma": True}, "changed else")
                    emit("Else,")
                    visit(data["elseStep"], depth + 1)
            else:
                emit(simple(step))

    visit(body, 0)
    return tuple(lines), tuple(prose)


def compare(rule, obj, *, strict=False):
    name = rule.name
    expected = rule.header
    if rule.clause == memory.COMPOSE:
        expected = expected.replace("a non-negative integer", "a math value")
        require(not strict, f"{name}: ESMeta widens the byte index to a math value")
    require(signature(obj["head"]) == expected, f"{name}: signature differs")
    require(tuple(dedent(obj["code"]).strip("\n").splitlines()) == rule.steps, f"{name}: source differs")
    lines, prose = steps(obj["body"])
    require(prose == PROSE[name] and lines == rule.steps, f"{name}: tree or unparsed conditions differ")
    calls = scan(obj["body"])
    named, other = [], Counter()
    if rule.clause == memory.COMPOSE:
        named = [Call("ValueOfReadEvent", 2, "")]
        other["InvokeMethodExpression"] = 1
    if rule.clause == memory.VALUE:
        named = [Call("ComposeWriteEventBytes", 3, "")]
    require(calls.named == named and calls.other == other and not calls.assertions, f"{name}: changed calls")
    require(len(calls.prose) == len(prose), f"{name}: unreviewed prose")
    return len(lines), len(prose), len(named) + sum(other.values())


def check(operations, *, strict=False):
    require(set(operations) == PROSE.keys(), "missing ESMeta memory operation")
    texts = [memory.snapshot(path) for path in memory.PINS]
    for path, text in memory.checked(texts).items():
        require(path.read_bytes() == text.encode(), f"stale {path.name}")
    rules = memory.algorithms(texts[1])
    counts = [compare(rule, operations[rule.name], strict=strict) for rule in rules]
    total, prose, calls = map(sum, zip(*counts))
    print(f"Supplemental memory operations: {total} steps including {prose} prose fragments, "
          f"{calls} structured calls. ESMeta widens the byte index to a math value.")
    print(memory.SUMMARY)
