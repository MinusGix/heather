"""Read ESMeta value algorithms into the same Step trees as the ecmarkup reader.

The Step format keeps tests in ECMA-262's notation. Only the three reviewed
YetStep sentences below come from prose. All other terms come from JSON nodes.
"""
from itertools import count
from math import copysign

from source import Step
from structured import block, operation, reference, require, substeps, unwrap, variable


WEB_RULE = ('[id="step-to-boolean-web-compat-insertion-point", normative-optional] '
            'If the host is a web browser or otherwise supports '
            '<emu-xref href="#sec-IsHTMLDDA-internal-slot" title></emu-xref>, then')
PREDICATES = {
    "_x_ and _y_ have the same length and the same code units in the same positions": "UTF-16 sequence equality",
    "_x_ and _y_ are both *true* or both *false*": "Boolean equality",
}


def term(node):
    kind, = node
    data = node[kind]
    if kind in {"TrueLiteral", "FalseLiteral", "UndefinedLiteral", "NullLiteral"} and data == {}:
        return "*" + kind.removesuffix("Literal").lower() + "*"
    if kind == "NumberLiteral":
        x = data["double"]
        if x == "NaN":
            return "*NaN*"
        if x in ("Infinity", "-Infinity"):
            return ("*+∞*" if x == "Infinity" else "*-∞*") + "<sub>𝔽</sub>"
        # JSON's -0.0 and 0.0 compare equal in Python.
        require(type(x) is float and x == 0, f"unexpected Number literal {x}")
        return ("*-0*" if copysign(1, x) < 0 else "*+0*") + "<sub>𝔽</sub>"
    if kind == "BigIntLiteral" and type(data["bigInt"]) is int and data["bigInt"] == 0:
        return "*0*<sub>ℤ</sub>"
    if kind == "StringLiteral" and data == {"s": "", "form": {"EmptyString": {}}}:
        return "the empty String"
    if kind == "ReferenceExpression":
        return f"_{reference(node)}_"
    if kind == "ConversionExpression" and data["op"] == {"ToMath": {}}:
        return f"ℝ({term(data['expr'])})"
    if kind == "InvokeAbstractOperationExpression":
        name, args = operation(node)
    elif kind == "InvokeNumericMethodExpression":
        name, args = data["base"] + "::" + data["name"], data["args"]
    else:
        raise ValueError(f"unsupported value expression {kind}")
    return name + "(" + ", ".join(map(term, args)) + ")"


def condition(node):
    kind, = node
    data = node[kind]
    if kind == "CompoundCondition" and data["op"] == {"And": {}}:
        return f"{condition(data['left'])} and {condition(data['right'])}"
    if kind == "BinaryCondition" and data["op"] == {"Eq": {}}:
        return f"{term(data['left'])} = {term(data['right'])}"
    if kind == "TypeCheckCondition":
        require(type(data.get("negation")) is bool, "expected a polarity")
        ty, = data["ty"]
        polarity = " is not " if data["negation"] else " is "
        return term(data["expr"]) + polarity + ty
    require(data.get("negation") is False, f"unexpected condition {kind}")
    if kind == "HasFieldCondition" and data["form"] == {"InternalMethod": {}} and data["tyOpt"] is None:
        field, = data["field"]
        return f"_{variable(data['ref'])}_ has a [[{unwrap(field, 'FieldLiteral')['name']}]] internal method"
    if kind == "HasFieldCondition" and data["form"] == {"InternalSlot": {}} and data["tyOpt"] is None:
        field, = data["field"]
        return f"_{variable(data['ref'])}_ has an [[{unwrap(field, 'FieldLiteral')['name']}]] internal slot"
    if kind == "IsAreCondition":
        left, = data["left"]
        first, *rest = map(term, data["right"])
        test = first
        if len(rest) == 1:
            test = f"either {first} or {rest[0]}"
        elif rest:
            test = f"one of {', '.join([first, *rest[:-1]])}, or {rest[-1]}"
        return f"{term(left)} is {test}"
    raise ValueError(f"unsupported condition {kind}")


def value_steps(name, body):
    numbers = count(1)
    reviewed = []

    def steps(nodes):
        return tuple(step(n, next(numbers)) for n in nodes)

    def step(node, i):
        kind, = node
        data = node[kind]
        if kind == "IfStep":
            require(data["elseStep"] is None, "unexpected else")
            yes = data["thenStep"]
            branch = steps(block(yes)) if "BlockStep" in yes else (step(yes, i),)
            return Step(i, condition(data["cond"]), branch)
        if kind == "ReturnStep":
            return Step(i, "Return " + term(data["expr"]))
        if kind == "AssertStep":
            return Step(i, "Assert: " + condition(data["cond"]))
        if kind == "NoteStep":
            return Step(i, "NOTE: " + data["note"].removesuffix("."))
        if kind == "YetStep":
            raw = unwrap(data["expr"], "YetExpression")
            if name == "ToBoolean" and raw["str"] == WEB_RULE:
                reviewed.append("Host::Web")
                branch = steps(substeps(raw["block"]))
                return Step(i, WEB_RULE.replace(" If ", " ").removesuffix(", then"), branch)
            if name == "SameValueNonNumber" and raw["block"] is None:
                for test, description in PREDICATES.items():
                    if raw["str"] == f"If {test}, return *true*.":
                        reviewed.append(description)
                        return Step(i, test, (Step(i, "Return *true*"),))
            raise ValueError(f"step {i}: unreviewed prose {raw['str']!r}")
        raise ValueError(f"step {i}: unsupported {kind}")

    result = steps(block(body))
    return result, reviewed
