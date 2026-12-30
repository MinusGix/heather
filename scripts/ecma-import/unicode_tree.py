"""Recover ECMA-262 spelling from ESMeta's independent UTF-16 and index trees.

Only reviewed Yet nodes may contribute prose. In particular the unparsed
For-each heading still owns a parsed loop body which must be reconstructed.
"""
from math import copysign

from object_tree import condition, expression
from structured import checked, operation, require, substeps, unwrap, variable

PROSE = {
    "UTF16EncodeCodePoint": ["return the String value consisting of the code unit whose numeric value is _cp_."],
    "CodePointsToString": ["For each code point _cp_ of _text_, do"],
    "UTF16SurrogatePairToCodePoint": [
        "_lead_ is a leading surrogate and _trail_ is a trailing surrogate", "Return the code point _cp_."],
    "CodePointAt": [
        "Let _cp_ be the code point whose numeric value is the numeric value of _first_.",
        "_first_ is neither a leading surrogate nor a trailing surrogate",
        "_first_ is a trailing surrogate or _position_ + 1 = _size_",
        "_second_ is not a trailing surrogate"],
}
OPERATORS = {"Add": ("+", 1), "Sub": ("-", 1), "Mul": ("×", 2), "Div": ("/", 2), "Mod": ("modulo", 2)}
COMPARISONS = {"GreaterThanEqual": "≥", "LessThanEqual": "≤", "LessThan": "&lt;", "NEq": "≠"}


def prose(expr):
    item = unwrap(expr, "YetExpression")
    require(item["block"] is None, "unexpected unparsed substeps")
    return item["str"]


def number(value):
    # Numeric equality cannot tell the two IEEE zeros apart.
    if type(value) is float and value == 0:
        sign = "-" if copysign(1, value) < 0 else "+"
        return f"*{sign}0*<sub>𝔽</sub>"
    if value == "NaN":
        return "*NaN*"
    if value in ("Infinity", "-Infinity"):
        sign = "-" if value.startswith("-") else "+"
        return f"*{sign}∞*<sub>𝔽</sub>"
    raise ValueError(f"unexpected position literal {value!r}")


def term(node, precedence=0):
    kind, = node
    d = node[kind]
    if kind == "UnaryExpression":
        require(d["op"] == {"Neg": {}} and set(d["expr"]) in ({"DecimalMathValueLiteral"}, {"ReferenceExpression"}),
                "expected a negated literal or parameter")
        return "-" + term(d["expr"])
    if kind == "InvokeNumericMethodExpression":
        return f"{d['base']}::{d['name']}(" + ", ".join(map(term, d["args"])) + ")"
    if kind == "BinaryExpression":
        op, = d["op"]
        require(d["op"][op] == {} and op in OPERATORS, "unexpected UTF-16 arithmetic")
        symbol, level = OPERATORS[op]
        result = f"{term(d['left'], level)} {symbol} {term(d['right'], level + 1)}"
        if op == "Sub" and "ExponentiationExpression" in d["left"] and precedence == 0:
            return result
        return f"({result})" if op in ("Sub", "Mod") or level < precedence else result
    if kind == "ExponentiationExpression":
        require(all("DecimalMathValueLiteral" in d[key] for key in ("base", "power")), "expected literal power")
        return term(d["base"]) + "<sup>" + term(d["power"]) + "</sup>"
    if kind == "HexLiteral":
        require(type(d["hex"]) is int and d["hasCodeUnitDescription"] is False and d["isUnicodePrefix"] is False,
                "expected a hexadecimal integer")
        suffix = "" if d["name"] is None else f" ({d['name']})"
        return f"0x{d['hex']:X}{suffix}"
    if kind == "NumberLiteral":
        return number(d["double"])
    if kind in ("PositiveInfinityMathValueLiteral", "NegativeInfinityMathValueLiteral"):
        require(d == {}, "unexpected mathematical infinity")
        return "+∞" if kind.startswith("Positive") else "-∞"
    if kind == "SubstringExpression":
        return f"the substring of {term(d['expr'])} from {term(d['from'])} to {term(d['to'])}"
    if kind == "ConversionExpression":
        if d["form"] == {"SyntaxLiteral": {}}:
            op, = d["op"]
            require(op in ("ToMath", "ToNumber") and d["op"][op] == {}, "unexpected numeric conversion")
            return ("ℝ" if op == "ToMath" else "𝔽") + "(" + term(d["expr"]) + ")"
        if d["op"] == {"ToNumber": {}}:
            require(d["form"] == {"Text": {"article": "the", "pre": "for"}}, "expected a Number value")
            inner = unwrap(d["expr"], "ConversionExpression")
            require(inner["op"] == {"ToMath": {}} and inner["form"] == {"Text": {"article": "the", "pre": "of"}},
                    "expected the numeric value of a code unit")
            cell = unwrap(inner["expr"], "CodeUnitAtExpression")
            return ("the Number value for the numeric value of the code unit at index "
                    + term(cell["index"]) + " within the String " + term(cell["base"]))
        require(d["op"] == {"ToCodeUnit": {}} and d["form"] == {"Text": {"article": "the", "pre": "is"}},
                "expected conversion to a code unit")
        return "the code unit whose numeric value is " + term(d["expr"])
    if kind == "MathFuncExpression":
        op, = d["op"]
        if op == "Min" and d["op"][op] == {}:
            a, b = d["args"]
            return f"min({term(a)}, {term(b)})"
        require(op in ("Floor", "Truncate", "Abs") and d["op"][op] == {}, "unexpected mathematical function")
        arg, = d["args"]
        return op.lower() + "(" + term(arg) + ")"
    if kind == "ThisLiteral" and d == {"hasArticle": False}:
        return "*this* value"
    if kind == "StringLiteral":
        if d["form"] == {"SyntaxLiteral": {}}:
            return expression(node)
        require(d == {"s": "", "form": {"EmptyString": {}}}, "expected the empty String")
        return "the empty String"
    if kind == "StringConcatExpression":
        x, y = d["exprs"]
        return "the string-concatenation of " + term(x) + " and " + term(y)
    if kind == "CodeUnitAtExpression":
        return "the code unit at index " + term(d["index"]) + " within " + term(d["base"])
    if kind == "InvokeAbstractOperationExpression":
        name, args = operation(node)
        return name + "(" + ", ".join(map(term, args)) + ")"
    if kind == "ReturnIfAbruptExpression":
        if d["check"] is False:
            return "! " + term(d["expr"])
        return "? " + term(checked(node))
    return expression(node)


def test(node):
    kind, = node
    d = node[kind]
    if kind == "ExpressionCondition":
        return prose(d["expr"])
    if kind == "InclusiveIntervalCondition":
        if type(d["negation"]) is bool and d["isTextForm"] is True:
            verb = "is not" if d["negation"] else "is"
            return f"{term(d['left'])} {verb} in the inclusive interval from {term(d['from'])} to {term(d['to'])}"
        require(d["negation"] is False and d["isTextForm"] is False, "expected inclusive bounds")
        return " ≤ ".join(term(d[key]) for key in ("from", "left", "to"))
    if kind == "IsAreCondition" and "NumberLiteral" in d["right"][0]:
        require(d["negation"] is False, "expected a positive number test")
        subject, = d["left"]
        values = list(map(term, d["right"]))
        if len(values) == 1:
            return f"{term(subject)} is {values[0]}"
        if len(values) == 2:
            return f"{term(subject)} is either {values[0]} or {values[1]}"
        a, b, c = values
        return f"{term(subject)} is one of {a}, {b}, or {c}"
    if kind == "CompoundCondition":
        op, = d["op"]
        require(op in ("And", "Or") and d["op"][op] == {}, "expected a conjunction or disjunction")
        return test(d["left"]) + f" {op.lower()} " + test(d["right"])
    if kind == "BinaryCondition":
        op, = d["op"]
        require(op in COMPARISONS and d["op"][op] == {}, "unexpected comparison")
        return f"{term(d['left'])} {COMPARISONS[op]} {term(d['right'])}"
    return condition(node)


def statement(step):
    kind, = step
    d = step[kind]
    if kind == "YetStep":
        return prose(d["expr"])
    if kind == "ThrowStep":
        return f"Throw a *{d['name']}* exception."
    if kind == "AssertStep":
        return "Assert: " + test(d["cond"]) + "."
    if kind == "LetStep":
        return f"Let _{variable(d['variable'])}_ be {term(d['expr'])}."
    if kind == "SetStep":
        return f"Set _{variable(d['ref'])}_ to {term(d['expr'])}."
    if kind == "AppendStep":
        return f"Append {term(d['elem'])} to _{variable(d['ref'])}_."
    require(kind in ("ReturnStep", "PerformStep"), f"unsupported UTF-16 statement {kind}")
    return kind.removesuffix("Step") + " " + term(d["expr"]) + "."

def lines(body, indent=""):
    prefix = indent + "1. "
    for step in substeps(body):
        if "RepeatStep" in step:
            loop = unwrap(step, "RepeatStep")
            yield prefix + "Repeat, while " + test(unwrap(loop["cond"], "While")["cond"]) + ","
            yield from lines(unwrap(loop["body"], "BlockStep")["block"], indent + "  ")
        elif "IfStep" in step:
            guard = unwrap(step, "IfStep")
            require(guard["elseConfig"] == {"ElseConfig": {"newLine": True, "keyword": "else", "comma": True}},
                    "unexpected conditional syntax")
            head = prefix + "If " + test(guard["cond"]) + ", "
            then = guard["thenStep"]
            if "BlockStep" in then:
                yield head + "then"
                yield from lines(unwrap(then, "BlockStep")["block"], indent + "  ")
            else:
                action = statement(then)
                yield head + action[0].lower() + action[1:]
            if guard["elseStep"] is not None:
                yield prefix + "Else,"
                yield from lines(unwrap(guard["elseStep"], "BlockStep")["block"], indent + "  ")
        elif "YetStep" in step:
            item = unwrap(unwrap(step, "YetStep")["expr"], "YetExpression")
            yield prefix + item["str"]
            if item["block"] is not None:
                require(item["str"] in PROSE["CodePointsToString"], "unexpected prose block")
                yield from lines(item["block"], indent + "  ")
        else:
            yield prefix + statement(step)


def unicode_steps(name, body, unparsed):
    require(unparsed == PROSE.get(name, []), "unreviewed UTF-16 prose")
    return tuple(lines(unwrap(body, "BlockStep")["block"]))
