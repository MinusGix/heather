"""Recover ECMA-262 spelling from ESMeta's independent UTF-16 trees.

Only reviewed Yet nodes may contribute prose. In particular the unparsed
For-each heading still owns a parsed loop body which must be reconstructed.
"""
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
COMPARISONS = {"GreaterThanEqual": "≥", "LessThanEqual": "≤", "LessThan": "&lt;"}


def prose(expr):
    item = unwrap(expr, "YetExpression")
    require(item["block"] is None, "unexpected unparsed substeps")
    return item["str"]


def term(node, precedence=0):
    kind, = node
    d = node[kind]
    if kind == "BinaryExpression":
        op, = d["op"]
        require(d["op"][op] == {} and op in OPERATORS, "unexpected UTF-16 arithmetic")
        symbol, level = OPERATORS[op]
        result = f"{term(d['left'], level)} {symbol} {term(d['right'], level + 1)}"
        return f"({result})" if op in ("Sub", "Mod") or level < precedence else result
    if kind == "HexLiteral":
        require(type(d["hex"]) is int and d["hasCodeUnitDescription"] is False and d["isUnicodePrefix"] is False,
                "expected a hexadecimal integer")
        suffix = "" if d["name"] is None else f" ({d['name']})"
        return f"0x{d['hex']:X}{suffix}"
    if kind == "ConversionExpression":
        require(d["op"] == {"ToCodeUnit": {}} and d["form"] == {"Text": {"article": "the", "pre": "is"}},
                "expected conversion to a code unit")
        return "the code unit whose numeric value is " + term(d["expr"])
    if kind == "MathFuncExpression":
        require(d["op"] == {"Floor": {}}, "expected floor")
        arg, = d["args"]
        return "floor(" + term(arg) + ")"
    if kind == "StringLiteral":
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
        return "? " + term(checked(node))
    return expression(node)


def test(node):
    kind, = node
    d = node[kind]
    if kind == "ExpressionCondition":
        return prose(d["expr"])
    if kind == "InclusiveIntervalCondition":
        require(d["negation"] is False and d["isTextForm"] is False, "expected inclusive bounds")
        return " ≤ ".join(term(d[key]) for key in ("from", "left", "to"))
    if kind == "CompoundCondition":
        require(d["op"] == {"And": {}}, "expected both bounds")
        return test(d["left"]) + " and " + test(d["right"])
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
