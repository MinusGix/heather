"""Recover numeric expressions, including signs and optional branches, from ESMeta."""
import json

from numeric_semantics import INF, lines, plans
from structured import block, operation, require, unwrap, variable
from value_steps import term as primitive


def expression(node, nested=False):
    kind, = node
    obj = node[kind]
    if kind == "NonterminalLiteral":
        ordinal = {None: "", 1: "the first ", 2: "the second "}[obj["ordinal"]]
        require(not obj["flags"] and obj["hasArticle"] is bool(ordinal), "unexpected grammar parameter or ordinal")
        return f"{ordinal}|{obj['name']}|"
    if kind == "NumberLiteral" and obj["double"] == "Infinity":
        return INF
    if kind in ("ReferenceExpression", "NumberLiteral"):
        return primitive(node)
    if kind == "DecimalMathValueLiteral" and type(obj["n"]) is int:
        return str(obj["n"])
    if kind == "NumberOfExpression":
        require(obj["name"] == "code points" and obj["pre"] is None and obj["exclude"] is None,
                "unexpected count in numeric rule")
        return "the number of code points in " + expression(obj["expr"])
    if kind == "UnaryExpression" and obj["op"] == {"Neg": {}}:
        return "-" + expression(obj["expr"], True)
    if kind == "ExponentiationExpression":
        return f"{expression(obj['base'], True)}<sup>{expression(obj['power'])}</sup>"
    if kind == "BinaryExpression":
        op, = obj["op"]
        symbol = {"Mul": "×", "Sub": "-", "Add": "+"}[op]
        value = f"{expression(obj['left'], True)} {symbol} {expression(obj['right'], True)}"
        return f"({value})" if nested else value
    if kind == "InvokeSyntaxDirectedOperationExpression":
        require(obj["tag"] == {"None": {}} and obj["args"] == [] and obj["prefix"] in (None, "the"),
                "unexpected syntax-directed call")
        return ("the " if obj["prefix"] else "") + obj["name"] + " of " + expression(obj["base"])
    if kind == "InvokeAbstractOperationExpression":
        name, args = operation(node)
        arg, = args
        return f"{name}({expression(arg)})"
    if kind == "ConversionExpression" and obj["op"] == {"ToNumber": {}} and obj["form"] == {"SyntaxLiteral": {}}:
        return f"𝔽({expression(obj['expr'])})"
    raise ValueError(f"unrecognized numeric expression {kind}")


def condition(node):
    if "PredicateCondition" in node:
        pred = unwrap(node, "PredicateCondition")
        require(pred["negation"] is False and pred["op"] == {"Present": {}}, "expected presence check")
        return expression(pred["expr"]) + " is present"
    check = unwrap(node, "IsAreCondition")
    left, = check["left"]
    right, = check["right"]
    require(check["negation"] is False, "negated numeric test")
    return f"{expression(left)} is {expression(right)}"


def value_steps(body, *, prose=False):
    result = []
    for node in block(body):
        kind, = node
        obj = node[kind]
        if kind == "LetStep":
            result.append(f"1. Let _{variable(obj['variable'])}_ be {expression(obj['expr'])}.")
        elif kind == "ReturnStep":
            result.append(f"1. Return {expression(obj['expr'])}.")
        elif kind == "IfStep":
            test = condition(obj["cond"])
            yes = value_steps(obj["thenStep"])
            no = value_steps(obj["elseStep"]) if obj["elseStep"] is not None else []
            if "BlockStep" in obj["thenStep"]:
                require(no, "numeric rule without an else arm")
                result.extend([f"1. If {test}, then", *("  " + line for line in yes),
                               "1. Else,", *("  " + line for line in no)])
            else:
                first, = yes
                text = f"1. If {test}, " + first[3].lower() + first[4:]
                if no:
                    second, = no
                    text = text[:-1] + "; else " + second[3].lower() + second[4:]
                result.append(text)
        elif kind == "YetStep" and prose and len(result) < 4:
            sentence = unwrap(obj["expr"], "YetExpression")
            require(sentence["block"] is None, "unexpected nested RoundMVResult step")
            result.append("1. " + sentence["str"])
        else:
            raise ValueError(f"unsupported numeric step {kind}")
    return result


def compare(data, directory):
    inside = directory / "algos-json"
    expected = plans(data)
    count = len(expected)
    for path in sorted(inside.glob("*.StringNumericValue.json")):
        rule = json.loads(path.read_text(encoding="utf-8"))["Algorithm"]
        head = unwrap(rule["head"], "SyntaxDirectedOperationHead")
        target = unwrap(head["target"], "Target")
        key = (target["lhsName"], target["idx"], target["subIdx"])
        require(head["methodName"] == "StringNumericValue" and head["isStatic"] is False
                and head["withParams"] == [] and head["retTy"] == "a Number",
                f"{key}: unexpected StringNumericValue signature")
        require(key in expected, f"unexpected or duplicate numeric target {key}")
        source = expected.pop(key)
        require(source["steps"] == lines(rule["code"]) == value_steps(rule["body"]),
                f"{key}: different numeric computation")
    require(not expected, f"missing targets {list(expected)}")
    rounding = json.loads((inside / "RoundMVResult.json").read_text(encoding="utf-8"))["Algorithm"]
    head = unwrap(rounding["head"], "AbstractOperationHead")
    require(head == {"isHostDefined": False, "name": "RoundMVResult", "retTy": "a Number",
                     "params": [{"Param": {"name": "n", "ty": "a mathematical value", "kind": {"Normal": {}}}}]},
            "different RoundMVResult header")
    require(data["semantics"]["RoundMVResult"]["steps"] == lines(rounding["code"])
            == value_steps(rounding["body"], prose=True), "different RoundMVResult steps")
    print(f"{count} StringNumericValue targets, RoundMVResult (4 prose steps).")
