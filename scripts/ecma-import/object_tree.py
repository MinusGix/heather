"""Recover ordinary-object steps from ESMeta nodes, including dynamic calls."""
from itertools import count

from source import Step
from structured import block, checked, operation, require, unwrap, variable
from value_steps import term


def access(node):
    field = unwrap(node, "Access")
    if field.get("base") == {"RunningExecutionContext": {}}:
        require(field["form"] == {"Apo": {"desc": None}} and field["kind"] == {"Component": {"hasPostfix": False}}
                and field["name"] in ("LexicalEnvironment", "PrivateEnvironment"), "expected an environment")
        return "the running execution context's " + field["name"]
    require(field["form"] == {"Dot": {}}, "expected dot access")
    owner = field["base"]
    base = (access(owner) if "Access" in owner else f"_{variable(owner)}_") + "."
    if field["kind"] == {"Component": {"hasPostfix": False}}:
        return base + field["name"]
    require(field["kind"] == {"Field": {}}, "expected a field")
    return base + f"[[{field['name']}]]"


def expression(node):
    kind, = node
    data = node[kind]
    if kind == "ReferenceExpression" and data["ref"] == {"AgentRecord": {}}:
        return "the Agent Record of the surrounding agent"
    if kind == "ReferenceExpression" and data["ref"] == {"CurrentRealmRecord": {}}:
        return "the current Realm Record"
    if kind == "ReferenceExpression" and "IntrinsicObject" in data["ref"]:
        obj = unwrap(data["ref"], "IntrinsicObject")
        return f"_{variable(obj['base'])}_'s intrinsic object named {expression(obj['expr'])}"
    if kind == "ReferenceExpression" and "ValueOf" in data["ref"]:
        attr = unwrap(unwrap(data["ref"], "ValueOf")["base"], "Access")
        require(attr["form"] == {"Apo": {"desc": "attribute"}} and attr["kind"] == {"Field": {}},
                "expected an own property attribute")
        return f"the value of _{variable(attr['base'])}_'s [[{attr['name']}]] attribute"
    if kind == "ReferenceExpression" and "Access" in data["ref"]:
        return access(data["ref"])
    if kind == "ReferenceExpression" and "IndexLookup" in data["ref"]:
        lookup = unwrap(data["ref"], "IndexLookup")
        return f"_{variable(lookup['base'])}_[{expression(lookup['index'])}]"
    if kind == "NumberOfExpression":
        require(data["name"] == "elements" and data["pre"] is None and data["exclude"] is None,
                "expected the total number of elements")
        return "the number of elements in " + expression(data["expr"])
    if kind == "FieldLiteral":
        return f"[[{data['name']}]]"
    if kind == "MathFuncExpression" and data["op"] == {"Floor": {}}:
        quotient, = data["args"]
        division = unwrap(quotient, "BinaryExpression")
        difference = unwrap(division["left"], "BinaryExpression")
        require(division["op"] == {"Div": {}} and difference["op"] == {"Sub": {}},
                "expected a difference divided by the element size")
        return f"floor(({expression(division['left'])}) / {expression(division['right'])})"
    if kind == "BinaryExpression":
        op, = data["op"]
        require(data["op"][op] == {} and op in ("Add", "Sub", "Mul", "Mod", "Div"), "unknown arithmetic operator")
        token = {"Add": "+", "Sub": "-", "Mul": "×", "Mod": "modulo", "Div": "/"}[op]
        left = expression(data["left"])
        if op == "Add" and data["left"].get("BinaryExpression", {}).get("op") == {"Mul": {}}:
            left = "(" + left + ")"
        return f"{left} {token} {expression(data['right'])}"
    if kind == "ConversionExpression" and data["op"] == {"ToNumber": {}}:
        require(data["form"] == {"SyntaxLiteral": {}}, "expected a Number conversion")
        return "𝔽(" + expression(data["expr"]) + ")"
    if kind == "ReturnIfAbruptExpression":
        if data["check"] is False:
            name, _ = operation(data["expr"])
            require(name in ("OrdinaryDelete", "OrdinaryDefineOwnProperty"), "expected ? before an effectful call")
            return "! " + expression(data["expr"])
        return "? " + expression(checked(node))
    if kind == "ThisLiteral":
        require(data == {"hasArticle": True}, "expected the this value")
        return "the *this* value"
    if kind == "EnumLiteral":
        return "~" + data["name"] + "~"
    if kind == "StringLiteral":
        require(data["form"] == {"SyntaxLiteral": {}} and data["s"].isascii(), "unexpected string literal")
        return '*"' + data["s"] + '"*'
    if kind == "NumberLiteral" and type(data["double"]) is float and data["double"] == 1.0:
        return "*1*<sub>𝔽</sub>"
    if kind == "NonterminalLiteral":
        require(data["ordinal"] is None and data["flags"] == [] and data["hasArticle"] is False,
                "expected a grammar goal")
        return f"|{data['name']}|"
    if kind == "ConversionExpression" and data["op"] == {"ToBigInt": {}}:
        require(data["form"] == {"SyntaxLiteral": {}}, "expected an integer conversion")
        return "ℤ(" + expression(data["expr"]) + ")"
    if kind == "LengthExpression":
        return "the length of " + expression(data["expr"])
    if kind == "ConversionExpression" and data["op"] == {"ToMath": {}}:
        if data["form"] == {"Text": {"article": "the", "pre": "of"}}:
            unit = unwrap(data["expr"], "CodeUnitAtExpression")
            return (f"the numeric value of the code unit at index {expression(unit['index'])} "
                    f"within {expression(unit['base'])}")
        require(data["form"] == {"SyntaxLiteral": {}}, "expected a mathematical conversion")
        return "ℝ(" + expression(data["expr"]) + ")"
    if kind == "DecimalMathValueLiteral":
        require(type(data["n"]) is int, "expected an integer literal")
        return str(data["n"])
    if kind == "SymbolLiteral":
        return "%Symbol." + data["sym"] + "%"
    if kind == "InvokeSyntaxDirectedOperationExpression":
        require(not data["args"] and data["tag"] == {"None": {}}, "unexpected syntax-directed arguments or tag")
        prefix = data["prefix"] + " " if data["prefix"] else ""
        return prefix + data["name"] + " of " + expression(data["base"])
    if kind == "InvokeMethodExpression":
        if data["tag"] == {"None": {}} and not data["args"]:
            name = access(data["access"])
            if name.endswith((".HasThisBinding", ".HasSuperBinding", ".[[GetPrototypeOf]]")):
                return name + "()"
        require(data["tag"] == {"AfterCall": {"c": "effects"}}, "missing effect tag")
        args = ", ".join(map(expression, data["args"]))
        return f'<emu-meta effects="user-code">{access(data["access"])}({args})</emu-meta>'
    if kind == "InvokeAbstractOperationExpression":
        if data["tag"] == {"AfterCall": {"c": "suppress-effects"}}:
            require(data["name"] in ("ToNumber", "ToNumeric", "ToBigInt"), "unexpected suppressed effect")
            arg, = data["args"]
            return f'<emu-meta suppress-effects="user-code">{data["name"]}({expression(arg)})</emu-meta>'
        name, args = operation(node)
        def argument(arg):
            if name == "IsLooselyEqual" and "ReturnIfAbruptExpression" in arg:
                nested = unwrap(arg, "ReturnIfAbruptExpression")
                if nested["check"] is False:
                    op, _ = operation(nested["expr"])
                    require(op == "ToNumber", "expected a numeric conversion")
                    return "! " + expression(nested["expr"])
            return expression(arg)
        return name + "(" + ", ".join(map(argument, args)) + ")"
    if kind == "InvokeNumericMethodExpression":
        return f"{data['base']}::{data['name']}(" + ", ".join(map(expression, data["args"])) + ")"
    if kind == "ListConcatExpression":
        left, right = data["exprs"]
        return f"the list-concatenation of {expression(left)} and {expression(right)}"
    if kind == "NewTargetLiteral" and data == {}:
        return "NewTarget"
    if kind == "ListExpression":
        if data["form"] == {"EmptyList": {"isNewUsed": True, "typeDesc": None}}:
            return "a new empty List"
        items = unwrap(data["form"], "LiteralSyntax")["entries"]
        return "« " + ", ".join(map(expression, items)) + " »"
    if kind == "RecordExpression":
        if data["tname"] == "Property Descriptor":
            require(data["form"] == {"TextWithNoElement": {"prefix": "a newly created", "postfix": "with no fields"}}
                    and data["fields"] == [], "expected an empty Property Descriptor")
            return "a newly created Property Descriptor with no fields"
        plain = ("PrivateElement", "ReadSharedMemory", "WriteSharedMemory", "Chosen Value Record")
        require(data["tname"] in ("PropertyDescriptor", "Reference Record", "Record", "DataView With Buffer Witness Record",
                                  "TypedArray With Buffer Witness Record", *plain), "unknown record")
        prefix = None if data["tname"] in plain else "the"
        require(data["form"] == {"SyntaxLiteral": {"prefix": prefix}}, "expected a record literal")
        fields = [f"[[{unwrap(key, 'FieldLiteral')['name']}]]: {expression(value)}" for key, value in data["fields"]]
        return ("the " if prefix else "") + data["tname"] + " { " + ", ".join(fields) + " }"
    return term(node)


def condition(node):
    kind, = node
    data = node[kind]
    if kind == "CompoundCondition" and data["op"] == {"And": {}}:
        return condition(data["left"]) + " and " + condition(data["right"])
    if kind == "CompoundCondition" and data["op"] == {"Or": {}}:
        left, right = data["left"], data["right"]
        if "CompoundCondition" in left and "CompoundCondition" in right:
            require(all(c["CompoundCondition"]["op"] == {"And": {}} for c in (left, right)), "expected two pairs")
            return condition(left) + ", or if " + condition(right)
        if "IsAreCondition" in left and "BinaryCondition" in right:
            return condition(left) + " or " + condition(right)
        require(any(all(k in c for c in (left, right)) for k in ("PredicateCondition", "IsAreCondition", "BinaryCondition")),
                "unexpected disjunction")
        return condition(left) + " or " + condition(right)
    if kind == "HasFieldCondition" and data["form"] == {"Field": {}}:
        require(data["negation"] is False and data["tyOpt"] is None, "expected field presence")
        field, = data["field"]
        name = unwrap(field, "FieldLiteral")["name"]
        article = "an" if name.startswith(("A", "E", "I", "O", "U")) else "a"
        return f"_{variable(data['ref'])}_ has {article} [[{name}]] field"
    if kind == "HasFieldCondition":
        require(type(data["negation"]) is bool and data["form"] == {"InternalSlot": {}} and data["tyOpt"] is None,
                "expected an internal slot check")
        if len(data["field"]) == 2 and not data["negation"]:
            a, b = map(expression, data["field"])
            return f"_{variable(data['ref'])}_ has {a} and {b} internal slots"
        field, = data["field"]
        article = "an" if expression(field).startswith("[[ArrayBuffer") else "a"
        verb = "does not have an" if data["negation"] else "has " + article
        return f"_{variable(data['ref'])}_ {verb} {expression(field)} internal slot"
    if kind == "BinaryCondition":
        op, = data["op"]
        require(data["op"][op] == {}, "unexpected binary operator")
        token = {"Eq": "=", "NEq": "≠", "LessThan": "&lt;", "GreaterThan": ">",
                 "LessThanEqual": "≤", "GreaterThanEqual": "≥"}[op]
        return f"{expression(data['left'])} {token} {expression(data['right'])}"
    if kind == "ContainsCondition":
        if "Expr" in data["target"]:
            require(data["negation"] is False, "negated membership test")
            item = unwrap(data["target"], "Expr")["expr"]
            return f"{expression(data['list'])} contains {expression(item)}"
        target = unwrap(data["target"], "SuchThat")
        require(data["negation"] is False and target["tyOpt"] == "a Private Element", "expected private entry search")
        name = variable(target["x"])
        return f"{expression(data['list'])} contains a PrivateElement _{name}_ such that {condition(target['cond'])}"
    if kind == "ExpressionCondition":
        expr = unwrap(data["expr"], "YetExpression")
        require(expr["str"] in ("the host is a web browser", "_x_ and _y_ are finite") and expr["block"] is None,
                "unexpected unparsed condition")
        return expr["str"]
    require(type(data["negation"]) is bool, "expected a polarity")
    verb = " is not " if data["negation"] else " is "
    if kind == "PredicateCondition" and data["op"] in ({"DataProperty": {}}, {"AccessorProperty": {}}):
        require(data["negation"] is False, "unexpected negative property test")
        test = "a data" if data["op"] == {"DataProperty": {}} else "an accessor"
        return f"{expression(data['expr'])} is {test} property"
    if kind == "PredicateCondition" and data["op"] == {"Present": {}}:
        return expression(data["expr"]) + verb + "present"
    if kind == "PredicateCondition" and data["op"] == {"Finite": {}}:
        return expression(data["expr"]) + verb + "finite"
    if kind == "IsAreCondition":
        left, = data["left"]
        if len(data["right"]) == 2 and not data["negation"]:
            return expression(left) + verb + "either " + " or ".join(map(expression, data["right"]))
        right, = data["right"]
        return expression(left) + verb + expression(right)
    if kind == "TypeCheckCondition":
        if len(data["ty"]) == 4:
            return expression(data["expr"]) + verb + "either " + ", ".join(data["ty"][:-1]) + ", or " + data["ty"][-1]
        if len(data["ty"]) == 2:
            return expression(data["expr"]) + verb + "either " + " or ".join(data["ty"])
        ty, = data["ty"]
        if ty == "a List of Errors":
            ty = "a List of errors"
        if ty == "a Symbol or a String":
            ty = "a property key"
        if ty == "a Bound Function Exotic Object":
            ty = "a bound function exotic object"
        if ty == "a Proxy Exotic Object":
            ty = "a Proxy exotic object"
        if ty == "an Ordinary Object":
            ty = "an ordinary object"
        return expression(data["expr"]) + verb + ty
    raise ValueError(f"unsupported condition {kind}")


def object_steps(name, body):
    numbers = count(1)
    reviewed = []

    def steps(nodes):
        return tuple(step(n, next(numbers)) for n in nodes)

    def step(node, i):
        kind, = node
        data = node[kind]
        if kind == "IfStep":
            require(data["elseStep"] is None, "unexpected else")
            then = data["thenStep"]
            branch = steps(block(then)) if "BlockStep" in then else (step(then, i),)
            return Step(i, condition(data["cond"]), branch)
        if kind == "AssertStep":
            test = data["cond"]
            if name == "GetPrototypeFromConstructor":
                prose = unwrap(unwrap(test, "ExpressionCondition")["expr"], "YetExpression")
                require(prose["block"] is None, "nested steps in the intrinsic assertion")
                reviewed.append("intrinsic prototype name")
                return Step(i, "Assert: " + prose["str"])
            if name == "OrdinarySetWithOwnDescriptor" and "ExpressionCondition" in test:
                prose = unwrap(unwrap(test, "ExpressionCondition")["expr"], "YetExpression")
                require(prose == {"str": "_Receiver_ does not currently have a property _P_", "block": None},
                        "unreviewed assertion")
                reviewed.append("absence from the receiver lookup")
                return Step(i, "Assert: " + prose["str"])
            return Step(i, "Assert: " + condition(test))
        if kind == "LetStep":
            return Step(i, f"Let _{variable(data['variable'])}_ be " + expression(data["expr"]))
        if kind == "SetStep":
            return Step(i, f"Set _{variable(data['ref'])}_ to " + expression(data["expr"]))
        if kind == "YetStep" and name == "OrdinaryDelete":
            prose = unwrap(data["expr"], "YetExpression")
            require(prose == {"str": "Remove the own property with name _P_ from _O_.", "block": None},
                    "unreviewed removal")
            reviewed.append("removal of the own property")
            return Step(i, prose["str"].removesuffix("."))
        if kind in ("ReturnStep", "PerformStep"):
            return Step(i, kind.removesuffix("Step") + " " + expression(data["expr"]))
        raise ValueError(f"step {i}: unsupported {kind}")

    if name == "GetFunctionRealm":
        nodes = unwrap(unwrap(body, "BlockStep")["block"], "StepBlock")["steps"]
        directives = [unwrap(n, "SubStep")["directive"] for n in nodes]
        require(not any(d is not None for d in directives[:-1]), "unexpected directive on the function chain")
        last = unwrap(directives[-1], "Directive")
        require(last["name"] == "id", "expected an anchored return")
        anchor, = last["values"]
        *before, final = steps(block(body, anchors=True))
        require(not final.branch, "unexpected branch at the default realm")
        return (*before, Step(final.number, f'[id="{anchor}"] ' + final.text)), reviewed
    return steps(block(body)), reviewed
