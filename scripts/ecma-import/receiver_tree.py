"""Independent ESMeta receiver semantics, including a failed slot read."""
from dependencies import entry_names, operation_name, signature
import namespace_schema
import module_schema
from source import MODULE_METHODS, DECLARATIVE_METHODS, PRIMITIVES, UNBOX_BUILTINS
from structured import block, checked, operation, reference, require, unwrap, variable


def matches(rule, candidates):
    # String.valueOf and String.toString have identical algorithms. So
    # do Symbol.valueOf and Symbol[Symbol.toPrimitive]. A body digest or
    # the extraction filename alone cannot identify either pair.
    # Several operations have a single step throwing TypeError. Match
    # both the numeric base type and the method name before comparing
    # the full signature, even if there is only one body candidate.
    # Several record kinds answer these methods with a bare false or
    # undefined. Select the concrete method and receiver together.
    if rule.clause in namespace_schema.INTERNAL:
        return [(name, obj) for name, obj in candidates if "InternalMethodHead" in obj["head"]
                and entry_names(obj["head"]) == (rule.name,)]
    if rule.clause in DECLARATIVE_METHODS or rule.clause in MODULE_METHODS or rule.clause in module_schema.METHODS:
        return [(name, obj) for name, obj in candidates if operation_name(obj["head"]) == rule.name]
    if "::" in rule.name:
        return [(name, obj) for name, obj in candidates
                if "NumericMethodHead" in obj["head"] and operation_name(obj["head"]) == rule.name]
    if rule.clause not in UNBOX_BUILTINS:
        return candidates
    return [(name, obj) for name, obj in candidates
            if "BuiltinHead" in obj["head"] and signature(obj["head"]) == rule.header]


def branch(step):
    test = unwrap(step, "IfStep")
    require(test["elseStep"] is None, "unexpected else on terminating branch")
    return test["cond"], test["thenStep"]


def type_test(cond):
    test = unwrap(cond, "TypeCheckCondition")
    require(test["negation"] is False, "negated receiver type")
    ty, = test["ty"]
    return test["expr"], ty


def read(expr, name, field):
    data = unwrap(unwrap(expr, "ReferenceExpression")["ref"], "Access")
    require(variable(data["base"]) == name and data["name"] == field
            and data["kind"] == {"Field": {}} and data["form"] == {"Dot": {}}, "expected the guarded slot")


def returned(step):
    return unwrap(step, "ReturnStep")["expr"]


def check_value(rule, body):
    primitive, boxed, error = block(body)
    cond, then = branch(primitive)
    expr, ty = type_test(cond)
    name = reference(expr)
    kind = ty.removeprefix("a ")
    require(kind in PRIMITIVES and ty == f"a {kind}" and rule.name == f"This{kind}Value", "primitive type mismatch")
    require(f"_{name}_" == rule.parameters[0][0] and name == reference(returned(then)), "wrong returned primitive")

    guard, load = branch(boxed)
    pair = unwrap(guard, "CompoundCondition")
    obj, obj_type = type_test(pair["left"])
    require(pair["op"] == {"And": {}} and reference(obj) == name and obj_type == "an Object", "missing Object guard")
    test = unwrap(pair["right"], "HasFieldCondition")
    field = kind + "Data"
    require(test["negation"] is False and test["form"] == {"InternalSlot": {}} and test["tyOpt"] is None
            and variable(test["ref"]) == name and test["field"] == [{"FieldLiteral": {"name": field}}],
            "expected a positive slot test on the receiver")
    steps = block(load)
    saved = None
    if "LetStep" in steps[0]:
        let = unwrap(steps.pop(0), "LetStep")
        saved = variable(let["variable"])
        require(saved != name, "shadowed receiver")
        read(let["expr"], name, field)
    assertion, result = steps
    data, expected = type_test(unwrap(assertion, "AssertStep")["cond"])
    require(expected == ty, "wrong asserted type")
    for value in (data, returned(result)):
        if saved is None:
            read(value, name, field)
        else:
            require(reference(value) == saved, "lost the slot value")
    require(unwrap(error, "ThrowStep") == {"name": "TypeError"}, "wrong error for invalid receiver")
    constructor = "Str" if kind == "String" else kind
    return f"""theorem ESMeta::this_{kind.lower()}_agrees<S>(rt: Receiver<S>, v: Value, s: S):
    rt.this_{kind.lower()}_value(v).run(s) = match v {{
        {constructor}(x) => (Ok(x), s),
        Object(id) => match rt.slots(s, id).{kind.lower()}_data {{
            Some(x) => (Ok(x), s),
            None => rt.ops.error(TypeError).run(s),
        }},
        _ => rt.ops.error(TypeError).run(s),
    }}
{{
    match v {{ Object(_) => Refl(), _ => Refl() }}
}}"""


def spelling(step):
    string = unwrap(returned(step), "StringLiteral")
    require(string["form"] == {"SyntaxLiteral": {}} and string["s"] in ("true", "false"), "expected Boolean text")
    return "Value::string(" + str(list(string["s"].encode("ascii"))) + ")"


def witness(rule, body):
    if rule.clause not in UNBOX_BUILTINS:
        return check_value(rule, body)
    kind, _, suffix = rule.name.partition(".prototype")
    steps = block(body)
    if len(steps) == 1:
        expr = returned(steps[0])
        constructor = "Str" if kind == "String" else kind
        action = f"map(λ x => {constructor}(x))"
    else:
        require(rule.name == "Boolean.prototype.toString", "unexpected method body")
        first, test, no = steps
        let = unwrap(first, "LetStep")
        expr = let["expr"]
        cond, yes = branch(test)
        eq = unwrap(cond, "IsAreCondition")
        left, = eq["left"]
        require(eq["negation"] is False and reference(left) == variable(let["variable"])
                and eq["right"] == [{"TrueLiteral": {}}], "expected a test of the unboxed Boolean")
        action = f"bind(λ x => if x {{ Eval::pure({spelling(yes)}) }} else {{ Eval::pure({spelling(no)}) }})"
    name, args = operation(checked(expr))
    require(name == f"This{kind}Value" and args == [{"ThisLiteral": {"hasArticle": False}}], "wrong receiver call")
    method = {".valueOf": "value_of", ".toString": "to_string", "[Symbol.toPrimitive]": "to_primitive"}[suffix]
    symbol = kind.lower() + "_" + method
    param, arg = (", hint: Value", ", hint") if method == "to_primitive" else ("", "")
    return f"""theorem ESMeta::{symbol}_agrees<S>(rt: Receiver<S>, v: Value{param}):
    rt.{symbol}(v{arg}) = rt.this_{kind.lower()}_value(v).{action}
{{ Refl() }}"""
