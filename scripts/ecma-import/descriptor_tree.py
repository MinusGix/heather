"""Project ESMeta field presence, default records and updates without printed steps."""
from source import DESC_ACCESS, DESC_COMPLETE, DESC_DATA, DESC_GENERIC
from structured import block, operation, reference, require, unwrap, variable

NAMES = {
    DESC_ACCESS: "is_accessor", DESC_DATA: "is_data", DESC_GENERIC: "is_generic", DESC_COMPLETE: "complete",
}


def boolean(expr):
    require(expr in ({"TrueLiteral": {}}, {"FalseLiteral": {}}), "expected a boolean literal")
    return "true" if "TrueLiteral" in expr else "false"


def result(step):
    return unwrap(step, "ReturnStep")["expr"]


def branch(step):
    node = unwrap(step, "IfStep")
    require(node["elseStep"] is None, "unexpected alternative in descriptor test")
    return node["cond"], node["thenStep"]


def present(cond, var, missing=False):
    test = unwrap(cond, "HasFieldCondition")
    require(test["negation"] is missing and test["form"] == {"Field": {}} and test["tyOpt"] is None
            and variable(test["ref"]) == var, "changed field presence test")
    field, = test["field"]
    return unwrap(field, "FieldLiteral")["name"]


def attribute(ref, var):
    a = unwrap(ref, "Access")
    require(a["form"] == {"Dot": {}} and a["kind"] == {"Field": {}} and variable(a["base"]) == var,
            "expected an attribute of the bound record")
    return a["name"]


def invocation(test, name, arg):
    condition = unwrap(test, "IsAreCondition")
    left, = condition["left"]
    right, = condition["right"]
    actual, args = operation(left)
    require(condition["negation"] is False and actual == name and list(map(reference, args)) == [arg],
            f"expected {name} of the descriptor")
    return boolean(right)


def predicate(key, nodes, arg):
    first, second, end = nodes
    access = (("Get", "getter"), ("Set", "setter"))
    data = (("Value", "value"), ("Writable", "writable"))
    generic = (("IsAccessorDescriptor", "is_accessor"), ("IsDataDescriptor", "is_data"))
    checks = {DESC_ACCESS: access, DESC_DATA: data, DESC_GENERIC: generic}[key]
    terms = []
    for (field, method), node in zip(checks, (first, second), strict=True):
        cond, then = branch(node)
        query = f"x.{method}()"
        if key == DESC_GENERIC:
            require(invocation(cond, field, arg) == "true", "expected positive kind test")
        else:
            require(present(cond, arg) == field, "changed field in descriptor predicate")
            query += ".is_some()"
        terms.append(f"if {query} {{ {boolean(result(then))} }} else ")
    return "".join(terms) + "{ " + boolean(result(end)) + " }"


def complete(nodes, arg):
    bind, choose, enum, conf, finish = nodes
    step = unwrap(bind, "LetStep")
    local = variable(step["variable"])
    record = unwrap(step["expr"], "RecordExpression")
    require(local != arg and record["tname"] == "Record", "expected a fresh defaults record")
    defaults = {}
    for key, val in record["fields"]:
        field = unwrap(key, "FieldLiteral")["name"]
        require(field not in defaults, "duplicate default")
        if field in ("Get", "Set", "Value"):
            require(val == {"UndefinedLiteral": {}}, "expected undefined as default")
            defaults[field] = "Undefined" if field == "Value" else "None"
        else:
            defaults[field] = boolean(val)
    require(defaults.keys() == {"Value", "Writable", "Get", "Set", "Enumerable", "Configurable"},
            "wrong default record fields")

    def update(node, field, method):
        test, put = branch(node)
        edit = unwrap(put, "SetStep")
        original = unwrap(edit["expr"], "ReferenceExpression")["ref"]
        require(present(test, arg, missing=True) == attribute(edit["ref"], arg)
                == attribute(original, local) == field, f"changed default for {field}")
        return f"x.{method}.unwrap_or({defaults[field]})"

    decision = unwrap(choose, "IfStep")
    cond = unwrap(decision["cond"], "CompoundCondition")
    require(cond["op"] == {"Or": {}}, "changed classification in descriptor completion")
    g = invocation(cond["left"], "IsGenericDescriptor", arg)
    d = invocation(cond["right"], "IsDataDescriptor", arg)
    value, write = block(decision["thenStep"])
    getter, setter = block(decision["elseStep"])
    require(result(finish) == {"EnumLiteral": {"name": "unused"}}, "completion must return unused")
    return f"""let visible := {update(enum, "Enumerable", "enumerable")};
    let change := {update(conf, "Configurable", "configurable")};
    if {"" if g == "true" else "! "}x.is_generic() || {"" if d == "true" else "! "}x.is_data() {{
        DataProperty({update(value, "Value", "value()")}, {update(write, "Writable", "writable()")}, visible, change)
    }} else {{
        AccessorProperty({update(getter, "Get", "getter()")}, {update(setter, "Set", "setter()")}, visible, change)
    }}"""


def witness(rule, body, prose):
    require(not prose, "unparsed descriptor algorithm")
    arg = rule.parameters[0][0][1:-1]
    name = NAMES[rule.clause]
    if rule.clause == DESC_COMPLETE:
        ty, expr = "OwnProperty", complete(block(body), arg)
    else:
        ty, expr = "Bool", predicate(rule.clause, block(body), arg)
    return f"""fn ESMeta::descriptor_{name}(x: PropertyDescriptor) → {ty} {{
    {expr}
}}

theorem ESMeta::descriptor_{name}_agrees(x: PropertyDescriptor):
    x.{name}() = ESMeta::descriptor_{name}(x)
{{
    Refl()
}}"""
