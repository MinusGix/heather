"""Check Reflect target validation, presence tests, effects and the actual internal call."""
from reflect_emit import ordinary, signature
from source import REFLECT_DELETE, REFLECT_GET, REFLECT_HAS, REFLECT_SET
from structured import block, checked, operation, reference, require, unwrap, variable
from typed_create_tree import local
from view_tree import check


def object_guard(step, target):
    guard = unwrap(step, "IfStep")
    cond = unwrap(guard["cond"], "TypeCheckCondition")
    require(cond["negation"] is True and cond["ty"] == ["an Object"] and reference(cond["expr"]) == target,
            "expected non-object check")
    require(guard["elseStep"] is None, "unexpected alternative to the target check")
    error = unwrap(guard["thenStep"], "ThrowStep")["name"]
    require(error in ("TypeError", "RangeError"), "unexpected throw")
    return error


def default(step, receiver, inputs):
    guard = unwrap(step, "IfStep")
    cond = unwrap(guard["cond"], "PredicateCondition")
    require(cond["negation"] is True and cond["op"] == {"Present": {}} and reference(cond["expr"]) == receiver,
            "expected an absent receiver, including the negation")
    require(guard["elseStep"] is None, "unexpected receiver branch")
    put, = block(guard["thenStep"])
    update = unwrap(put, "SetStep")
    require(variable(update["ref"]) == receiver, "not updating the receiver")
    arg = reference(update["expr"])
    require(arg in inputs, "unavailable default receiver")
    return inputs[arg]


def dispatch(step, target, method, args):
    returned = checked(unwrap(step, "ReturnStep")["expr"])
    call = unwrap(returned, "InvokeMethodExpression")
    access = unwrap(call["access"], "Access")
    require(access["name"] == method and access["kind"] == {"Field": {}} and access["form"] == {"Dot": {}}
            and variable(access["base"]) == target, "unexpected internal method or base")
    require(call["tag"] == {"AfterCall": {"c": "effects"}}, "missing user-code annotation")
    require(list(map(reference, call["args"])) == args, "unexpected internal method arguments")


def witness(rule, body, prose):
    check(rule, body, prose)
    target, raw, *extra = [arg[1:-1] for arg, _ in rule.parameters]
    first, second, *rest = block(body)
    error = object_guard(first, target)
    key, expr = local(second)
    name, args = operation(checked(expr))
    require(name == "ToPropertyKey" and list(map(reference, args)) == [raw], "wrong property key conversion")
    require(key not in (target, raw, *extra), "shadowed binding")
    receiver = ""
    if rule.clause in (REFLECT_GET, REFLECT_SET):
        inputs = {target: "target", raw: "input"}
        if rule.clause == REFLECT_SET:
            inputs[extra[0]] = "value"
        fallback = default(rest.pop(0), extra[-1], inputs)
        receiver = f"""let selected := match receiver {{
                None => {fallback},
                Some(r) => r,
            }};
            """
    ret, = rest
    internal = {REFLECT_DELETE: "Delete", REFLECT_GET: "Get", REFLECT_HAS: "HasProperty", REFLECT_SET: "Set"}[rule.clause]
    dispatch(ret, target, internal, [key, *extra])
    method, _, params, args, hook = signature(rule.clause)
    public, supplied, call = ordinary(rule.clause, params, args, method)
    params = ", ".join(params)
    binders = ", ".join(public)
    operands = {REFLECT_DELETE: "", REFLECT_GET: ", selected", REFLECT_HAS: "", REFLECT_SET: ", value, selected"}[rule.clause]
    return f"""fn ESMeta::reflect_{method}<S, A>({params}, call: {hook}) → Eval<S, A> {{
    match target {{
        Object(obj) => {{
            let k <- vm.to_property_key(symbol, digits, input);
            {receiver}call(obj, k{operands})
        }},
        _ => vm.ops.error({error}),
    }}
}}

theorem ESMeta::reflect_{method}_agrees<S, A>({binders}, call: {hook}):
    Calls::dispatch_{method}({args}, call) = ESMeta::reflect_{method}({args}, call)
        ∧ Calls::reflect_{method}({supplied}) = ESMeta::reflect_{method}({args}, {call})
{{
    ⟨Refl(), Refl()⟩
}}"""
