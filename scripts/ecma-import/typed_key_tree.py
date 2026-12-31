"""Project ESMeta's canonical key, receiver comparison, and method dispatch.

The String-to-Number and Number-to-String calls in this clause assert
normal completion. Keep these nodes separate from effectful ? calls.
"""
from source import CANONICAL, INDEX_GET, INDEX_HAS, INDEX_SET
from structured import block, checked, operation, reference, require, unwrap
from typed_create_tree import local
from typed_index_tree import negative_zero
from typed_key_emit import signature
from view_tree import check


def branch(step):
    test = unwrap(step, "IfStep")
    require(test["elseStep"] is None, "unexpected alternative in index dispatch")
    return test["cond"], test["thenStep"]


def pair(condition, negative=False):
    test = unwrap(condition, "IsAreCondition")
    require(test["negation"] is negative, "wrong polarity in key comparison")
    left, = test["left"]
    right, = test["right"]
    return left, right


def result(step):
    return unwrap(step, "ReturnStep")["expr"]


def invoke(expr, name, *expected):
    actual, args = operation(expr)
    require(actual == name and tuple(map(reference, args)) == expected, f"expected {name}{expected}")


def normal(expr, name, arg):
    call = unwrap(expr, "ReturnIfAbruptExpression")
    require(call["check"] is False, "missing normal completion assertion")
    invoke(call["expr"], name, arg)


def canonical(nodes, arg):
    sign, number, spelling, miss = nodes
    cond, ret = branch(sign)
    left, right = pair(cond)
    require(reference(left) == arg and unwrap(right, "StringLiteral") == {"s": "-0", "form": {"SyntaxLiteral": {}}},
            "wrong exceptional String")
    negative_zero(result(ret))
    name, conversion = local(number)
    require(name != arg, "shadowed input string")
    normal(conversion, "ToNumber", arg)
    test, hit = branch(spelling)
    text, original = pair(test)
    normal(text, "ToString", name)
    require(reference(original) == arg and reference(result(hit)) == name, "wrong round-trip test")
    require(result(miss) == {"UndefinedLiteral": {}}, "expected undefined on failed round trip")
    return """if text == JSString::ascii("-0") {
        Some(JSNumber::zero(true))
    } else {
        let parsed := text.to_number(policy);
        if digits.number(parsed) == text { Some(parsed) } else { None }
    }"""


def bit(expr):
    require(expr in ({"TrueLiteral": {}}, {"FalseLiteral": {}}), "expected a Boolean literal")
    return "true" if "TrueLiteral" in expr else "false"


def assignment(step, obj, index, value, receiver):
    same, valid = block(step)
    cond, perform = branch(same)
    test, when = pair(cond)
    invoke(test, "SameValue", obj, receiver)
    op, answer = block(perform)
    invoke(checked(unwrap(op, "PerformStep")["expr"]), "TypedArraySetElement", obj, index, value)
    guard, early = branch(valid)
    predicate, flag = pair(guard)
    invoke(predicate, "IsValidIntegerIndex", obj, index)
    neg = "" if bit(when) == "true" else "! "
    stop = bit(flag)
    other = "true" if stop == "false" else "false"
    return f"""let fallback := t.ordinary.set(t.id, key, value, receiver, t.prototype).map(λ b => Some(b));
    match number {{
        None => fallback,
        Some(x) => {{
            if {neg}Object(t.id).same_value(receiver) {{
                t.m.set_element(t.symbol, t.policy, t.view, x, value, nan).map(λ r => r.map(λ _ => {bit(result(answer))}))
            }} else {{
                let ok <- t.m.valid_index(t.view, x);
                match ok {{
                    None => Eval::pure(None),
                    Some({stop}) => Eval::pure(Some({bit(result(early))})),
                    Some({other}) => fallback,
                }}
            }}
        }},
    }}"""


def method(nodes, rule):
    guard, ordinary = nodes
    obj = rule.receiver[1:-1]
    key, *args = [name[1:-1] for name, _ in rule.parameters]
    condition, steps = branch(guard)
    test = unwrap(condition, "TypeCheckCondition")
    require(test["ty"] == ["a String"] and test["negation"] is False and reference(test["expr"]) == key,
            "expected a String property key test")
    binding, use = block(steps)
    name, call = local(binding)
    invoke(call, "CanonicalNumericIndexString", key)
    cond, step = branch(use)
    number, missing = pair(cond, negative=True)
    require(reference(number) == name and missing == {"UndefinedLiteral": {}}, "wrong canonical index test")
    fallback = checked(result(ordinary))
    split = """let number := match key {
        StringKey(s) => s.numeric_index(t.policy, t.digits),
        SymbolKey(_) => None,
    };
    """
    if rule.clause == INDEX_SET:
        invoke(fallback, "OrdinarySet", obj, key, *args)
        return split + assignment(step, obj, name, *args)
    if rule.clause == INDEX_GET:
        invoke(fallback, "OrdinaryGet", obj, key, *args)
        read, = block(step)
        invoke(result(read), "TypedArrayGetElement", obj, name)
        ordinary_call, indexed = "get(t.id, key, receiver, t.prototype)", "get_element"
    else:
        require(rule.clause == INDEX_HAS, "unknown integer-indexed method")
        invoke(fallback, "OrdinaryHasProperty", obj, key)
        invoke(result(step), "IsValidIntegerIndex", obj, name)
        ordinary_call, indexed = "has(t.id, key, t.prototype)", "valid_index"
    return split + f"""match number {{
        None => t.ordinary.{ordinary_call}.map(λ r => Some(r)),
        Some(x) => t.m.{indexed}(t.view, x),
    }}"""


def witness(rule, body, prose):
    nodes = block(body)
    if rule.clause == CANONICAL:
        require(not prose, "unparsed canonical numeric index step")
        expr = canonical(nodes, rule.parameters[0][0][1:-1])
        generic = ""
    else:
        check(rule, body, prose)
        expr = method(nodes, rule)
        generic = "<S>"
    owner, name, params, args, output = signature(rule.clause)
    return f"""fn ESMeta::{owner}_{name}{generic}({params}) → {output} {{
    {expr}
}}

theorem ESMeta::{owner}_{name}_agrees{generic}({params}):
    {owner}::{name}({args}) = ESMeta::{owner}_{name}({args})
{{
    Refl()
}}"""
