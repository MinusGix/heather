"""Read ESMeta's dedicated ForEachOwnPropertyKey nodes, including their sort order."""
from batch_tree import and_test
from descriptor_tree import result
from source import LIST_KEYS, SORT_KEYS
from structured import block, reference, require, unwrap, variable
from typed_create_tree import local
from typed_key_tree import invoke


def is_index(node, key, negative):
    pred = unwrap(node, "PredicateCondition")
    require(reference(pred["expr"]) == key and pred["op"] == {"ArrayIndex": {}}
            and pred["negation"] is negative, "expected array-index test on this key")


def is_type(node, key, kind):
    test = unwrap(node, "TypeCheckCondition")
    require(reference(test["expr"]) == key and test["ty"] == ["a " + kind]
            and test["negation"] is False, f"expected a {kind} key")


def segment(node, obj, out):
    each = unwrap(node, "ForEachOwnPropertyKeyStep")
    key = variable(each["key"])
    require(variable(each["obj"]) == obj and key not in (obj, out), "wrong key source or shadowing")
    push, = block(each["body"])
    append = unwrap(push, "AppendStep")
    require(reference(append["elem"]) == key and variable(append["ref"]) == out,
            "expected the iteration key to be appended to the fresh list")
    require(each["ascending"] is True, "descending traversal of the object's keys")
    cond = each["cond"]
    if each["order"] == {"NumericIndexOrder": {}}:
        is_index(cond, key, False)
        return "merge_sort(PropertyKey::rank, xs.filter(λ k => k.array_index().is_some()))"
    require(each["order"] == {"ChronologicalOrder": {}}, "expected creation order")
    if "CompoundCondition" in cond:
        left, right = and_test(cond)
        is_type(left, key, "String")
        is_index(right, key, True)
        return "xs.filter(λ k => ! k.symbol() && ! k.array_index().is_some())"
    is_type(cond, key, "Symbol")
    return "xs.filter(PropertyKey::symbol)"


def witness(rule, body, prose):
    require(not prose, "unparsed steps in own key enumeration")
    if rule.clause == LIST_KEYS:
        call, = block(body)
        invoke(result(call), "OrdinaryOwnPropertyKeys", rule.receiver[1:-1])
        return """theorem ESMeta::own_keys_agrees<S>(history: KeyHistory<S>, obj: ℕ, s: S):
    history.own_keys(obj).run(s) = (Ok(history.ordinary(obj, s)), s)
{
    Refl()
}"""
    require(rule.clause == SORT_KEYS, "expected ordinary keys")
    obj = rule.parameters[0][0][1:-1]
    init, *loops, ret = block(body)
    out, expr = local(init)
    require(out != obj and reference(result(ret)) == out, "expected return of the accumulated list")
    require(unwrap(expr, "ListExpression")["form"] == {"EmptyList": {"isNewUsed": True, "typeDesc": None}},
            "expected a fresh empty list")
    groups = [segment(step, obj, out) for step in loops]
    require(len(groups) == len(set(groups)) == 3, "expected all three distinct key traversals")
    parts = " ++ ".join(groups)
    return f"""fn ESMeta::enumerate(xs: List<PropertyKey>) → List<PropertyKey> {{
    {parts}
}}

theorem ESMeta::ordinary_keys_agrees<S>(history: KeyHistory<S>, obj: ℕ, s: S):
    history.ordinary(obj, s) = ESMeta::enumerate(history.created(obj, s))
{{
    Refl()
}}"""
