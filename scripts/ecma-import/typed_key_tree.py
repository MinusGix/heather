"""Project ESMeta's canonical key, receiver comparison, and method dispatch.

The String-to-Number and Number-to-String calls in this clause assert
normal completion. Keep these nodes separate from effectful ? calls.
"""
from creation_tree import steps
from descriptor_tree import attribute, invocation, present
from source import ORDINARY_OWN, INDEX_OWN, INDEX_DEFINE, INDEX_DELETE, CANONICAL, INDEX_GET, INDEX_HAS, INDEX_SET
from structured import block, checked, operation, reference, require, unwrap, variable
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


def normal(expr, name, *args):
    call = unwrap(expr, "ReturnIfAbruptExpression")
    require(call["check"] is False, "missing normal completion assertion")
    invoke(call["expr"], name, *args)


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


def ordinary_own(rule, body, prose):
    # ESMeta leaves the existence guard and the cell lookup in prose.
    # Require the exact two steps in place and recover every field copy.
    require(len(prose) == 2 and tuple(steps(body, prose)) == rule.steps,
            "expected two ordinary lookup steps in prose and a matching descriptor copy")
    first, init, lookup, branch, enum, conf, ret = block(body)
    obj, key = (name for name, _ in rule.parameters)
    data = unwrap(branch, "IfStep")
    test = unwrap(data["cond"], "PredicateCondition")
    cell = reference(test["expr"])
    require(prose == [f"If {obj} does not have an own property with key {key}, return *undefined*.",
                      f"Let _{cell}_ be {obj}'s own property whose key is {key}."], "unexpected lookup prose")
    name, _ = local(init)
    require(len({obj, key, "_" + cell + "_", "_" + name + "_"}) == 4 and reference(result(ret)) == name,
            "rebound or missing property descriptor")
    require(test["op"] == {"DataProperty": {}}, "expected a data test")
    value, writable = block(data["thenStep"])
    guard, getter, setter = block(data["elseStep"])
    other = unwrap(unwrap(guard, "AssertStep")["cond"], "PredicateCondition")
    require(other["op"] == {"AccessorProperty": {}} and reference(other["expr"]) == cell,
            "wrong accessor assertion")
    for item, field in zip((value, writable, getter, setter, enum, conf),
                           ("Value", "Writable", "Get", "Set", "Enumerable", "Configurable"), strict=True):
        update = unwrap(item, "SetStep")
        target = unwrap(update["ref"], "Access")
        attr = unwrap(unwrap(update["expr"], "ReferenceExpression")["ref"], "ValueOf")
        source = unwrap(attr["base"], "Access")
        require(variable(target["base"]) == name and variable(source["base"]) == cell
                and source["name"] == target["name"] == field, "attribute copy changed")
    print("OrdinaryGetOwnProperty: checked the existence guard and property selection in prose")
    return """match slots.lookup(id, key, s) {
        None => None,
        Some(DataProperty(x, w, e, c)) => Some(DataProperty(x, w, e, c)),
        Some(AccessorProperty(g, p, e, c)) => Some(AccessorProperty(g, p, e, c)),
    }"""


def own(step, obj, index):
    binding, missing, ret = block(step)
    name, expr = local(binding)
    require(name not in (obj, index), "shadowed element input")
    invoke(expr, "TypedArrayGetElement", obj, index)
    cond, ret_absent = branch(missing)
    left, right = pair(cond)
    require(reference(left) == name and right == result(ret_absent) == {"UndefinedLiteral": {}},
            "expected an absent property for undefined")
    record = unwrap(result(ret), "RecordExpression")
    require(record["tname"] == "PropertyDescriptor", "expected a complete property descriptor")
    fields = [(unwrap(key, "FieldLiteral")["name"], value) for key, value in record["fields"]]
    require([k for k, _ in fields] == ["Value", "Writable", "Enumerable", "Configurable"]
            and reference(fields[0][1]) == name, "descriptor fields or value changed")
    flags = ", ".join(bit(v) for _, v in fields[1:])
    return f"""match number {{
        None => Eval::mk(λ before => (Ok(Some(slots.get_own(t.id, key, before))), before)),
        Some(i) => t.m.get_element(t.view, i).map(λ result => result.map(λ x => match x {{
            Undefined => None,
            _ => Some(DataProperty(x, {flags})),
        }})),
    }}"""


def deletion(step, obj, index):
    guard, rest = block(step)
    cond, stop = branch(guard)
    call, expected = pair(cond)
    invoke(call, "IsValidIntegerIndex", obj, index)
    early, late = bit(result(stop)), bit(result(rest))
    yes, no = (early, late) if bit(expected) == "true" else (late, early)
    return f"""match number {{
        None => slots.methods(t.ordinary).delete(t.id, key, slots.remove).map(λ r => Some(r)),
        Some(i) => t.m.valid_index(t.view, i).map(λ seen => seen.map(λ ok => if ok {{ {yes} }} else {{ {no} }})),
    }}"""


def definition(step, obj, index, desc):
    valid, config, enum, access, write, assign, finish = block(step)
    check_valid, stop = branch(valid)
    test, expected = pair(check_valid)
    invoke(test, "IsValidIntegerIndex", obj, index)
    invalid = bit(expected)
    success = bit(result(finish))

    def field(expr):
        return attribute(unwrap(expr, "ReferenceExpression")["ref"], desc)

    def limit(node, name):
        condition, action = branch(node)
        if name == "Accessor":
            flag, value = "desc.is_accessor()", invocation(condition, "IsAccessorDescriptor", desc)
            has = ""
        else:
            both = unwrap(condition, "CompoundCondition")
            left, right = pair(both["right"])
            require(both["op"] == {"And": {}} and present(both["left"], desc) == field(left) == name,
                    f"expected a guarded read of {name}")
            src = {"Configurable": "configurable", "Enumerable": "enumerable", "Writable": "writable()"}[name]
            has, flag, value = f"desc.{src}.is_some() && ", f"desc.{src}.unwrap_or(false)", bit(right)
        expr = ("" if value == "true" else "! ") + flag
        return f"if {has}{expr} {{ Some({bit(result(action))}) }} else "

    limits = (limit(config, "Configurable") + limit(enum, "Enumerable") + limit(access, "Accessor")
              + limit(write, "Writable") + "{ None }")
    has, effect = branch(assign)
    name, args = operation(checked(unwrap(effect, "PerformStep")["expr"]))
    target, key, assigned = args
    require(name == "TypedArraySetElement" and reference(target) == obj and reference(key) == index
            and present(has, desc) == field(assigned) == "Value", "expected guarded element assignment")
    return f"""match number {{
        None => store.ops().define_own(t.id, key, desc).map(λ accepted => Some(accepted)),
        Some(i) => {{
            let current <- t.m.valid_index(t.view, i);
            match current {{
                None => Eval::pure(None),
                Some({invalid}) => Eval::pure(Some({bit(result(stop))})),
                Some({"false" if invalid == "true" else "true"}) => {{
                    let first := {limits};
                    match first {{
                        Some(r) => Eval::pure(Some(r)),
                        None => match desc.value() {{
                            None => Eval::pure(Some({success})),
                            Some(value) => t.m.set_element(t.symbol, t.policy, t.view, i, value, nan).map(λ x => x.map(λ _ => {success})),
                        }},
                    }}
                }},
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
    split = """let number := match key {
        StringKey(s) => s.numeric_index(t.policy, t.digits),
        SymbolKey(_) => None,
    };
    """
    require(name not in (key, obj, *args), "rebound numeric index")
    if rule.clause == INDEX_OWN:
        invoke(result(ordinary), "OrdinaryGetOwnProperty", obj, key)
        return split + own(step, obj, name)
    if rule.clause == INDEX_DEFINE:
        normal(result(ordinary), "OrdinaryDefineOwnProperty", obj, key, *args)
        return split + definition(step, obj, name, *args)
    if rule.clause == INDEX_DELETE:
        normal(result(ordinary), "OrdinaryDelete", obj, key)
        return split + deletion(step, obj, name)
    fallback = checked(result(ordinary))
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
    elif rule.clause == ORDINARY_OWN:
        expr = ordinary_own(rule, body, prose)
        generic = "<S>"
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
