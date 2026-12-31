"""Verify property definition trees, including the six exact gaps in ESMeta.

Project the rejection conditions from the parsed nodes. Attribute creation,
replacement, the field loop and the empty test are unparsed. Check the prose
at each such site and keep its interpretation visible in the witness.
"""
from descriptor_tree import attribute, boolean, branch, invocation, present, result
from source import COMPATIBLE_DESC, DEFINE_ORDINARY
from structured import block, checked, operation, reference, require, unwrap, variable
from typed_key_tree import invoke, pair


def compatible(args, nodes):
    step, = nodes
    op, inputs = operation(result(step))
    target, key, *rest = inputs
    require(op == "ValidateAndApplyPropertyDescriptor" and target == {"UndefinedLiteral": {}}
            and unwrap(key, "StringLiteral") == {"s": "", "form": {"SyntaxLiteral": {}}}
            and list(map(reference, rest)) == args, "changed compatibility check")
    return "PropertyDescriptor", "compatible", "", "d: PropertyDescriptor, ext: Bool, cur: Option<OwnProperty>", (
        "d, ext, cur", "Bool", 'd.validate(ext, cur).apply_at(None, StringKey(JSString::ascii("")), ()).fst')


def ordinary(args, nodes):
    obj, key, desc = args
    own, ext, done = nodes
    lookup, test = unwrap(own, "LetStep"), unwrap(ext, "LetStep")
    method = unwrap(checked(lookup["expr"]), "InvokeMethodExpression")
    require(attribute(method["access"], obj) == "GetOwnProperty" and list(map(reference, method["args"])) == [key]
            and method["tag"] == {"AfterCall": {"c": "effects"}}, "changed own-property lookup or effect tag")
    invoke(checked(test["expr"]), "IsExtensible", obj)
    current, extensible = variable(lookup["variable"]), variable(test["variable"])
    require(len(set(args + [current, extensible])) == 5, "shadowed descriptor local")
    invoke(result(done), "ValidateAndApplyPropertyDescriptor", obj, key, extensible, desc, current)
    return "DefineOps", "define_own", "<S>", "m: DefineOps<S>, o: ℕ, k: PropertyKey, d: PropertyDescriptor", (
        "m, o, k, d", "Eval<S, Bool>", """let old <- m.own(o, k);
    let ext <- m.extensible(o);
    Eval::mk(λ heap => {
        let (b, after) := d.validate(ext, old).apply_at(Some(m.put(o)), k, heap);
        (Ok(b), after)
    })""")


def field(expr, obj):
    return attribute(unwrap(expr, "ReferenceExpression")["ref"], obj)


def both(test):
    cond = unwrap(test, "CompoundCondition")
    require(cond["op"] == {"And": {}}, "expected conjunction of descriptor tests")
    return cond["left"], cond["right"]


def undefined(test, value, negative=False):
    x, y = pair(test, negative)
    require(reference(x) == value and y == {"UndefinedLiteral": {}}, "wrong absent record or object check")


def outcome(step):
    return {"false": "Refuse", "true": "Unchanged"}[boolean(result(step))]


def validated(args, nodes, prose, defaults):
    obj, key, ext, desc, cur = args
    assertion, missing, populated, empty, locked, effects, yes = nodes
    check = unwrap(unwrap(assertion, "AssertStep")["cond"], "TypeCheckCondition")
    require(reference(check["expr"]) == key and check["ty"] == ["a Symbol or a String"]
            and check["negation"] is False, "expected the property key assertion")
    full = unwrap(unwrap(populated, "AssertStep")["cond"], "PredicateCondition")
    require(reference(full["expr"]) == cur and full["negation"] is False
            and full["op"] == {"FullyPopulated": {}}, "expected a complete current descriptor")

    def gap(step, text):
        expr = unwrap(unwrap(step, "YetStep")["expr"], "YetExpression")
        require(expr == {"str": text, "block": None}, f"unexpected unparsed descriptor step {text!r}")

    require(len(prose) == 6, "review unparsed steps in descriptor validation")
    gap(empty, f"If _{desc}_ does not have any fields, return *true*.")
    test, create = branch(missing)
    undefined(test, cur)
    guard, absent, kind, done = block(create)
    closed, no = branch(guard)
    x, y = pair(closed)
    require(reference(x) == ext and boolean(y) == "false", "changed extensibility check")
    absent_test, ok = branch(absent)
    undefined(absent_test, obj)
    require(all(boolean(result(step)) == "true" for step in (ok, done, yes)), "expected successful definition")
    choose = unwrap(kind, "IfStep")
    require(invocation(choose["cond"], "IsAccessorDescriptor", desc) == "true", "wrong creation kind")
    target = f"property named _{key}_ of object _{obj}_"
    source = (f"attributes are set to the value of the corresponding field in _{desc}_ if _{desc}_ has that field, "
              "or to the attribute's <emu-xref href=\"#table-object-property-attributes\">default value</emu-xref> otherwise.")
    for arm, typ, fields in (("thenStep", "accessor", "[[Get]], [[Set]]"), ("elseStep", "data", "[[Value]], [[Writable]]")):
        step, = block(choose[arm])
        gap(step, f"Create an own {typ} {target} whose {fields}, [[Enumerable]], and [[Configurable]] {source}")

    def immutable(cond, k):
        a, b = pair(cond)
        require(field(a, cur) == k and boolean(b) == "false", f"expected false {k} test")

    def supplied(step, k):
        cond, fail = branch(step)
        left, right = both(cond)
        require(present(left, desc) == k, f"expected {k} field")
        return right, outcome(fail)

    def flag(step, k):
        test, ret = supplied(step, k)
        a, b = pair(test)
        require(field(a, desc) == k, f"unexpected read of {k}")
        return boolean(b), ret

    def same(expr, k):
        name, operands = operation(expr)
        a, b = operands
        require(name == "SameValue" and field(a, desc) == field(b, cur) == k, f"expected SameValue for {k}")

    def method(step, k):
        test, ret = supplied(step, k)
        eq, value = pair(test)
        same(eq, k)
        require(boolean(value) == "false", f"wrong method test for {k}")
        return ret

    guard, restrictions = branch(locked)
    immutable(guard, "Configurable")
    conf, enum, compare, which = block(restrictions)
    conf_test, conf_result = flag(conf, "Configurable")
    en, en_result = supplied(enum, "Enumerable")
    a, b = pair(en, True)
    require(field(a, desc) == field(b, cur) == "Enumerable", "expected enumerable mismatch")
    when, different = branch(compare)
    generic, delta = both(when)
    require(invocation(generic, "IsGenericDescriptor", desc) == "false", "expected non-generic edit")
    new, old = pair(delta, True)
    invoke(new, "IsAccessorDescriptor", desc)
    invoke(old, "IsAccessorDescriptor", cur)
    which = unwrap(which, "IfStep")
    require(invocation(which["cond"], "IsAccessorDescriptor", cur) == "true", "wrong kind of current property")
    get, put = block(which["thenStep"])
    get_result, put_result = method(get, "Get"), method(put, "Set")
    cond, data = branch(which["elseStep"])
    immutable(cond, "Writable")
    writable, note, value = block(data)
    writable_test, writable_result = flag(writable, "Writable")
    require(unwrap(note, "NoteStep")["note"] == (
        "SameValue returns *true* for *NaN* values which may be distinguishable by other means. "
        f"Returning here ensures that any existing property of _{obj}_ remains unmodified."), "changed NaN note")
    has, early = branch(value)
    require(present(has, desc) == "Value", "wrong data field presence check")
    same(result(early), "Value")

    def fallback(node, k):
        choice = unwrap(node, "IfStep")
        require(present(choice["cond"], desc) == k, f"wrong replacement flag {k}")
        new = unwrap(choice["thenStep"], "LetStep")
        old = unwrap(choice["elseStep"], "LetStep")
        var = variable(new["variable"])
        require(field(new["expr"], desc) == field(old["expr"], cur) == k
                and variable(old["variable"]) == var and var not in args, f"wrong fallback for {k}")
        return var

    def replace(node, before, after, typ, names):
        choice = unwrap(node, "IfStep")
        left, right = both(choice["cond"])
        require(invocation(left, before, cur) == invocation(right, after, desc) == "true", "wrong replacement case")
        conf, enum, step = block(choice["thenStep"])
        c, e = fallback(conf, "Configurable"), fallback(enum, "Enumerable")
        require(c != e, "shadowed replacement flag")
        gap(step, f"Replace the {target} with {typ} property whose [[Configurable]] and [[Enumerable]] "
                  f"attributes are set to _{c}_ and _{e}_, respectively, and whose {names} {source}")
        return choice["elseStep"]

    guard, update = branch(effects)
    undefined(guard, obj, True)
    change, = block(update)
    second = replace(change, "IsDataDescriptor", "IsAccessorDescriptor", "an accessor", "[[Get]] and [[Set]]")
    last = replace(second, "IsAccessorDescriptor", "IsDataDescriptor", "a data", "[[Value]] and [[Writable]]")
    loop, = block(last)
    require("F" not in args, "shadowed field name")
    gap(loop, f"For each field name _F_ of _{desc}_, set the attribute named _F_ of the {target} "
              f"to the value of _{desc}_'s _F_ field.")
    print("ValidateAndApplyPropertyDescriptor: checked six prose steps for creation, the empty test and updates")

    v, w, g, p, enum, conf = defaults

    def flag_test(field, bit):
        positive = "" if bit == "true" else "! "
        return f"{field}.is_some() && {positive}{field}.unwrap_or(false)"

    def stop(answer):
        return {"Refuse": "Some(false)", "Unchanged": "Some(true)"}[answer]

    expr = f"""match cur {{
        None => if ext {{
            let en := d.enumerable.unwrap_or({enum});
            let cfg := d.configurable.unwrap_or({conf});
            Install(if d.is_accessor() {{
                AccessorProperty(d.getter().unwrap_or({g}), d.setter().unwrap_or({p}), en, cfg)
            }} else {{
                DataProperty(d.value().unwrap_or({v}), d.writable().unwrap_or({w}), en, cfg)
            }})
        }} else {{ {outcome(no)} }},
        Some(origin) => {{
            let early := if d.is_generic() && ! d.enumerable.is_some() && ! d.configurable.is_some() {{ Some(true) }}
            else if origin.configurable() {{ None }}
            else if {flag_test("d.configurable", conf_test)} {{ {stop(conf_result)} }}
            else if d.enumerable.is_some() && ! (d.enumerable.unwrap_or(false) == origin.enumerable()) {{ {stop(en_result)} }}
            else if ! d.is_generic() && ! (d.is_accessor() == origin.describe().is_accessor()) {{ {stop(outcome(different))} }}
            else {{
                match origin {{
                    AccessorProperty(read, write, _, _) => {{
                        let a := PropertyDescriptor::method_value(d.getter().unwrap_or(None));
                        let b := PropertyDescriptor::method_value(d.setter().unwrap_or(None));
                        if d.getter().is_some() && ! a.same_value(PropertyDescriptor::method_value(read)) {{ {stop(get_result)} }}
                        else if d.setter().is_some() && ! b.same_value(PropertyDescriptor::method_value(write)) {{ {stop(put_result)} }}
                        else {{ None }}
                    }},
                    DataProperty(y, b, _, _) => if b {{ None }}
                        else if {flag_test("d.writable()", writable_test)} {{ {stop(writable_result)} }}
                        else {{ d.value().map(λ x => x.same_value(y)) }},
                }}
            }};
            match early {{
                Some(answer) => if answer {{ Unchanged }} else {{ Refuse }},
                None => {{
                    let en := d.enumerable.unwrap_or(origin.enumerable());
                    let cfg := d.configurable.unwrap_or(origin.configurable());
                    Install(match origin {{
                        DataProperty(y, b, _, _) => if d.is_accessor() {{
                            AccessorProperty(d.getter().unwrap_or({g}), d.setter().unwrap_or({p}), en, cfg)
                        }} else {{
                            DataProperty(d.value().unwrap_or(y), d.writable().unwrap_or(b), en, cfg)
                        }},
                        AccessorProperty(read, write, _, _) => if d.is_data() {{
                            DataProperty(d.value().unwrap_or({v}), d.writable().unwrap_or({w}), en, cfg)
                        }} else {{
                            AccessorProperty(d.getter().unwrap_or(read), d.setter().unwrap_or(write), en, cfg)
                        }},
                    }})
                }},
            }}
        }},
    }}"""
    return "PropertyDescriptor", "validate", "", "d: PropertyDescriptor, ext: Bool, cur: Option<OwnProperty>", (
        "d, ext, cur", "Definition", expr)


def witness(rule, body, prose):
    names = [k[1:-1] for k, _ in rule.parameters]
    if rule.clause in (DEFINE_ORDINARY, COMPATIBLE_DESC):
        require(not prose, "unparsed step in validation caller")
        project = ordinary if rule.clause == DEFINE_ORDINARY else compatible
        plan = project(names, block(body))
    else:
        plan = validated(names, block(body), prose, rule.attributes.defaults)
    owner, name, generic, params, (args, output, expr) = plan
    return f"""fn ESMeta::property_{name}{generic}({params}) → {output} {{
    {expr}
}}

theorem ESMeta::property_{name}_agrees{generic}({params}):
    {owner}::{name}({args}) = ESMeta::property_{name}({args})
{{
    Refl()
}}"""
