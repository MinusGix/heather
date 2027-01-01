"""Read ESMeta's five arguments object methods independently of the text reader.

Preserve the distinction between the caller's descriptor and the copy,
the two different receivers, and the two maps touched by deletion.
"""
import arguments_schema as schema
from arguments_tree import normal, perform
from closure_tree import assign, op
from declarative_tree import boolean, branch, field, ref, returned, var
from structured import block, require, unwrap, variable

YES, NO, MISSING = {"TrueLiteral": {}}, {"FalseLiteral": {}}, {"UndefinedLiteral": {}}
WRITABLE = "The following Set will succeed, since formal parameters mapped by arguments objects are always writable"


def test(expr, right=YES):
    return {"IsAreCondition": {"left": [expr], "negation": False, "right": [right]}}


def both(left, right):
    return {"CompoundCondition": {"left": left, "op": {"And": {}}, "right": right}}


def present(d, name, *, absent=False):
    return {"HasFieldCondition": {"ref": d, "negation": absent, "field": [{"FieldLiteral": {"name": name}}],
                                  "form": {"Field": {}}, "tyOpt": None}}


def thrown(name, *args):
    return {"ReturnIfAbruptExpression": {"expr": op(name, *args), "check": True}}


def when(step, cond):
    return block(branch(step, cond)[0])


def one(step, cond):
    single, = when(step, cond)
    return single


def assertion(step, text):
    require(unwrap(step, "AssertStep")["cond"] == {
        "ExpressionCondition": {"expr": {"YetExpression": {"str": text, "block": None}}}}, "changed mapping assertion")


def remove(step, table, key):
    call = {"access": field(table, "Delete"), "args": [key], "tag": {"None": {}}}
    require(perform(step) == {"InvokeMethodExpression": call}, "expected private deletion")


def update(steps, table, key, value):
    guarantee, write = steps
    assertion(guarantee, WRITABLE)
    call = perform(write)
    strict = unwrap(call, "InvokeAbstractOperationExpression")["args"][-1]
    require(call == op("Set", ref(table), key, value, strict), "wrong parameter assignment")
    return boolean(strict)


def witness(rule, body, prose):
    obj = var(rule.receiver[1:-1])
    prop, *args = [var(name[1:-1]) for name, _ in rule.parameters]
    k = ref(prop)
    bound = set(map(variable, (obj, prop, *args)))

    def bind(step, expr):
        node = unwrap(step, "LetStep")
        name = variable(node["variable"])
        require(node["expr"] == expr and name not in bound, "wrong arguments method binding")
        bound.add(name)
        return node["variable"]

    def link(source, guard):
        table = bind(source, ref(field(obj, "ParameterMap")))
        hit = bind(guard, normal(op("HasOwnProperty", ref(table), k)))
        return table, ref(hit)

    steps = block(body)
    if rule.clause == schema.WRITE:
        v, receiver = map(ref, args)
        choose, assign_value, result = steps
        different, same = branch(choose, test(op("SameValue", ref(obj), receiver), NO), otherwise=True)
        table, hit = link(*block(same))
        skip, = block(different)
        require(unwrap(skip, "LetStep") == {"variable": hit["ReferenceExpression"]["ref"], "expr": NO},
                "the foreign receiver must skip the private write")
        require(prose == [WRITABLE], "wrong setter assertion")
        strict = update(when(assign_value, test(hit)), table, k, v)
        require(returned(result) == thrown("OrdinarySet", ref(obj), k, v, receiver), "lost OrdinarySet receiver")
        return setter(strict)
    if rule.clause == schema.OWN:
        lookup, missing, source, guard, found, result = steps
        d = bind(lookup, op("OrdinaryGetOwnProperty", ref(obj), k))
        miss, _ = branch(missing, test(ref(d), MISSING))
        require(not prose and returned(miss) == MISSING, "must return a missing descriptor before mapping")
        table, hit = link(source, guard)
        assign(one(found, test(hit)), d, "Value", normal(op("Get", ref(table), k)))
        require(returned(result) == ref(d), "return the public descriptor")
        return OWN
    table, hit = link(*steps[:2])
    if rule.clause == schema.READ:
        receiver, = args
        fallback, check, result = steps[2:]
        miss, _ = branch(fallback, test(hit, NO))
        require(returned(miss) == thrown("OrdinaryGet", ref(obj), k, ref(receiver)), "lost OrdinaryGet receiver")
        text = f"_{variable(table)}_ contains a formal parameter mapping for _{variable(prop)}_"
        assertion(check, text)
        require(prose == [text] and returned(result) == normal(op("Get", ref(table), k)), "wrong private read")
        return GET
    if rule.clause == schema.DELETE:
        erase, guard, result = steps[2:]
        ok = bind(erase, thrown("OrdinaryDelete", ref(obj), k))
        remove(one(guard, both(test(ref(ok)), test(hit))), table, k)
        require(not prose and returned(result) == ref(ok), "must return the public deletion status")
        return DELETE

    require(rule.clause == schema.DEFINE, "unknown arguments method")
    d, = args
    initial, data, check, exit_step, success, result = steps[2:]
    edit = bind(initial, ref(d))
    decision = one(data, both(test(hit), test(op("IsDataDescriptor", ref(d)))))
    lock = both(present(d, "Writable"), test(ref(field(d, "Writable")), NO))
    copy, save = when(decision, both(present(d, "Value", absent=True), lock))
    text = f"Set _{variable(edit)}_ to a copy of _{variable(d)}_."
    require(prose == [text, WRITABLE] and unwrap(copy, "YetStep")["expr"] == {
        "YetExpression": {"str": text, "block": None}}, "wrong descriptor copy")
    assign(save, edit, "Value", normal(op("Get", ref(table), k)))
    allowed = bind(check, normal(op("OrdinaryDefineOwnProperty", ref(obj), k, ref(edit))))
    refused = boolean(returned(branch(exit_step, test(ref(allowed), NO))[0]))
    accessor, other = branch(one(success, test(hit)), test(op("IsAccessorDescriptor", ref(d))), otherwise=True)
    erase, = block(accessor)
    remove(erase, table, k)
    write, cut = block(other)
    strict = update(when(write, present(d, "Value")), table, k, ref(field(d, "Value")))
    remove(one(cut, lock), table, k)
    return definition(strict, refused, boolean(returned(result)))


OWN = """theorem esmeta_arguments_own<S>(a: Arguments::Runtime<S>, key: PropertyKey):
    a.own(key) = a.store.ops().own(a.id, key).bind(λ desc => match desc {
        None => Eval::pure(None),
        Some(p) => a.linked(key).bind(λ hit => if hit {
            a.access().get_object(a.table, key).map(λ v => Some(ValueOnly(v).describe().amend(p)))
        } else {
            Eval::pure(Some(p))
        }),
    })
{
    Refl()
}"""


GET = """theorem esmeta_arguments_get<S>(a: Arguments::Runtime<S>, key: PropertyKey, r: Value):
    a.get(key, r) = a.linked(key).bind(λ hit => if ! hit {
        a.dispatch(a.own, a.define).get(a.id, key, r, a.parent(a.dispatch(a.own, a.define)))
    } else {
        a.access().get_object(a.table, key)
    })
{
    Refl()
}"""


def setter(strict):
    return f"""theorem esmeta_arguments_set<S>(a: Arguments::Runtime<S>, key: PropertyKey, v, r: Value):
    a.set(key, v, r) = (if ! Object(a.id).same_value(r) {{ Eval::pure(false) }} else {{ a.linked(key) }}).bind(λ hit =>
        (if hit {{ a.access().set_object(a.table, key, v, {strict}) }} else {{ Eval::pure(()) }}).bind(λ _ =>
            a.dispatch(a.own, a.define).set(a.id, key, v, r, a.parent(a.dispatch(a.own, a.define)))))
{{
    Refl()
}}"""


DELETE = """theorem esmeta_arguments_delete<S>(a: Arguments::Runtime<S>, key: PropertyKey):
    a.delete(key) = a.linked(key).bind(λ hit =>
        a.dispatch(a.own, a.define).delete(a.id, key, a.store.slots.remove).bind(λ ok =>
            (if ok && hit { a.unlink(key).map(λ _ => ()) } else { Eval::pure(()) }).map(λ _ => ok)))
{
    Refl()
}"""


def definition(strict, refused, done):
    return f"""theorem esmeta_arguments_snapshot<S>(a: Arguments::Runtime<S>, key: PropertyKey, d: PropertyDescriptor, hit: Bool):
    a.request(key, d, hit) = if hit && d.is_data() && ! d.value().is_some() && d.writable() == Some(false) {{
        a.access().get_object(a.table, key).map(λ v => d with {{ fields = ValueField(v, d.writable()) }})
    }} else {{
        Eval::pure(d)
    }}
{{
    Refl()
}}

theorem esmeta_arguments_update<S>(a: Arguments::Runtime<S>, key: PropertyKey, d: PropertyDescriptor):
    a.after(key, d) = if d.is_accessor() {{
        a.unlink(key).map(λ _ => ())
    }} else {{
        (match d.value() {{
            None => Eval::pure(()),
            Some(v) => a.access().set_object(a.table, key, v, {strict}),
        }}).bind(λ _ => if d.writable() == Some(false) {{
            a.unlink(key).map(λ _ => ())
        }} else {{
            Eval::pure(())
        }})
    }}
{{
    Refl()
}}

theorem esmeta_arguments_define<S>(a: Arguments::Runtime<S>, key: PropertyKey, d: PropertyDescriptor):
    a.define(key, d) = a.linked(key).bind(λ hit => a.request(key, d, hit).bind(λ edit =>
        a.check(a.own).define_own(a.id, key, edit).bind(λ ok =>
            if ! ok {{ Eval::pure({refused}) }} else {{
                (if hit {{ a.after(key, d) }} else {{ Eval::pure(()) }}).map(λ _ => {done})
            }})))
{{
    Refl()
}}"""
