"""Project effectful descriptor reads and both public definitions from ESMeta.

No Ecmarkup reader or rendering of steps. Follow the six independent
sources (string keys), destinations (record fields) and branch polarities.
"""
from descriptor_tree import attribute, boolean, branch, invocation, present, result
from reflect_tree import object_guard
from source import DEFINE_REFLECT, DEFINE_THROW, NON_ENUMERABLE, TO_DESCRIPTOR
from structured import block, checked, operation, reference, require, unwrap
from typed_create_tree import local
from typed_key_tree import invoke, pair
from write_emit import signature
import tree_patterns as t


KEYS = {"get": "GetterKey", "set": "SetterKey", "value": "ValueKey", "writable": "WritableKey",
        "enumerable": "EnumerableKey", "configurable": "ConfigurableKey"}
FIELDS = {"Value": "v", "Writable": "w", "Get": "g", "Set": "p", "Enumerable": "e", "Configurable": "c"}


def error(step):
    name = unwrap(step, "ThrowStep")["name"]
    require(name in ("TypeError", "RangeError"), "unexpected exception in definition")
    return name


def internal(expr, obj, key, desc):
    method = unwrap(checked(expr), "InvokeMethodExpression")
    require(attribute(method["access"], obj) == "DefineOwnProperty"
            and list(map(reference, method["args"])) == [key, desc]
            and method["tag"] == {"AfterCall": {"c": "effects"}}, "wrong definition method, operands or effect tag")


def condition(test, var):
    left, right = pair(test)
    require(reference(left) == var, "wrong Boolean binder")
    return boolean(right)


def throwing(args, nodes):
    action, guard, done = nodes
    flag, expr = local(action)
    require(flag not in args, "reused input as definition result")
    internal(expr, *args)
    test, fail = branch(guard)
    require(result(done) == {"EnumLiteral": {"name": "unused"}}, "throwing definition must return unused")
    return "Unit", f"""let ok <- method(obj, key, desc);
    if ok == {condition(test, flag)} {{ ops.error({error(fail)}) }} else {{ Eval::pure(()) }}"""


def entry(clause, args, nodes):
    target, raw, attributes = args
    guard, first, second, *rest = nodes
    reject = object_guard(guard, target)
    key, convert = local(first)
    invoke(checked(convert), "ToPropertyKey", raw)
    desc, read = local(second)
    invoke(checked(read), "ToPropertyDescriptor", attributes)
    require(len(set(args + [key, desc])) == 5, "shadowed property argument")
    if clause == DEFINE_REFLECT:
        ret, = rest
        internal(result(ret), target, key, desc)
        output, body = "A", "method(id, k, d)"
    else:
        call, ret = rest
        invoke(checked(unwrap(call, "PerformStep")["expr"]), "DefinePropertyOrThrow", target, key, desc)
        require(reference(result(ret)) == target, "wrong Object.defineProperty result")
        output, body = "Value", "vm.ops.define_property_or_throw(id, k, d, method).map(λ _ => target)"
    return output, f"""match target {{
        Object(id) => {{
            let k <- vm.to_property_key(symbol, digits, input);
            let d <- vm.to_property_descriptor(host, attributes);
            {body}
        }},
        _ => vm.ops.error({reject}),
    }}"""


def property_name(expr, name, obj):
    operation_name, args = operation(checked(expr))
    base, key = args
    require(operation_name == name and reference(base) == obj, f"expected {name} of the descriptor object")
    literal = unwrap(key, "StringLiteral")
    require(literal["form"] == {"SyntaxLiteral": {}} and literal["s"] in KEYS, "unknown attribute string")
    return KEYS[literal["s"]]


def compound(cond, op):
    data = unwrap(cond, "CompoundCondition")
    require(data["op"] == {op: {}}, f"expected {op} condition")
    return data["left"], data["right"]


def validate(step, var):
    cond, throw = branch(step)
    left, right = compound(cond, "And")
    input_expr, undef = pair(right, negative=True)
    require(invocation(left, "IsCallable", var) == "false"
            and reference(input_expr) == var and undef == {"UndefinedLiteral": {}}, "wrong accessor validation")
    return error(throw)


def field(obj, desc, lookup, guard, names):
    flag, check = local(lookup)
    name = property_name(check, "HasProperty", obj)
    cond, then = branch(guard)
    when = condition(cond, flag)
    read, *tests, write = block(then)
    var, expr = local(read)
    require(flag != var and names.isdisjoint((flag, var)), "duplicate descriptor binding")
    names.update((flag, var))
    set_field = unwrap(write, "SetStep")
    slot = attribute(set_field["ref"], desc)
    require(slot in FIELDS and reference(set_field["expr"]) == var, "wrong descriptor field assignment")
    if slot in ("Enumerable", "Configurable", "Writable"):
        op, params = operation(expr)
        expr, = params
        require(op == "ToBoolean", "wrong attribute conversion")
        suffix = ".map(λ field => field.map(host.to_boolean))"
    else:
        suffix = ""
    require(property_name(expr, "Get", obj) == name, "mismatched presence and read keys")
    if slot in ("Get", "Set"):
        test, = tests
        rhs = f"accessor({name}, {when}, {validate(test, var)})"
    else:
        require(not tests, "unexpected field check")
        rhs = f"attr({name}, {when}){suffix}"
    return slot, f"let {FIELDS[slot]} <- {rhs};"


def attributes(args, nodes):
    obj, = args
    guard, start, *fields, mixed, ret = nodes
    initial = object_guard(guard, obj)
    desc, expr = local(start)
    empty = unwrap(expr, "RecordExpression")
    require(obj != desc and empty["tname"] == "Property Descriptor" and empty["fields"] == []
            and empty["form"] == {"TextWithNoElement": {"prefix": "a new", "postfix": "that initially has no fields"}},
            "expected a fresh empty descriptor")
    names = {obj, desc}
    reads = {}
    for lookup, test in zip(fields[::2], fields[1::2], strict=True):
        slot, line = field(obj, desc, lookup, test, names)
        require(slot not in reads, "repeated attribute")
        reads[slot] = line
    require(reads.keys() == FIELDS.keys(), "missing attribute")
    accessor, then = branch(mixed)
    guard, = block(then)
    data, reject = branch(guard)
    found = [present(c, desc) for test in (accessor, data) for c in compound(test, "Or")]
    require(found == ["Get", "Set", "Value", "Writable"] and reference(result(ret)) == desc,
            "wrong mixed-descriptor check or result")
    chain = "\n    ".join(reads.values())
    helpers = HELPERS + f"""fn ESMeta::read_fields<S>(host: Host, attr: FieldRead<S>, accessor: MethodRead<S>) → Eval<S, DescriptorInput> {{
    {chain}
    Eval::pure(DescriptorInput::mk(v, w, g, p, e, c))
}}

theorem ESMeta::fields_agree<S>(vm: Calls<S>, host: Host, id: ℕ):
    vm.read_fields(host, id) = ESMeta::read_fields(host, ESMeta::attribute(vm.ops, id), ESMeta::accessor(vm, id))
{{
    have read: vm.ops.read_attribute(id) = ESMeta::attribute(vm.ops, id) := Refl();
    have method: vm.read_accessor(id) = ESMeta::accessor(vm, id) := Refl();
    rw(Calls::read_fields, read, method);
    Refl()
}}

"""
    return helpers, "PropertyDescriptor", f"""match input {{
        Object(id) => {{
            let record <- ESMeta::read_fields(host, ESMeta::attribute(vm.ops, id), ESMeta::accessor(vm, id));
            match record.checked() {{
                None => vm.ops.error({error(reject)}),
                Some(d) => Eval::pure(d),
            }}
        }},
        _ => vm.ops.error({initial}),
    }}"""


HELPERS = """fn ESMeta::attribute<S>(ops: PropertyOps<S>, i: ℕ, k: DescriptorKey, b: Bool) → Eval<S, Option<Value>> {
    let has <- ops.has_property(i, k.key());
    if has == b { ops.get_object(i, k.key()).map(λ x => Some(x)) } else { Eval::pure(None) }
}

fn ESMeta::accessor<S>(vm: Calls<S>, i: ℕ, k: DescriptorKey, b: Bool, err: Allocation) → Eval<S, Option<Option<ℕ>>> {
    let v <- ESMeta::attribute(vm.ops, i, k, b);
    match v {
        None => Eval::pure(None),
        Some(x) => {
            if ! x.is_callable(vm.has_call) && ! (x == Undefined) {
                return vm.ops.error(err);
            }
            let f := match x {
                Object(n) => Some(n),
                _ => None,
            };
            Eval::pure(Some(f))
        },
    }
}

"""


def hidden(inputs, body, prose):
    obj, key, value = inputs
    claim = f"_{obj}_ is an ordinary, extensible object with no non-configurable properties"
    require(prose == [claim], "expected exact ordinary property assertion")
    nodes = block(body)
    require(len(nodes) == 4, "expected assertion, descriptor, definition and return")
    name, _ = local(nodes[1])
    require(name not in inputs, "descriptor shadows an argument")
    fields = [[t.field("Value"), t.read(value)]]
    fields.extend([t.field(attr), t.bit(attr)] for attr in ("Writable", "Enumerable", "Configurable"))
    guard = t.node("ExpressionCondition", expr=t.node("YetExpression", str=claim, block=None))
    flags = t.project(body, t.steps(
        t.node("AssertStep", cond=guard),
        t.let(name, t.node("RecordExpression", tname="PropertyDescriptor", fields=fields,
                           form=t.node("SyntaxLiteral", prefix="the"))),
        t.node("PerformStep", expr=t.op("! DefinePropertyOrThrow", t.read(obj), t.read(key), t.read(name))),
        t.returns(t.node("EnumLiteral", name="unused")),
    ))
    return "Unit", f"""let field := ValueField(v, Some({flags['Writable']}));
    let d := PropertyDescriptor::mk(field, Some({flags['Enumerable']}), Some({flags['Configurable']}));
    ops.define_property_or_throw(obj, key, d, method)"""


def witness(rule, body, prose):
    require(rule.clause == NON_ENUMERABLE or not prose, "unparsed descriptor read or definition step")
    inputs = [k[1:-1] for k, _ in rule.parameters]
    nodes = block(body)
    helpers = ""
    if rule.clause == TO_DESCRIPTOR:
        helpers, output, expr = attributes(inputs, nodes)
    elif rule.clause == DEFINE_THROW:
        output, expr = throwing(inputs, nodes)
    elif rule.clause == NON_ENUMERABLE:
        output, expr = hidden(inputs, body, prose)
    else:
        output, expr = entry(rule.clause, inputs, nodes)
    owner, name, generic, parameters, args = signature(rule.clause)
    params = ", ".join(parameters)
    proof = "Refl()"
    if rule.clause == TO_DESCRIPTOR:
        proof = """match input {
        Object(id) => by rw(Calls::to_property_descriptor, ESMeta::to_property_descriptor, ESMeta::fields_agree),
        _ => Refl(),
    }"""
    return helpers + f"""fn ESMeta::{name}<{generic}>({params}) → Eval<S, {output}> {{
    {expr}
}}

theorem ESMeta::{name}_agrees<{generic}>({params}):
    {owner}::{name}({args}) = ESMeta::{name}({args})
{{
    {proof}
}}"""
