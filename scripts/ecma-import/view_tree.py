"""Check DataView step trees before projecting the observable branches."""
from creation_tree import steps
from element_table import TAGS, XREF
from source import TYPED_OUT, VIEW_METHODS, VIEW_VALUES, VIEW_WRITE
from source import VIEW_BUFFER, VIEW_LENGTH, VIEW_OFFSET, VIEW_OUT, VIEW_RECORD, VIEW_SIZE
from structured import block, checked, operation, require, unwrap
from view_emit import ORDERS, signature


def check(rule, body, prose):
    if rule.clause in VIEW_VALUES:
        size = f"Let _elementSize_ be the Element Size value specified in {XREF} for Element Type _type_."
        require(prose == [size] and rule.elements, "expected precisely the element-size table lookup as prose")
        print(f"{rule.name}: checked the element-size table lookup in prose")
    else:
        require(not prose, f"{rule.name}: unexpected unparsed fragment")
    for i, (actual, expected) in enumerate(zip(steps(body, prose), rule.steps, strict=True), 1):
        if rule.clause in (VIEW_OUT, TYPED_OUT) and i == 6:
            require(actual == "1. Assert: _bufferByteLength_ is a math value." and
                    expected == "1. Assert: _bufferByteLength_ is a non-negative integer.",
                    "unexpected cached length assertion")
            print(f"{rule.name}: ESMeta also widens the cached length assertion to a math value.")
        else:
            require(actual == expected, f"{rule.name} step {i}: got {actual!r}, expected {expected!r}")


def enum_order(arg):
    tag = unwrap(arg, "EnumLiteral")["name"]
    require(tag in ("unordered", "seq-cst"), "unexpected buffer read order")
    return tag


def failure(node):
    return unwrap(unwrap(node, "IfStep")["thenStep"], "ThrowStep")["name"]


def access(key, nodes):
    # The setter has an extra IfStep for the two conversions, and its
    # final buffer operation is a PerformStep followed by a return.
    write = key == VIEW_WRITE
    name, args = operation(unwrap(nodes[5 + write], "LetStep")["expr"])
    require(name == "MakeDataViewWithBufferWitnessRecord" and len(args) == 2, "expected a view witness")
    order = ORDERS["~" + enum_order(args[1]) + "~"]
    first = failure(nodes[7 + write])
    limit = unwrap(nodes[10 + write], "IfStep")
    test = unwrap(limit["cond"], "BinaryCondition")
    require(test["op"] == {"GreaterThan": {}}, "expected strict bounds test")
    second = failure(nodes[10 + write])
    step = "PerformStep" if write else "ReturnStep"
    name, args = operation(unwrap(nodes[12 + write], step)["expr"])
    require(name == ("SetValueInBuffer" if write else "GetValueFromBuffer") and len(args) == 6 + write,
            "unexpected buffer operation")
    require(args[-3] == {"FalseLiteral": {}}, "DataView is not a TypedArray")
    memory = enum_order(args[-2])
    convert = ""
    if write:
        choice = unwrap(nodes[3], "IfStep")
        methods = [operation(checked(unwrap(choice[branch], "LetStep")["expr"]))[0]
                   for branch in ("thenStep", "elseStep")]
        require(methods == ["ToBigInt", "ToNumber"], "expected both numeric branches")
        convert = "\n        let numeric <- p.convert(t, value);"
        mode = "OrderUnordered" if memory == "unordered" else "SeqCst"
        call = f"p.store(r, i.value + start, t, numeric, false, {mode}, little)"
    else:
        mode = ORDERS["~" + memory + "~"]
        call = f"p.load(r, i.value + start, t, false, {mode}, little)"
    action = "write_window" if write else "read_window"
    extra = ", numeric" if write else ""
    signature = ", numeric: Numeric" if write else ""
    window = f"""theorem ESMeta::{action}_agrees<S>(
    p: ViewAccess<S>, r: ViewWitness, i: JSSize, start: ℕ, little: Bool, t: ArrayElement{signature},
): p.{action}(r, i, start, little, t{extra}) = match r.out_of_bounds() {{
    None => Eval::pure(None),
    Some(true) => p.views.vm.ops.error({first}),
    Some(false) => match r.byte_length() {{
        None => Eval::pure(None),
        Some(n) => if n < i.value + t.row().size {{ p.views.vm.ops.error({second}) }} else {{ {call} }},
    }},
}}
{{
    Refl()
}}

"""
    prefix = "write" if write else "read"
    window += f"""theorem ESMeta::{prefix}_at_agrees<S>(
    p: ViewAccess<S>, v: DataView, i: JSSize, flag: Value, t: ArrayElement{signature},
): p.{prefix}_at(v, i, flag, t{extra})
    = p.views.observe(v, {order}, λ r => p.{action}(r, i, v.offset, p.host.to_boolean(flag), t{extra}))
{{
    Refl()
}}

"""
    if write:
        window += """theorem ESMeta::convert_agrees<S>(
    p: ViewAccess<S>, t: ArrayElement, value: Value,
): p.convert(t, value) = if t.is_bigint() {
    p.views.vm.to_bigint(p.symbol, value).map(λ n => AsBigInt(n))
} else {
    p.views.vm.to_number(p.symbol, p.policy, value).map(λ n => AsNumber(n))
}
{
    Refl()
}

"""
    term = f"""p.views.branded(receiver, λ v => {{
        let i <- p.views.vm.to_index(p.symbol, p.policy, request);{convert}
        p.{prefix}_at(v, i, flag, t{extra})
    }})"""
    if not write:
        return window, term
    window += f"""theorem ESMeta::write_agrees<S>(
    p: ViewAccess<S>, receiver, request, flag: Value, t: ArrayElement, value: Value,
): p.write(receiver, request, flag, t, value) = {term}
{{
    Refl()
}}

"""
    return window, "p.write(receiver, request, flag, t, value).map(λ u => u.map(λ _ => Undefined))"


def method(nodes):
    name, args = operation(checked(unwrap(nodes[-1], "ReturnStep")["expr"]))
    require(name in ("GetViewValue", "SetViewValue"), "expected a view operation")
    tag = unwrap(args[3], "EnumLiteral")["name"]
    require(tag in TAGS, "unknown DataView type")
    if args[2] == {"TrueLiteral": {}}:
        endian = "Boolean(true)"
    else:
        missing = "Undefined"
        if len(nodes) == 3:
            default = unwrap(unwrap(nodes[1], "IfStep")["thenStep"], "SetStep")
            require(default["expr"] == {"FalseLiteral": {}}, "unexpected default byte order")
            missing = "Boolean(false)"
        endian = f"match flag {{ None => {missing}, Some(b) => b }}"
    if name == "SetViewValue":
        return f"p.set_value(receiver, request, {endian}, E{TAGS[tag]}, value)"
    return f"p.get_value(receiver, request, {endian}, E{TAGS[tag]})"


def projection(key, body):
    nodes = block(body)
    if key in VIEW_METHODS:
        return method(nodes)
    if key == VIEW_RECORD:
        return """if buffer.is_detached() { Some((ViewWitness::mk(view, buffer, None), events)) } else {
        let observed <- buffer.byte_length(order, agent, events, pick);
        Some((ViewWitness::mk(view, buffer, Some(observed.fst)), observed.snd))
    }"""
    if key == VIEW_OUT:
        tests = unwrap(unwrap(nodes[-2], "IfStep")["cond"], "CompoundCondition")
        require(tests["op"] == {"Or": {}} and
                all(unwrap(tests[side], "BinaryCondition")["op"] == {"GreaterThan": {}} for side in ("left", "right")),
                "unexpected bounds tests")
        return """if w.buffer.is_detached() {
        if w.cached.is_none() { Some(true) } else { None }
    } else {
        let n <- w.cached;
        Some(n < w.view.offset || n < (match w.view.length { None => n, Some(m) => w.view.offset + m }))
    }"""
    if key == VIEW_LENGTH:
        sub = unwrap(unwrap(nodes[-1], "ReturnStep")["expr"], "BinaryExpression")
        require(sub["op"] == {"Sub": {}}, "expected length minus offset")
        return """{
        let bad <- w.out_of_bounds();
        if bad { None } else {
            match w.view.length {
                Some(n) => Some(n),
                None => if w.buffer.is_fixed() { None } else { w.cached.map(λ n => n - w.view.offset) },
            }
        }
    }"""
    if key == VIEW_BUFFER:
        return "m.branded(receiver, λ obj => Eval::pure(Some(Object(obj.buffer))))"
    if key in (VIEW_SIZE, VIEW_OFFSET):
        name, args = operation(unwrap(nodes[3], "LetStep")["expr"])
        require(name == "MakeDataViewWithBufferWitnessRecord" and len(args) == 2, "expected a witness call")
        order = ORDERS["~" + unwrap(args[1], "EnumLiteral")["name"] + "~"]
        error = unwrap(unwrap(nodes[4], "IfStep")["thenStep"], "ThrowStep")["name"]
        result = ("r.byte_length().map(Views::size)" if key == VIEW_SIZE else "Some(Views::size(v.offset))")
        return f"""m.branded(receiver, λ v => m.observe(v, {order}, λ r => match r.out_of_bounds() {{
        None => Eval::pure(None), Some(true) => m.vm.ops.error({error}), Some(false) => Eval::pure({result}),
    }}))"""
    raise ValueError(f"unknown view clause {key}")


def witness(rule, body, prose):
    check(rule, body, prose)
    owner, name, generic, params, _, args = signature(rule.clause)
    if rule.clause in VIEW_VALUES:
        window, value = access(rule.clause, block(body))
    else:
        window, value = "", projection(rule.clause, body)
    return window + f"""theorem ESMeta::{owner}_{name}_agrees{generic}({params}):
    {owner}::{name}({args}) = {value}
{{
    Refl()
}}"""
