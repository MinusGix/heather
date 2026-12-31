"""Project ESMeta's TypedArray initialization and validation trees without the line reader."""
from source import TYPED_INIT
from structured import block, checked, operation, reference, require, unwrap, variable
from typed_create_emit import signature
from typed_tree import ordered
from view_tree import check, failure


def local(step):
    data = unwrap(step, "LetStep")
    return variable(data["variable"]), data["expr"]


def conversion(step, argument):
    name, expr = local(step)
    op, args = operation(checked(expr))
    require(op == "ToIndex" and list(map(reference, args)) == [argument], "expected the checked index conversion")
    return name


def natural(expr, names):
    if "ReferenceExpression" in expr:
        return names[reference(expr)]
    if "DecimalMathValueLiteral" in expr:
        value = unwrap(expr, "DecimalMathValueLiteral")["n"]
        require(type(value) is int and value == 0, "expected a mathematical zero")
        return "0"
    binary = unwrap(expr, "BinaryExpression")
    op, = binary["op"]
    symbol = {"Mod": "%", "Add": "+", "Sub": "-", "Mul": "*", "Div": "/"}[op]
    left, right = (natural(binary[k], names) for k in ("left", "right"))
    return f"({left} {symbol} {right})"


def guard(node, names):
    data = unwrap(unwrap(node, "IfStep")["cond"], "BinaryCondition")
    left, right = (natural(data[k], names) for k in ("left", "right"))
    op, = data["op"]
    if op == "NEq":
        return f"{left} ≠ {right}"
    require(op == "GreaterThan", "expected an upper bound")
    return f"{right} < {left}"


def negative_difference(node, local_name, expr, names):
    # A mathematical subtraction is negative exactly when its left
    # operand is smaller. Comparing a natural difference to zero loses this case.
    test = unwrap(unwrap(node, "IfStep")["cond"], "BinaryCondition")
    sub = unwrap(expr, "BinaryExpression")
    require(test["op"] == {"LessThan": {}} and reference(test["left"]) == local_name
            and natural(test["right"], names) == "0" and sub["op"] == {"Sub": {}}, "expected a negative difference")
    return natural(sub["left"], names) + " < " + natural(sub["right"], names)


def slot(step, name):
    data = unwrap(step, "SetStep")
    access = unwrap(data["ref"], "Access")
    require(access["name"] == name and variable(access["base"]) == "O", f"expected a write to {name}")
    return data["expr"]


def layout(nodes, width, offset, count):
    size, _ = local(nodes[6])
    names = {width: "d", offset: "i", count: "k", size: "n", "buffer": "buffer"}
    branch = unwrap(nodes[7], "IfStep")
    room, auto_bytes, auto_length = block(branch["thenStep"])
    for node, key in ((auto_bytes, "ByteLength"), (auto_length, "ArrayLength")):
        require(unwrap(slot(node, key), "EnumLiteral")["name"] == "auto", "expected two tracking slots")
    choose, set_bytes, set_count = block(branch["elseStep"])
    fixed = unwrap(choose, "IfStep")
    aligned, subtract, negative = block(fixed["thenStep"])
    multiply, fits = block(fixed["elseStep"])
    x, minus = local(subtract)
    y, product = local(multiply)
    require(x == y, "expected the same local in both arms")
    underflow = negative_difference(negative, x, minus, names)
    slot_names = names | {x: "bytes"}
    length = natural(slot(set_count, "ArrayLength"), slot_names)
    extent = natural(slot(set_bytes, "ByteLength"), slot_names)
    buf = natural(slot(nodes[8], "ViewedArrayBuffer"), names)
    start = natural(slot(nodes[9], "ByteOffset"), names)
    view = f"TypedView::mk({buf}, name, {start}, Some({length}), Some({extent}))"
    return f"""fn ESMeta::slots(name: TypedArrayName, buffer, i, n: ℕ, fixed: Bool, count: Option<ℕ>)
    → Result<TypedView, Allocation> {{
    let d := name.element_size();
    match count {{
        None => if fixed {{
            if {guard(aligned, names)} {{ Err({failure(aligned)}) }}
            else if {underflow} {{ Err({failure(negative)}) }}
            else {{ let bytes := {natural(minus, names)}; Ok({view}) }}
        }} else if {guard(room, names)} {{ Err({failure(room)}) }}
        else {{ Ok(TypedView::mk({buf}, name, {start}, None, None)) }},
        Some(k) => {{
            let bytes := {natural(product, names)};
            if {guard(fits, slot_names)} {{ Err({failure(fits)}) }} else {{ Ok({view}) }}
        }},
    }}
}}"""


def initialize(nodes):
    width, _ = local(nodes[0])
    offset = conversion(nodes[1], "byteOffset")
    optional, = block(unwrap(nodes[4], "IfStep")["thenStep"])
    count = conversion(optional, "length")
    order = ordered(nodes[6], "ArrayBufferByteLength")
    require(unwrap(unwrap(nodes[10], "ReturnStep")["expr"], "EnumLiteral")["name"] == "unused",
            "expected the unused completion")
    invalid = guard(nodes[2], {width: "name.element_size()", offset: "i"})
    # The completion is unused. Expose the slot writes and the final
    # state, including a shared length event even when the layout fails.
    return f"""{layout(nodes, width, offset, count)}

fn ESMeta::after_count<S>(m: ViewObjects<S>, name: TypedArrayName, buffer, i: ℕ, fixed: Bool, count: Option<ℕ>)
    → Eval<ViewHeap<S>, Option<TypedView>> {{
    apply Eval::mk;
    λ s => {{
        let b := s.buffers(buffer);
        if b.is_detached() {{
            m.vm.ops.error({failure(nodes[5])}).run(s)
        }} else {{
            match b.byte_length({order}, m.agent, s.events, m.pick) {{
                None => (Ok(None), s),
                Some(p) => {{
                    let next := s with {{ events = p.snd }};
                    match ESMeta::slots(name, buffer, i, p.fst, fixed, count) {{
                        Err(kind) => m.vm.ops.error(kind).run(next),
                        Ok(v) => (Ok(Some(v)), next),
                    }}
                }},
            }}
        }}
    }}
}}

fn ESMeta::at_index<S>(m: ViewObjects<S>, symbol: ℕ, policy: NumericText::Policy, name: TypedArrayName,
    buffer, i: ℕ, length: Value) → Eval<ViewHeap<S>, Option<TypedView>> {{
    if {invalid} {{
        m.vm.ops.error({failure(nodes[2])})
    }} else {{
        let fixed <- m.fixed(buffer);
        match length {{
            Undefined => ESMeta::after_count(m, name, buffer, i, fixed, None),
            _ => {{
                let count <- m.vm.to_index(symbol, policy, length);
                ESMeta::after_count(m, name, buffer, i, fixed, Some(count.value))
            }},
        }}
    }}
}}""", """let index <- m.vm.to_index(symbol, policy, start);
    ESMeta::at_index(m, symbol, policy, name, buffer, index.value, length)"""


def validation(nodes):
    op, args = operation(checked(unwrap(nodes[0], "PerformStep")["expr"]))
    require(op == "RequireInternalSlot" and unwrap(args[1], "FieldLiteral")["name"] == "TypedArrayName",
            "expected the TypedArray brand check")
    record, expr = local(nodes[2])
    op, args = operation(expr)
    require(op == "MakeTypedArrayWithBufferWitnessRecord" and list(map(reference, args)) == ["O", "order"]
            and reference(unwrap(nodes[4], "ReturnStep")["expr"]) == record, "expected the witness to be returned")
    return "", f"""m.on_typed(receiver, λ view => {{
        let result <- m.observe(view, order, λ w => Some(w));
        match result {{
            None => Eval::pure(None),
            Some(w) => match w.out_of_bounds() {{
                None => Eval::pure(None),
                Some(true) => m.vm.ops.error({failure(nodes[3])}),
                Some(false) => Eval::pure(Some(w)),
            }},
        }}
    }})"""


def witness(rule, body, prose):
    check(rule, body, prose)
    create = rule.clause == TYPED_INIT
    name, params, args = signature(rule.clause)
    auxiliary, rhs = (initialize if create else validation)(block(body))
    ty = "TypedView" if create else "TypedWitness"
    # Compare the two continuations before lifting either proof through
    # a ToIndex call. Avoid reducing a callback on a symbolic receiver.
    proof = """have after: ESMeta::after_count::<S> = ViewObjects::finish_typed::<S> := Refl();
    have at: ESMeta::at_index::<S> = ViewObjects::at_offset::<S> :=
        cong_fn(λ finish => λ (q: ViewObjects<S>) (sym: ℕ) (p: NumericText::Policy)
            (tag: TypedArrayName) (id: ℕ) (i: ℕ) (x: Value) => {
            if i % tag.element_size() ≠ 0 {
                q.vm.ops.error(RangeError)
            } else {
                let fixed <- q.fixed(id);
                match x {
                    Undefined => finish(q, tag, id, i, fixed, None),
                    _ => {
                        let k <- q.vm.to_index(sym, p, x);
                        finish(q, tag, id, i, fixed, Some(k.value))
                    },
                }
            }
        }, after);
    by rw(ESMeta::initialize, ViewObjects::initialize, at)""" if create else "Refl()"
    if auxiliary:
        auxiliary += "\n\n"
    return f"""{auxiliary}fn ESMeta::{name}<S>({params}) → Eval<ViewHeap<S>, Option<{ty}>> {{
    {rhs}
}}

theorem ESMeta::ViewObjects_{name}_agrees<S>({params}):
    ViewObjects::{name}({args}) = ESMeta::{name}({args})
{{
    {proof}
}}"""
