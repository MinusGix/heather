"""Lower buffer-backed TypedArray construction to a slot update and validation to a witness."""
from source import TYPED_INIT
from view_emit import ORDERS


def definition(key, plan, prefix=""):
    if key == TYPED_INIT:
        return f"""fn TypedArrayName::{prefix}layout(
    name: TypedArrayName,
    buffer, offset, n: ℕ,
    fixed: Bool,
    requested: Option<ℕ>,
) → Result<TypedView, Allocation> {{
    let width := name.element_size();
    match requested {{
        None => {{
            if fixed {{
                if n % width ≠ 0 {{
                    Err({plan.partial})
                }} else if n {plan.remainder.comparison} offset {{
                    Err({plan.remainder.error})
                }} else {{
                    let bytes := n - offset;
                    Ok(TypedView::mk(buffer, name, offset, Some(bytes / width), Some(bytes)))
                }}
            }} else if n {plan.tracking.comparison} offset {{
                Err({plan.tracking.error})
            }} else {{
                Ok(TypedView::mk(buffer, name, offset, None, None))
            }}
        }},
        Some(k) => {{
            let bytes := k * width;
            if n {plan.explicit.comparison} offset + bytes {{
                Err({plan.explicit.error})
            }} else {{
                Ok(TypedView::mk(buffer, name, offset, Some(bytes / width), Some(bytes)))
            }}
        }},
    }}
}}

fn ViewObjects::{prefix}finish_typed<S>(
    m: ViewObjects<S>,
    name: TypedArrayName,
    buffer, offset: ℕ,
    fixed: Bool,
    requested: Option<ℕ>,
) → Eval<ViewHeap<S>, Option<TypedView>> {{
    apply Eval::mk;
    λ state => {{
        let b := state.buffers(buffer);
        if b.is_detached() {{
            m.vm.ops.error({plan.detached}).run(state)
        }} else {{
            match b.byte_length({ORDERS[plan.order]}, m.agent, state.events, m.pick) {{
                None => (Ok(None), state),
                Some(pair) => {{
                    let after := state with {{ events = pair.snd }};
                    match name.{prefix}layout(buffer, offset, pair.fst, fixed, requested) {{
                        Err(kind) => m.vm.ops.error(kind).run(after),
                        Ok(view) => (Ok(Some(view)), after),
                    }}
                }},
            }}
        }}
    }}
}}

fn ViewObjects::{prefix}with_count<S>(
    m: ViewObjects<S>,
    symbol: ℕ,
    policy: NumericText::Policy,
    name: TypedArrayName,
    buffer, offset: ℕ,
    fixed: Bool,
    length: Value,
) → Eval<ViewHeap<S>, Option<TypedView>> {{
    let count <- m.vm.to_index(symbol, policy, length);
    m.{prefix}finish_typed(name, buffer, offset, fixed, Some(count.value))
}}

fn ViewObjects::{prefix}at_offset<S>(
    m: ViewObjects<S>,
    symbol: ℕ,
    policy: NumericText::Policy,
    name: TypedArrayName,
    buffer, offset: ℕ,
    length: Value,
) → Eval<ViewHeap<S>, Option<TypedView>> {{
    if offset % name.element_size() ≠ 0 {{
        m.vm.ops.error({plan.misaligned})
    }} else {{
        let fixed <- m.fixed(buffer);
        match length {{
            Undefined => m.{prefix}finish_typed(name, buffer, offset, fixed, None),
            _ => m.{prefix}with_count(symbol, policy, name, buffer, offset, fixed, length),
        }}
    }}
}}

fn ViewObjects::{prefix}initialize<S>(
    m: ViewObjects<S>,
    symbol: ℕ,
    policy: NumericText::Policy,
    name: TypedArrayName,
    buffer: ℕ,
    start, length: Value,
) → Eval<ViewHeap<S>, Option<TypedView>> {{
    let offset <- m.vm.to_index(symbol, policy, start);
    m.{prefix}at_offset(symbol, policy, name, buffer, offset.value, length)
}}"""
    return f"""fn ViewObjects::{prefix}validate_bounds<S>(
    m: ViewObjects<S>,
    view: TypedView,
    order: ReadOrder,
) → Eval<ViewHeap<S>, Option<TypedWitness>> {{
    let record <- m.observe(view, order, λ w => Some(w));
    match record {{
        None => Eval::pure(None),
        Some(w) => match w.out_of_bounds() {{
            None => Eval::pure(None),
            Some(true) => m.vm.ops.error({plan.outside}),
            Some(false) => Eval::pure(Some(w)),
        }},
    }}
}}

fn ViewObjects::{prefix}validate<S>(
    m: ViewObjects<S>,
    receiver: Value,
    order: ReadOrder,
) → Eval<ViewHeap<S>, Option<TypedWitness>> {{
    m.on_typed(receiver, λ v => m.{prefix}validate_bounds(v, order))
}}"""


def signature(key):
    if key == TYPED_INIT:
        return ("initialize", "m: ViewObjects<S>, symbol: ℕ, policy: NumericText::Policy, name: TypedArrayName, "
                "buffer: ℕ, start, length: Value", "m, symbol, policy, name, buffer, start, length")
    return "validate", "m: ViewObjects<S>, receiver: Value, order: ReadOrder", "m, receiver, order"


def compare(rule, plan):
    name, params, args = signature(rule.clause)
    candidate = definition(rule.clause, plan, "candidate_")
    return f"""// {rule.label}
{candidate}

theorem ViewObjects::compare_{name}<S>({params}):
    ViewObjects::candidate_{name}({args}) = ViewObjects::{name}({args})
{{
    Refl()
}}"""
