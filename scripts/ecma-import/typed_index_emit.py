"""Translate indexed access using a single unordered witness and the buffer primitives."""
from source import TYPED_GET, VALID_INDEX
from view_emit import ORDERS


def definition(key, plan, prefix=""):
    if key == VALID_INDEX:
        return f"""fn JSNumber::{prefix}element_index(index: JSNumber) → Option<ℕ> {{
    match Number(index).integral_number() {{
        Some(OfNat(n)) => if index == JSNumber::zero(true) {{ None }} else {{ Some(n) }},
        _ => None,
    }}
}}

fn TypedWitness::{prefix}allows(w: TypedWitness, i: ℕ) → Option<Bool> {{
    let outside <- w.out_of_bounds();
    if outside {{
        Some(false)
    }} else {{
        let length <- w.length();
        Some(i {plan.comparison} length)
    }}
}}

fn ViewObjects::{prefix}valid_index<S>(m: ViewObjects<S>, view: TypedView, index: JSNumber) → Eval<ViewHeap<S>, Option<Bool>> {{
    apply Eval::mk;
    λ s => {{
        if s.buffers(view.buffer).is_detached() {{
            (Ok(Some(false)), s)
        }} else {{
            match index.{prefix}element_index() {{
                None => (Ok(Some(false)), s),
                Some(i) => m.observe(view, {ORDERS[plan.order]}, λ w => w.{prefix}allows(i)).run(s),
            }}
        }}
    }}
}}"""
    if key == TYPED_GET:
        return f"""fn ViewObjects::{prefix}get_element<S>(
    m: ViewObjects<S>,
    view: TypedView,
    index: JSNumber,
) → Eval<ViewHeap<S>, Option<Value>> {{
    let valid <- m.valid_index(view, index);
    match valid {{
        None => Eval::pure(None),
        Some(false) => Eval::pure(Some(Undefined)),
        Some(true) => match index.element_index() {{
            None => Eval::pure(None),
            Some(i) => {{
                let address := i * view.name.element_size() + view.offset;
                m.read_bytes(view.buffer, address, view.name.element_type(), {plan.typed}, {ORDERS[plan.order]})
            }},
        }},
    }}
}}"""
    order = {"~seq-cst~": "SeqCst", "~unordered~": "OrderUnordered"}[plan.order]
    return f"""fn ViewObjects::{prefix}convert_element<S>(
    m: ViewObjects<S>,
    symbol: ℕ,
    policy: NumericText::Policy,
    name: TypedArrayName,
    value: Value,
) → Eval<ViewHeap<S>, Numeric> {{
    if name.element_type().is_bigint() {{
        m.vm.to_bigint(symbol, value).map(λ n => AsBigInt(n))
    }} else {{
        m.vm.to_number(symbol, policy, value).map(λ n => AsNumber(n))
    }}
}}

fn ViewObjects::{prefix}put_element<S>(
    m: ViewObjects<S>,
    view: TypedView,
    index: JSNumber,
    number: Numeric,
    nan: Interchange::Choices,
) → Eval<ViewHeap<S>, Option<Unit>> {{
    let valid <- m.valid_index(view, index);
    match valid {{
        None => Eval::pure(None),
        Some(true) => match index.element_index() {{
            None => Eval::pure(None),
            Some(i) => {{
                let address := i * view.name.element_size() + view.offset;
                m.write_bytes(view.buffer, address, view.name.element_type(), number, {plan.typed}, {order}, nan)
            }},
        }},
        Some(false) => Eval::pure(Some(())),
    }}
}}

fn ViewObjects::{prefix}set_element<S>(
    m: ViewObjects<S>,
    symbol: ℕ,
    policy: NumericText::Policy,
    view: TypedView,
    index: JSNumber,
    value: Value,
    nan: Interchange::Choices,
) → Eval<ViewHeap<S>, Option<Unit>> {{
    let number <- m.{prefix}convert_element(symbol, policy, view.name, value);
    m.{prefix}put_element(view, index, number, nan)
}}"""


def signature(key):
    if key in (VALID_INDEX, TYPED_GET):
        name, result = ("valid_index", "Bool") if key == VALID_INDEX else ("get_element", "Value")
        return name, "m: ViewObjects<S>, view: TypedView, index: JSNumber", "m, view, index", result
    return ("set_element", "m: ViewObjects<S>, symbol: ℕ, policy: NumericText::Policy, view: TypedView, "
            "index: JSNumber, value: Value, nan: Interchange::Choices", "m, symbol, policy, view, index, value, nan", "Unit")


def compare(rule, plan):
    name, params, args, _ = signature(rule.clause)
    candidate = definition(rule.clause, plan, "candidate_")
    return f"""// {rule.label}
{candidate}

theorem ViewObjects::compare_{name}<S>({params}):
    ViewObjects::candidate_{name}({args}) = ViewObjects::{name}({args})
{{
    Refl()
}}"""
