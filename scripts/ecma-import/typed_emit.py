"""Project checked TypedArray and buffer slots into the shared view heap."""
from source import (ANY_VIEW_OUT, IS_VIEW, LOCAL_SIZE, SHARED_SIZE, TYPED_BUFFER, TYPED_BYTES,
                    TYPED_COUNT, TYPED_LENGTH, TYPED_OFFSET, TYPED_OUT, TYPED_RECORD, TYPED_SIZE)
import view_emit
from view_emit import ORDERS, RESULT

GETTERS = {
    TYPED_SIZE: "byte_length", TYPED_OFFSET: "byte_offset", TYPED_COUNT: "length",
    TYPED_BUFFER: "buffer", LOCAL_SIZE: "local_length", SHARED_SIZE: "shared_length",
}
OBSERVERS = {
    TYPED_SIZE: "w.byte_length()", TYPED_OFFSET: "Some(w.view.offset)", TYPED_COUNT: "w.length()",
}
RECORD_ARGS = ("buffer: ArrayBuffer, order: ReadOrder, agent: BufferAgent, "
               "events: CandidateExecution, pick: ReadSource")
SIGNATURES = {
    TYPED_RECORD: ("TypedView", "witness", "view: TypedView, " + RECORD_ARGS,
                   "Option<TypedWitness × CandidateExecution>"),
    TYPED_OUT: ("TypedWitness", "out_of_bounds", "w: TypedWitness", "Option<Bool>"),
    TYPED_LENGTH: ("TypedWitness", "length", "w: TypedWitness", "Option<ℕ>"),
    TYPED_BYTES: ("TypedWitness", "byte_length", "w: TypedWitness", "Option<ℕ>"),
    ANY_VIEW_OUT: ("ArrayBufferView", "out_of_bounds",
                   "item: ArrayBufferView, buffer: ArrayBuffer, agent: BufferAgent, "
                   "events: CandidateExecution, pick: ReadSource", "Option<Bool × CandidateExecution>"),
    IS_VIEW: ("ViewObjects", "is_view", "m: ViewObjects<S>, arg: Value", "Bool"),
    **{key: ("ViewObjects", name, "m: ViewObjects<S>, receiver: Value", RESULT) for key, name in GETTERS.items()},
}


def signature(key):
    return view_emit.signature(key, SIGNATURES)


def outside(orders):
    arms = []
    for variant, order in zip(("WithData", "WithElements"), orders, strict=True):
        arms.append(f"""        {variant}(view) => {{
            let pair <- view.witness(buffer, {ORDERS[order]}, agent, events, pick);
            let out <- pair.fst.out_of_bounds();
            Some((out, pair.snd))
        }},""")
    return "match item {\n" + "\n".join(arms) + "\n    }"


def byte_length(earlier):
    if earlier:
        return """let outside <- w.out_of_bounds();
    if outside {
        Some(0)
    } else {
        let count <- w.length();
        if count == 0 {
            Some(0)
        } else {
            match w.view.bytes {
                Some(n) => Some(n),
                None => Some(count * w.view.name.element_size()),
            }
        }
    }"""
    return """let outside <- w.out_of_bounds();
    if outside {
        None
    } else {
        match w.view.bytes {
            Some(n) => Some(n),
            None => {
                let count <- w.length();
                Some(count * w.view.name.element_size())
            },
        }
    }"""


def buffer(plan):
    if plan.shared:
        return f"""if buffer.is_shared() {{
        m.read_size(buffer, {ORDERS[plan.order]})
    }} else {{
        m.vm.ops.error({plan.error})
    }}"""
    return f"""if buffer.is_shared() {{
        m.vm.ops.error({plan.error})
    }} else if buffer.is_detached() {{
        Eval::pure(Some(Number(JSNumber::zero(false))))
    }} else {{
        Eval::pure(Some(Views::size(buffer.capacity())))
    }}"""


def body(key, plan, prefix):
    if key == TYPED_RECORD:
        return view_emit.record("TypedWitness")
    if key == TYPED_OUT:
        return view_emit.bounds(plan, prefix)
    if key == TYPED_LENGTH:
        return """let outside <- w.out_of_bounds();
    if outside {
        None
    } else {
        match w.view.length {
            Some(k) => Some(k),
            None => {
                if w.buffer.is_fixed() {
                    None
                } else {
                    let n <- w.cached;
                    Some((n - w.view.offset) / w.view.name.element_size())
                }
            },
        }
    }"""
    if key == TYPED_BYTES:
        return byte_length(plan)
    if key == ANY_VIEW_OUT:
        return outside(plan)
    if key == IS_VIEW:
        return """match arg {
        Object(id) => m.table(id).view().is_some(),
        _ => false,
    }"""
    if key in (SHARED_SIZE, LOCAL_SIZE):
        return f"m.on_buffer(receiver, λ b => m.{prefix}read_{GETTERS[key]}(b))"
    if key == TYPED_BUFFER:
        return "m.on_typed(receiver, λ view => Eval::pure(Some(Object(view.buffer))))"
    if key in OBSERVERS:
        name = GETTERS[key]
        return f"""m.on_typed(receiver, λ view => m.observe(view, {ORDERS[plan.order]}, λ w =>
        w.{prefix}get_{name}().map(Views::size)))"""
    raise ValueError(f"unknown buffer or typed view operation {key}")


def definition(key, plan, prefix=""):
    owner, name, generic, params, ty, _ = signature(key)
    auxiliary = ""
    if key == TYPED_OUT:
        auxiliary = f"""fn TypedWitness::{prefix}stop(w: TypedWitness, limit: ℕ) → ℕ {{
    match w.view.length {{
        None => limit,
        Some(n) => w.view.offset + n * w.view.name.element_size(),
    }}
}}

"""
    if key in (SHARED_SIZE, LOCAL_SIZE):
        auxiliary = f"""fn ViewObjects::{prefix}read_{name}<S>(m: ViewObjects<S>, buffer: ArrayBuffer) → {ty} {{
    {buffer(plan)}
}}

"""
    if key in OBSERVERS:
        getter = (f"w.{prefix}byte_length()" if plan.earlier else f"""match w.out_of_bounds() {{
        None => None,
        Some(true) => Some(0),
        Some(false) => {OBSERVERS[key]},
    }}""")
        auxiliary = f"""fn TypedWitness::{prefix}get_{name}(w: TypedWitness) → Option<ℕ> {{
    {getter}
}}

"""
    return f"""{auxiliary}fn {owner}::{prefix}{name}{generic}({params}) → {ty} {{
    {body(key, plan, prefix)}
}}"""


def compare(rule, plan):
    key = rule.clause
    owner, name, generic, params, _, args = signature(key)
    candidate = definition(key, plan, "candidate_")
    suffix = ""
    proof = "Refl()"
    if key == TYPED_OUT and plan.earlier:
        proof = "w.bounds_unchanged"
    if key == TYPED_BYTES and plan:
        params += ", ok: w.out_of_bounds() = Some(false), slots: w.view.Coherent()"
        proof = """have old := w.preserved(slots);
    rw(TypedWitness::get_byte_length, ok) in old;
    old"""
    if key == TYPED_SIZE and plan.earlier:
        params += ", state: ViewHeap<S>, slots: ∀ v: TypedView, m.lookup(receiver) = Some(v) → v.Coherent()"
        suffix = ".run(state)"
        proof = "m.editions(receiver, state, slots)"
    return f"""// {rule.label}
{candidate}

theorem {owner}::compare_{name}{generic}({params}):
    {owner}::candidate_{name}({args}){suffix} = {owner}::{name}({args}){suffix}
{{
    {proof}
}}"""
