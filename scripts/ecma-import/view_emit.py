"""Common signatures and output forms for DataView clauses."""
from dataclasses import dataclass

from element_table import TAGS
from source import (VIEW_BUFFER, VIEW_LENGTH, VIEW_METHODS, VIEW_OFFSET, VIEW_OUT,
                    VIEW_READ, VIEW_RECORD, VIEW_SIZE, VIEW_WRITE)

GET = ("Views", "m: Views<S>, receiver: Value", "Eval<ViewHeap<S>, Option<Value>>")
GETTER = {VIEW_BUFFER: "buffer", VIEW_SIZE: "byte_length", VIEW_OFFSET: "byte_offset"}
ARGS = "p: ViewAccess<S>, receiver: Value, request: Value"
RESULT = "Eval<ViewHeap<S>, Option<Value>>"
STORED = "Eval<ViewHeap<S>, Option<Unit>>"
DISCARD = ".map(λ done => done.map(λ _ => Undefined))"


def method_signature(key, header):
    write = "_value_" in header
    name = ("set_" if write else "get_") + key.split(".")[-1][3:]
    args = ARGS + (", value: Value" if write else "")
    if "_littleEndian_" in header:
        args += ", flag: Option<Value>"
    return "ViewAccess", name, args, RESULT


SIGNATURES = {
    VIEW_READ: ("ViewAccess", "get_value", ARGS + ", flag: Value, t: ArrayElement", RESULT),
    VIEW_WRITE: ("ViewAccess", "set_value", ARGS + ", flag: Value, t: ArrayElement, value: Value", RESULT),
    **{key: method_signature(key, header) for key, header in VIEW_METHODS.items()},
    VIEW_RECORD: ("DataView", "witness", "view: DataView, buffer: ArrayBuffer, order: ReadOrder, "
                  "agent: BufferAgent, events: CandidateExecution, pick: ReadSource",
                  "Option<ViewWitness × CandidateExecution>"),
    VIEW_OUT: ("ViewWitness", "out_of_bounds", "w: ViewWitness", "Option<Bool>"),
    VIEW_LENGTH: ("ViewWitness", "byte_length", "w: ViewWitness", "Option<ℕ>"),
    **{key: (GET[0], name, *GET[1:]) for key, name in GETTER.items()},
}
ORDERS = {"~seq-cst~": "SequentialRead", "~unordered~": "UnorderedRead"}


@dataclass(frozen=True)
class Bounds:
    start: str
    join: str
    end: str
    earlier: bool = False

    def expression(self):
        relation = {">": "<", "≥": "<="}
        op = {"or": "||", "and": "&&"}[self.join]
        return f"n {relation[self.start]} start {op} n {relation[self.end]} stop"


@dataclass(frozen=True)
class Guard:
    order: str
    error: str


@dataclass(frozen=True)
class Access:
    guard: Guard
    comparison: str
    error: str
    typed: str
    order: str
    unused: bool


@dataclass(frozen=True)
class Method:
    write: bool
    tag: str
    optional: bool
    endian: str
    discard: bool


def signature(key, signatures=SIGNATURES):
    owner, name, params, ty = signatures[key]
    names = [arg.partition(": ")[0] for arg in params.split(", ")]
    generic = "<S>" if "<S>" in params else ""
    if len(params) > 65 or key in VIEW_METHODS and "_value_" in VIEW_METHODS[key]:
        params = "\n    " + ",\n    ".join(params.split(", ")) + ",\n"
    return owner, name, generic, params, ty, ", ".join(names)


def record(witness):
    return f"""if buffer.is_detached() {{
        Some(({witness}::mk(view, buffer, None), events))
    }} else {{
        let result <- buffer.byte_length(order, agent, events, pick);
        Some(({witness}::mk(view, buffer, Some(result.fst)), result.snd))
    }}"""


def bounds(plan, prefix):
    # Keep the 2025 check on the cached length visible for comparison.
    # Both versions reject a stale detached flag.
    test = plan.expression()
    check = """if w.buffer.is_detached() {
        if w.cached.is_none() { Some(true) } else { None }
    } else {"""
    if plan.earlier:
        check = """if w.cached.is_none() {
        if w.buffer.is_detached() { Some(true) } else { None }
    } else if w.buffer.is_detached() {
        None
    } else {"""
    return f"""{check}
        let n <- w.cached;
        let start := w.view.offset;
        let stop := w.{prefix}stop(n);
        Some({test})
    }}"""


def getter(expression, guard):
    invalid = ("Eval::pure(Some(Number(JSNumber::zero(false))))" if guard.error == "Zero"
               else f"m.vm.ops.error({guard.error})")
    return f"""m.branded(receiver, λ view => m.observe(view, {ORDERS[guard.order]}, λ w => match w.out_of_bounds() {{
        None => Eval::pure(None),
        Some(true) => {invalid},
        Some(false) => Eval::pure({expression}),
    }}))"""


def access(write, prefix):
    action = "write" if write else "read"
    convert = f"\n        let number <- p.{prefix}convert(t, value);" if write else ""
    tail = ", number" if write else ""
    return f"""p.views.branded(receiver, λ view => {{
        let index <- p.views.vm.to_index(p.symbol, p.policy, request);{convert}
        p.{prefix}{action}_at(view, index, flag, t{tail})
    }})"""


def continuation(write, plan, prefix):
    # A proof can start at the exact state after the last coercion.
    # Nothing that can call user code belongs below this boundary.
    op = {">": "<", "≥": "<="}[plan.comparison]
    action = "write" if write else "read"
    tail = "\n    number: Numeric," if write else ""
    if write:
        order = {"~seq-cst~": "SeqCst", "~unordered~": "OrderUnordered"}[plan.order]
        call = f"p.store(w, index.value + start, t, number, {plan.typed}, {order}, little)"
    else:
        call = f"p.load(w, index.value + start, t, {plan.typed}, {ORDERS[plan.order]}, little)"
    extra = ", number" if write else ""
    name = f"{prefix}{action}_window"
    return f"""fn ViewAccess::{name}<S>(
    p: ViewAccess<S>,
    w: ViewWitness,
    index: JSSize,
    start: ℕ,
    little: Bool,
    t: ArrayElement,{tail}
) → {STORED if write else RESULT} {{
    match w.out_of_bounds() {{
        None => Eval::pure(None),
        Some(true) => p.views.vm.ops.error({plan.guard.error}),
        Some(false) => match w.byte_length() {{
            None => Eval::pure(None),
            Some(limit) => {{
                if limit {op} index.value + t.row().size {{
                    p.views.vm.ops.error({plan.error})
                }} else {{
                    {call}
                }}
            }},
        }},
    }}
}}

fn ViewAccess::{prefix}{action}_at<S>(
    p: ViewAccess<S>,
    view: DataView,
    index: JSSize,
    flag: Value,
    t: ArrayElement,{tail}
) → {STORED if write else RESULT} {{
    let little := p.host.to_boolean(flag);
    let start := view.offset;
    p.views.observe(view, {ORDERS[plan.guard.order]}, λ w => p.{name}(w, index, start, little, t{extra}))
}}

"""


def conversion(prefix):
    return f"""fn ViewAccess::{prefix}convert<S>(p: ViewAccess<S>, t: ArrayElement, value: Value) → Eval<ViewHeap<S>, Numeric> {{
    if t.is_bigint() {{
        p.views.vm.to_bigint(p.symbol, value).map(λ n => AsBigInt(n))
    }} else {{
        p.views.vm.to_number(p.symbol, p.policy, value).map(λ n => AsNumber(n))
    }}
}}

"""


def method(plan, prefix):
    # Only the draft wrappers consume a unit. Resolve that call to the
    # candidate helper for the comparison of the public operations.
    helper = (prefix if plan.discard else "") + ("set_value" if plan.write else "get_value")
    tag = "E" + TAGS[plan.tag]
    if plan.optional:
        extra = "\n        value," if plan.write else ""
        call = f"""p.{helper}(
        receiver,
        request,
        match flag {{
            None => {plan.endian},
            Some(x) => x,
        }},
        {tag},{extra}
    )"""
    else:
        extra = ", value" if plan.write else ""
        call = f"p.{helper}(receiver, request, {plan.endian}, {tag}{extra})"
    return call + (DISCARD if plan.discard else "")


def body(key, plan, prefix=""):
    if key == VIEW_READ:
        return access(False, prefix)
    if key == VIEW_WRITE:
        return f"p.{prefix}write(receiver, request, flag, t, value)" + ("" if plan.unused else DISCARD)
    if key in VIEW_METHODS:
        return method(plan, prefix)
    if key == VIEW_RECORD:
        return record("ViewWitness")
    if key == VIEW_OUT:
        return bounds(plan, prefix)
    if key == VIEW_LENGTH:
        return """let outside <- w.out_of_bounds();
    if outside {
        None
    } else {
        match w.view.length {
            Some(n) => Some(n),
            None => {
                if w.buffer.is_fixed() {
                    None
                } else {
                    let n <- w.cached;
                    Some(n - w.view.offset)
                }
            },
        }
    }"""
    if key == VIEW_BUFFER:
        return "m.branded(receiver, λ view => Eval::pure(Some(Object(view.buffer))))"
    if key == VIEW_SIZE:
        return getter("w.byte_length().map(Views::size)", plan)
    if key == VIEW_OFFSET:
        return getter("Some(Views::size(view.offset))", plan)
    raise ValueError(f"unknown DataView operation {key}")


def definition(key, plan, prefix=""):
    owner, name, generic, params, ty, _ = signature(key)
    auxiliary = ""
    if key == VIEW_READ:
        auxiliary = continuation(False, plan, prefix)
    if key == VIEW_WRITE:
        if plan.unused:
            ty = STORED
        auxiliary = conversion(prefix) + continuation(True, plan, prefix)
        auxiliary += f"""fn ViewAccess::{prefix}write<S>({params}) → {STORED} {{
    {access(True, prefix)}
}}

"""
    if key == VIEW_OUT:
        auxiliary = f"""fn ViewWitness::{prefix}stop(w: ViewWitness, limit: ℕ) → ℕ {{
    match w.view.length {{
        None => limit,
        Some(n) => w.view.offset + n,
    }}
}}

"""
    return f"""{auxiliary}fn {owner}::{prefix}{name}{generic}({params}) → {ty} {{
    {body(key, plan, prefix)}
}}"""


def access_proof(write, plan, prefix):
    # Compare the window functions once. Reducing either whole helper
    # through the effectful index and value conversions is very costly.
    action = "write" if write else "read"
    name = "set_value" if write else "get_value"
    order = ORDERS[plan.guard.order]
    statements = []
    unfold = f"ViewAccess::{prefix}{name}, ViewAccess::{name}"
    param = " (n: Numeric)" if write else ""
    argument = ", n" if write else ""
    if write:
        statements.append(f"have convert: ViewAccess::{prefix}convert::<S> = ViewAccess::convert::<S> := Refl();")
        unfold += f", ViewAccess::{prefix}write, ViewAccess::write, convert"
    statements.append(f"""have window: ViewAccess::{prefix}{action}_window::<S> = ViewAccess::{action}_window::<S> := Refl();
    have at: ViewAccess::{prefix}{action}_at::<S> = ViewAccess::{action}_at::<S> :=
        cong_fn(λ f => λ (q: ViewAccess<S>) (v: DataView) (i: JSSize) (b: Value) (k: ArrayElement){param} =>
            q.views.observe(v, {order}, λ w => f(q, w, i, v.offset, q.host.to_boolean(b), k{argument})), window);
    by rw({unfold}, at)""")
    return "\n    ".join(statements)


def agreement(key, plan, name, prefix, lemma):
    if key in (VIEW_READ, VIEW_WRITE):
        return access_proof(key == VIEW_WRITE, plan, prefix)
    if key in VIEW_METHODS and plan.discard:
        return f"by rw(ViewAccess::{prefix}{name}, ViewAccess::{lemma})"
    return "Refl()"


def compare(rule, plan, target=""):
    owner, name, generic, params, _, args = signature(rule.clause)
    candidate = definition(rule.clause, plan, "candidate_")
    proof = agreement(rule.clause, plan, name, "candidate_", "compare_set_value")
    after = DISCARD if rule.clause == VIEW_WRITE and plan.unused else ""
    if rule.clause == VIEW_OUT and plan.earlier:
        proof = "by ground(ViewWitness::candidate_out_of_bounds, ViewWitness::out_of_bounds, w.buffer.is_detached(), w.cached)"
    return f"""// {rule.label}
{candidate}

theorem {owner}::compare_{name}{generic}({params}):
    {owner}::candidate_{name}({args}){after} = {owner}::{target}{name}({args})
{{
    {proof}
}}"""
