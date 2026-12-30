"""Common signatures and output forms for DataView clauses."""
from dataclasses import dataclass

from source import (VIEW_BUFFER, VIEW_RECORD, VIEW_LENGTH, VIEW_OFFSET, VIEW_OUT, VIEW_SIZE)

GET = ("Views", "m: Views<S>, receiver: Value", "Eval<ViewHeap<S>, Option<Value>>")
GETTER = {VIEW_BUFFER: "buffer", VIEW_SIZE: "byte_length", VIEW_OFFSET: "byte_offset"}
SIGNATURES = {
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


def signature(key):
    owner, name, params, ty = SIGNATURES[key]
    names = [arg.partition(": ")[0] for arg in params.split(", ")]
    generic = "<S>" if "<S>" in params else ""
    if len(params) > 65:
        params = "\n    " + ",\n    ".join(params.split(", ")) + ",\n"
    return owner, name, generic, params, ty, ", ".join(names)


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


def body(key, plan, prefix=""):
    if key == VIEW_RECORD:
        return """if buffer.is_detached() {
        Some((ViewWitness::mk(view, buffer, None), events))
    } else {
        let result <- buffer.byte_length(order, agent, events, pick);
        Some((ViewWitness::mk(view, buffer, Some(result.fst)), result.snd))
    }"""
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
    stop = ""
    if key == VIEW_OUT:
        stop = f"""fn ViewWitness::{prefix}stop(w: ViewWitness, limit: ℕ) → ℕ {{
    match w.view.length {{
        None => limit,
        Some(n) => w.view.offset + n,
    }}
}}

"""
    return f"""{stop}fn {owner}::{prefix}{name}{generic}({params}) → {ty} {{
    {body(key, plan, prefix)}
}}"""


def compare(rule, plan, target=""):
    owner, name, generic, params, _, args = signature(rule.clause)
    candidate = definition(rule.clause, plan, "candidate_")
    proof = "Refl()"
    if rule.clause == VIEW_OUT and plan.earlier:
        proof = "by ground(ViewWitness::candidate_out_of_bounds, ViewWitness::out_of_bounds, w.buffer.is_detached(), w.cached)"
    return f"""// {rule.label}
{candidate}

theorem {owner}::compare_{name}{generic}({params}):
    {owner}::candidate_{name}({args}) = {owner}::{target}{name}({args})
{{
    {proof}
}}"""
