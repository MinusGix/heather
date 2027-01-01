"""GeneratorYield returns the resumption record to the suspended operation.

Keep the original signature for auditing. The branded next methods can
send a normal completion with an empty value, which the signature omits.
"""
import re

from iterator_model import Plan
from references import Reader
from source import PARAMETER, clauses, read_algorithms

CALLER = "sec-runcallercontext"
HEADER = "RunCallerContext ( _value_: an ECMAScript language value or ~empty~, ): a Completion Record"


def remove(r, ctx):
    r.expect(f"Remove {ctx} from the execution context stack and restore the execution context that is at the "
             "top of the execution context stack as the running execution context.")


def require_caller(text):
    body = clauses(text, {CALLER})[CALLER]
    rule, = read_algorithms(body, headers={CALLER: HEADER}, productions={})
    r = Reader(rule)
    value = r.names["_value_"]
    ctx = r.bind("the running execution context")
    remove(r, ctx)
    caller = r.bind("the running execution context")
    r.expect(f"Resume {caller}, passing NormalCompletion({value}).")
    r.expect(f"NOTE: The above step transfers control to {caller} and pauses. The only way for it to un-pause "
             f"and have control proceed to the subsequent steps in this algorithm is for {ctx} to be resumed "
             "again, which might never happen.")
    r.expect(f"Assert: {ctx} is the running execution context.")
    record = r.bind(f"the Completion Record with which {ctx} was just resumed")
    r.expect(f"Return Completion({record}).")
    r.finish()


def read(rule, text=None):
    r = Reader(rule)
    result = r.names["_iteratorResult_"]
    ctx = r.bind("the running execution context")
    r.expect(f"Assert: {ctx} is the execution context of a generator.")
    gen = r.bind(f"the value of the Generator component of {ctx}")
    r.expect("Assert: GetGeneratorKind() is ~sync~.")
    r.expect(f"Set {gen}.[[GeneratorState]] to ~suspended-yield~.")
    if text is not None and r.lines[-1].startswith("1. Return ? RunCallerContext("):
        r.expect(f"Return ? RunCallerContext({result}).")
        require_caller(text)
    else:
        remove(r, ctx)
        caller = r.bind("the running execution context")
        reply, = r.match(re.escape(f"Resume {caller} passing NormalCompletion({result}). If {ctx} is ever "
                                   "resumed again, let ") + "(" + PARAMETER.pattern + ")" +
                         " be the Completion Record with which it is resumed\\.")
        if reply in r.bound:
            raise ValueError("resumption record would shadow a live name")
        r.expect(f"Assert: If control reaches here, then {ctx} is the running execution context again.")
        r.expect(f"Return {reply}.")
    r.finish()
    return Plan(YIELD)


def compare(rule, text):
    code = read(rule, text).code
    copy = re.sub(r"::(synchronous|give|continue_with)<", r"::candidate_\1<", code)
    return copy + """

namespace Generator {
    theorem yield_guard_agrees<Q>(a: Activation<Q>, async_slot: ℕ → Bool):
        a.candidate_synchronous(async_slot) = a.synchronous(async_slot) { Refl() }

    theorem yield_to_caller_agrees<Q, X>(a: Activation<Q>, s: Heap<Q, X>, i: ℕ, k: Resume<Q>):
        a.candidate_give(s, i, k) = a.give(s, i, k) { Refl() }

    theorem yield_to_body_agrees<Q>(g: Slots<Q>, k: Resume<Q>, m: Message):
        g.candidate_continue_with(k, m) = g.continue_with(k, m) { Refl() }
}"""


YIELD = """namespace Generator {
    fn Activation::synchronous<Q>(a: Activation<Q>, async_slot: ℕ → Bool) → Sort {
        a.frame.top.generator = Some(a.id) ∧ kind(a.frame.top, async_slot) = Synchronous
    }

    fn Activation::give<Q, X>(
        a: Activation<Q>,
        s: Heap<Q, X>,
        result: ℕ,
        k: Resume<Q>,
    ) → (Result<Value, Value> × Heap<Q, X>) {
        let t := a.leave(s, SuspendedYield(k));
        (Completion::normal(Object(result)), t)
    }

    fn Slots::continue_with<Q>(g: Slots<Q>, resume: Resume<Q>, message: Message) → Instruction<Q> {
        match resume(message) {
            Err(e) => End(Err(e)),
            Ok(q) => g.body.step(q),
        }
    }
}"""
