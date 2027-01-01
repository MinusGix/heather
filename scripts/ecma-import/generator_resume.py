"""Generator resumption, including the messages that cross a suspension.

A built-in with one argument receives an ECMAScript value. Some internal
callers of GeneratorResume instead pass ~empty~. Preserve this difference
all the way to the continuation installed by the preceding yield.
"""
import re

import generator_schema as schema
from iterator_model import Plan, Saved, check_links
from references import Reader, bit
from source import PARAMETER, clauses, read_algorithms


RESULTS = {
    "GeneratorValidate": "ValidatedState", "GeneratorResume": "Value", "GeneratorResumeAbrupt": "Value",
    "ReturnCompletion": "ReturnCompletion", "ThrowCompletion": "ThrowCompletion",
}

DRAFT_ID = "sec-runsuspendedcontext"
DRAFT_HEADER = ("RunSuspendedContext ( _context_: an execution context, _completionRecord_: a Completion Record, "
                "): either a normal completion containing either an ECMAScript language value or ~unused~, "
                "or an abrupt completion")


def push(r, ctx):
    r.expect(f"Push {ctx} onto the execution context stack; {ctx} is now the running execution context.")


def transfer(r, ctx, how, message, description):
    result, = r.match(re.escape(f'<emu-meta effects="user-code">Resume the suspended evaluation of {ctx}'
                                f'</emu-meta> {how} {message} as the result of the operation that suspended it. '
                                'Let ') + "(" + PARAMETER.pattern + ")" + re.escape(f" be the {description}."))
    if result in r.bound:
        raise ValueError("resume result would shadow a live binding")
    r.bound.add(result)
    return result


def require_helper(text):
    # The draft factors the tail out of both resume operations. Check
    # that operation too before inlining its context switch.
    body = clauses(text, {DRAFT_ID})[DRAFT_ID]
    rule, = read_algorithms(body, headers={DRAFT_ID: DRAFT_HEADER}, productions={})
    r = Reader(rule)
    ctx, record = r.names["_context_"], r.names["_completionRecord_"]
    caller = r.bind("the running execution context")
    r.expect(f"Suspend {caller}.")
    push(r, ctx)
    result = transfer(r, ctx, "passing", record, "Completion Record passed by the resumed computation")
    r.expect(f"Assert: When we reach this step, {ctx} has already been removed from the execution context stack "
             f"and {caller} is the running execution context again.")
    r.expect(f"Return Completion({result}).")
    r.finish()


def tail(r, obj, message, kind, candidate, unwrap):
    ctx = r.bind(f"{obj}.[[GeneratorContext]]")
    running = f"Set {obj}.[[GeneratorState]] to ~executing~."
    if candidate is not None and r.lines[-1].startswith("1. Return ? RunSuspendedContext("):
        r.expect(running)
        r.expect(f"Return ? RunSuspendedContext({ctx}, {message}).")
        require_helper(candidate)
        return None
    caller = r.bind("the running execution context")
    r.expect(f"Suspend {caller}.")
    r.expect(running)
    push(r, ctx)
    result = transfer(r, ctx, "using", message, kind + " returned by the resumed computation")
    origin = r.index
    r.expect(f"Assert: When we return here, {ctx} has already been removed from the execution context stack "
             f"and {caller} is the currently running execution context.")
    r.expect(f"Return ? {result}.")
    unwrap[r.index] = Saved(result, (origin,))
    return origin, result


def flag(r, value, depth=0):
    done, = r.match(re.escape(f"Return CreateIteratorResultObject({value}, ") + r"(\*(?:true|false)\*)\)\.", depth)
    return bit(done)


def resume(rule, r, candidate):
    obj, brand = r.names["_generator_"], r.names["_generatorBrand_"]
    state = r.bind(f"? GeneratorValidate({obj}, {brand})")
    unwrap = {}
    if rule.clause == schema.RESUME:
        value = r.names["_value_"]
        done, = r.match(re.escape(f"If {state} is ~completed~, return CreateIteratorResultObject(*undefined*, ")
                        + r"(\*(?:true|false)\*)\)\.")
        r.expect(f"Assert: {state} is either ~suspended-start~ or ~suspended-yield~.")
        origin = tail(r, obj, f"NormalCompletion({value})", "value", candidate, unwrap)
        code = NORMAL.replace("@done", bit(done))
    else:
        exit_record = r.names["_abruptCompletion_"]
        r.expect(f"If {state} is ~suspended-start~, then")
        r.expect(f"Set {obj}.[[GeneratorState]] to ~completed~.", 1)
        r.expect("NOTE: Once a generator enters the ~completed~ state it never leaves it and its associated "
                 f"execution context is never resumed. Any execution state associated with {obj} can be discarded "
                 "at this point.", 1)
        r.expect(f"Set {state} to ~completed~.", 1)
        r.expect(f"If {state} is ~completed~, then")
        r.expect(f"If {exit_record} is a return completion, then", 1)
        done = flag(r, exit_record + ".[[Value]]", 2)
        r.expect(f"Return ? {exit_record}.", 1)
        unwrap[r.index] = Saved(exit_record, (0,))
        r.expect(f"Assert: {state} is ~suspended-yield~.")
        origin = tail(r, obj, exit_record, "Completion Record", candidate, unwrap)
        code = ABRUPT.replace("@done", done)
    plan = Plan(code, unwrap=unwrap)
    check_links(rule, plan, parameter="_abruptCompletion_", resumed=origin)
    return plan


def construct(r, name, tag, op):
    value = r.names["_value_"]
    r.expect(f"Return Completion Record {{ [[Type]]: ~{tag}~, [[Value]]: {value}, [[Target]]: ~empty~ }}.")
    return Plan(f"namespace Generator {{\n    fn {name}(value: Value) → Exit {{ {op}(value) }}\n}}")


def prototype(r, param, name, make):
    receiver = r.bind("the *this* value")
    completion = r.bind(f"{make}({r.names[param]})")
    r.expect(f"Return ? GeneratorResumeAbrupt({receiver}, {completion}, ~empty~).")
    target = "returned" if make == "ReturnCompletion" else "thrown"
    return Plan(f"""namespace Generator {{
    fn Client::{name}<Q, X>(c: Client<Q, X>, receiver, value: Value) → Eval<Heap<Q, X>, Value> {{
        let exit := {target}(value);
        c.abrupt(receiver, exit, None)
    }}
}}""", {1: {receiver: "Value"}, 2: {completion: make}})


def next_value(r):
    r.expect(f"Return ? GeneratorResume(*this* value, {r.names['_value_']}, ~empty~).")
    return Plan("""namespace Generator {
    fn Client::next_value<Q, X>(c: Client<Q, X>, receiver, value: Value) → Eval<Heap<Q, X>, Value> {
        c.normal_resume(receiver, Some(value), None)
    }
}""")


def branded(r, kind):
    brand = f"%{kind}IteratorPrototype%"
    r.expect('Return ? <emu-meta suppress-effects="user-code">'
             f'GeneratorResume(*this* value, ~empty~, *"{brand}"*)</emu-meta>.')
    return Plan(f"""namespace Generator {{
    fn Client::{kind.lower()}_next<Q, X>(c: Client<Q, X>, receiver: Value) → Eval<Heap<Q, X>, Value> {{
        c.normal_resume(receiver, None, Some(JSString::ascii("{brand}")))
    }}
}}""")


def read(rule, candidate=None):
    r = Reader(rule)
    if rule.clause in (schema.RESUME, schema.ABRUPT):
        plan = resume(rule, r, candidate)
    elif rule.clause in schema.BRANDED:
        plan = branded(r, schema.BRANDED[rule.clause])
        check_links(rule, plan)
    else:
        plan = {
            schema.RETURN_COMPLETION: lambda: construct(r, "returned", "return", "Returned"),
            schema.THROW_COMPLETION: lambda: construct(r, "thrown", "throw", "Raised"),
            schema.NEXT: lambda: next_value(r),
            schema.RETURN: lambda: prototype(r, "_value_", "return_value", "ReturnCompletion"),
            schema.THROW: lambda: prototype(r, "_exception_", "throw_value", "ThrowCompletion"),
        }[rule.clause]()
        check_links(rule, plan)
    r.finish()
    return plan


NORMAL = """namespace Generator {
    fn Slots::transfer<Q>(g: Slots<Q>, sent: Option<Value>) → Transfer<Q> {
        match g.phase {
            Executing => Immediate(Reentrant),
            Completed => Immediate(AlreadyDone),
            SuspendedStart => Immediate(RunStep(g.body.step(g.body.capture))),
            SuspendedYield(k) => ToYield(k, Completion::normal(sent)),
        }
    }

    fn Slots::request<Q>(g: Slots<Q>, sent: Option<Value>) → Step<Q> {
        match g.transfer(sent) {
            Immediate(step) => step,
            ToYield(k, reply) => RunStep(g.continue_with(k, reply)),
        }
    }

    fn Client::resume<Q, X>(
        c: Client<Q, X>,
        id: ℕ,
        g: Slots<Q>,
        sent: Option<Value>,
        s: Heap<Q, X>,
    ) → (Result<Value, Value> × Heap<Q, X>) {
        match g.request(sent) {
            Reentrant => c.properties().error(TypeError).run(s),
            AlreadyDone => c.result(Undefined, @done).map(Object).run(s),
            RunStep(op) => c.run(activate(s, id, g), op, s),
        }
    }

    fn Client::normal_resume<Q, X>(
        c: Client<Q, X>,
        receiver: Value,
        sent: Option<Value>,
        brand: Option<JSString>,
    ) → Eval<Heap<Q, X>, Value> {
        apply Eval::mk;
        λ s => validate(c.properties(), world(s).fields(), receiver, brand).bind(λ r =>
            Eval::mk(λ t => c.resume(r.id, r.slots, sent, t))).run(s)
    }
}"""


ABRUPT = """namespace Generator {
    fn Client::finish_exit<Q, X>(c: Client<Q, X>, exit: Exit) → Eval<Heap<Q, X>, Value> {
        match exit {
            Returned(v) => c.result(v, @done).map(Object),
            Raised(e) => Iteration::resume(Err(e)),
        }
    }

    fn cancel<Q, X>(s: Heap<Q, X>, id: ℕ, g: Slots<Q>) → Heap<Q, X> {
        let w := world(s);
        update(s, w.save(id, g with { phase = Completed }, w.stack))
    }

    fn Client::interrupt<Q, X>(
        c: Client<Q, X>,
        id: ℕ,
        g: Slots<Q>,
        exit: Exit,
        s: Heap<Q, X>,
    ) → (Result<Value, Value> × Heap<Q, X>) {
        match g.phase {
            Executing => c.properties().error(TypeError).run(s),
            SuspendedStart => c.finish_exit(exit).run(cancel(s, id, g)),
            Completed => c.finish_exit(exit).run(s),
            SuspendedYield(k) => c.run(activate(s, id, g), g.continue_with(k, Err(exit)), s),
        }
    }

    fn Client::abrupt<Q, X>(
        c: Client<Q, X>,
        receiver: Value,
        exit: Exit,
        brand: Option<JSString>,
    ) → Eval<Heap<Q, X>, Value> {
        apply Eval::mk;
        λ s => validate(c.properties(), world(s).fields(), receiver, brand).bind(λ r =>
            Eval::mk(λ t => c.interrupt(r.id, r.slots, exit, t))).run(s)
    }
}"""


def dispatch_proof(normal):
    # Compare the state transition first. Congruence places it under
    # validation without normalizing all of the possible heap effects.
    run, ty, msg = ("resume", "Option<Value>", "v") if normal else ("interrupt", "Generator::Exit", "e")
    return f"""    have same: Generator::Client::candidate_{run}<Q, X> = Generator::Client::{run}<Q, X> := Refl();
    cong_fn(λ (step: Generator::Client<Q, X> → ℕ → Generator::Slots<Q> → {ty} →
            Generator::Heap<Q, X> → (Result<Value, Value> × Generator::Heap<Q, X>)) =>
        Eval::mk(λ s => Generator::validate(c.properties(), Generator::world(s).fields(), x, brand).bind(λ r =>
            Eval::mk(λ t => step(c, r.id, r.slots, {msg}, t))).run(s)), same)"""


def compare(rule, text):
    proof = "    Refl()"
    code = read(rule, text).code
    if rule.clause in (schema.RETURN_COMPLETION, schema.THROW_COMPLETION):
        local = name = "returned" if rule.clause == schema.RETURN_COMPLETION else "thrown"
        root, sig, args = "Generator::", "(v: Value)", "v"
    else:
        root = "Generator::Client::"
        sig = "<Q, X>(c: Generator::Client<Q, X>, x: Value, "
        if rule.clause == schema.RESUME:
            proof = dispatch_proof(True)
            name = "normal_resume"
            local = "transfer|request|resume|normal_resume"
            sig += "v: Option<Value>, brand: Option<JSString>)"
            args = "c, x, v, brand"
        elif rule.clause == schema.ABRUPT:
            proof = dispatch_proof(False)
            name = "abrupt"
            local = "finish_exit|cancel|interrupt|abrupt"
            sig += "e: Generator::Exit, brand: Option<JSString>)"
            args = "c, x, e, brand"
        elif rule.clause in schema.BRANDED:
            name = local = schema.BRANDED[rule.clause].lower() + "_next"
            sig = sig.removesuffix(", ") + ")"
            args = "c, x"
        else:
            name = local = {schema.NEXT: "next_value", schema.RETURN: "return_value",
                            schema.THROW: "throw_value"}[rule.clause]
            sig += "v: Value)"
            args = "c, x, v"
    # In particular, keep Iteration::resume as the transfer of a throw.
    candidate = re.sub(r"(?<!Iteration::)\b(" + local + r")(?=[(<])", r"candidate_\1", code)
    return candidate + f"""

theorem generator_{name}_agrees{sig}:
    {root}candidate_{name}({args}) = {root}{name}({args})
{{
{proof}
}}"""
