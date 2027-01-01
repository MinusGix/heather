"""Generate installation, return to the caller and completion from GeneratorStart.

Only ordinary fall-through, return and throw can escape the body. Its
intermediate yields use the same suspended code as GeneratorResume.
"""
import re

from iterator_model import Plan, Saved
from references import Reader, bit


def choose_value(r, result, depth):
    r.expect(f"If {result} is a normal completion, then", depth)
    value = r.bind("*undefined*", depth + 1)
    r.expect(f"Else if {result} is a return completion, then", depth)
    r.expect(f"Let {value} be {result}.[[Value]].", depth + 1)
    return value


def result_object(r, value, *, earlier=False, resume=None):
    opening = f"Let {resume} be " if resume else "Return "
    prefix = "" if earlier else "NormalCompletion("
    suffix = "." if earlier else ")."
    flag, = r.match(re.escape(f"{opening}{prefix}CreateIteratorResultObject({value}, ")
                    + r"(\*(?:true|false)\*)" + re.escape(")" + suffix), 2 if resume else 1)
    return bit(flag)


def read(rule, *, earlier=False, draft=False):
    r = Reader(rule)
    after, unwrap = {}, {}
    obj, body = r.names["_generator_"], r.names["_generatorBody_"]
    prefix = "The value of " if earlier else ""
    r.expect(f"Assert: {prefix}{obj}.[[GeneratorState]] is ~suspended-start~.")
    ctx = r.bind("the running execution context")
    r.expect(f"Set the Generator component of {ctx} to {obj}.")
    closure = r.bind_between("Let ", f" be a new Abstract Closure with no parameters that captures {body} "
                             "and performs the following steps when called:")
    active = r.bind("the running execution context", 1)
    running = r.bind(f"the Generator component of {active}", 1)
    r.expect(f"If {body} is a Parse Node, then", 1)
    after[r.index] = {body: "FunctionBody"}
    result = r.bind(f"Completion(Evaluation of {body})", 2)
    from_node = r.index
    r.expect("Else,", 1)
    r.expect(f"Assert: {body} is an Abstract Closure with no parameters.", 2)
    after[r.index] = {body: "Closure0"}
    invoke = f"{body}()" if earlier else f"Completion({body}())"
    r.expect(f"Let {result} be {invoke}.", 2)
    from_closure = r.index
    r.expect("Assert: If we return here, the generator either threw an exception or performed either "
             "an implicit or explicit return.", 1)
    r.expect(f"Remove {active} from the execution context stack and restore the execution context that is at the "
             "top of the execution context stack as the running execution context.", 1)
    r.expect(f"Set {running}.[[GeneratorState]] to ~completed~.", 1)
    r.expect("NOTE: Once a generator enters the ~completed~ state it never leaves it and its associated execution "
             f"context is never resumed. Any execution state associated with {running} can be discarded at this point.", 1)
    if draft:
        r.expect(f"If {result} is a throw completion, then", 1)
        resume = r.bind(result, 2)
        r.expect("Else,", 1)
        value = choose_value(r, result, 2)
        after[r.index] = {value: "Value"}
        done = result_object(r, value, resume=resume)
        caller = r.bind("the running execution context", 1)
        r.expect(f"Resume {caller}, passing {resume}.", 1)
        r.expect("Assert: This step is never reached.", 1)
    else:
        value = choose_value(r, result, 1)
        after[r.index] = {value: "Value"}
        r.expect("Else,", 1)
        r.expect(f"Assert: {result} is a throw completion.", 2)
        r.expect(f"Return ? {result}.", 2)
        unwrap[r.index] = Saved(result, (from_node, from_closure))
        done = result_object(r, value, earlier=earlier)
    r.expect(f"Set the code evaluation state of {ctx} such that when evaluation is resumed for that execution "
             f"context, {closure} will be called with no arguments.")
    r.expect(f"Set {obj}.[[GeneratorContext]] to {ctx}.")
    r.expect("Return ~unused~.")
    r.finish()
    # Returning an object in the earlier edition implicitly wraps it in
    # a normal completion. An explicit draft resume targets the restored
    # caller and never returns to this generator.
    return Plan(emit(done, draft), after, unwrap)


def emit(done, draft):
    branches = """            Ok(_) => c.result(Undefined, @done).map(Object),
            Err(Returned(v)) => c.result(v, @done).map(Object),
            Err(Raised(e)) => Iteration::resume(Err(e)),"""
    transfer = "c.complete(outcome).run(caller)"
    if draft:
        branches = """            Err(Raised(e)) => Iteration::resume(Err(e)),
            Ok(_) => c.result(Undefined, @done).map(Object),
            Err(Returned(v)) => c.result(v, @done).map(Object),"""
        transfer = """let resumption := c.complete(outcome);
        resumption.run(caller)"""
    return START.replace("@branches", branches).replace("@done", done).replace("@transfer", transfer)


def compare(rule, *, earlier=False):
    # The draft reverses the tests before explicitly resuming the caller.
    draft = not earlier and len(rule.steps) > 15 and rule.steps[15].endswith(" is a throw completion, then")
    code = read(rule, earlier=earlier, draft=draft).code
    candidate = re.sub(r"\b(start|complete|finish_body)(?=[(<])", r"candidate_\1", code)
    return candidate + """

namespace Generator {
    theorem installation_agrees<Q>(init: Initial<Q>, ctx: Context, source: Body<Q>):
        candidate_start(init, ctx, source) = start(init, ctx, source)
    {
        Refl()
    }

    theorem completion_agrees<Q, X>(c: Client<Q, X>, result: Reply):
        c.candidate_complete(result) = c.complete(result)
    {
        match result {
            Ok(_) => Refl(),
            Err(Returned(_)) => Refl(),
            Err(Raised(_)) => Refl(),
        }
    }

    theorem finish_body_agrees<Q, X>(c: Client<Q, X>, a: Activation<Q>, s: Heap<Q, X>, result: Reply):
        c.candidate_finish_body(a, s, result) = c.finish_body(a, s, result)
    {
        rw(Client::candidate_finish_body, Client::finish_body, completion_agrees(c, result));
        Refl()
    }
}"""


START = """namespace Generator {
    fn start<Q>(initial: Initial<Q>, ctx: Context, source: Body<Q>) → (Unit × Slots<Q>) {
        let active := ctx with { generator = Some(initial.id) };
        let code := match source {
            FromSyntax(node, evaluate) => evaluate(node),
            Nullary(closure) => closure,
        };
        ((), Slots::mk(initial.brand, initial.phase, active, code))
    }

    fn Client::complete<Q, X>(c: Client<Q, X>, outcome: Reply) → Eval<Heap<Q, X>, Value> {
        let result := Completion::retain(outcome);
        match result {
@branches
        }
    }

    fn Client::finish_body<Q, X>(
        c: Client<Q, X>,
        a: Activation<Q>,
        active: Heap<Q, X>,
        outcome: Reply,
    ) → (Result<Value, Value> × Heap<Q, X>) {
        let caller := a.leave(active, Completed);
        @transfer
    }
}"""
