"""Independent ESMeta patterns for normal and abrupt generator resumption."""
import generator_schema as schema
from structured import require
from tree_patterns import (abrupt, assign, bit, field, guard, let, node, op, pair, predicate, project, read,
                           returns, steps, variable)


RESTORED = ("When we return here, _genContext_ has already been removed from the execution context stack "
            "and _methodContext_ is the currently running execution context")
FINAL = ("Once a generator enters the ~completed~ state it never leaves it and its associated execution context "
         "is never resumed. Any execution state associated with _generator_ can be discarded at this point.")


def tag(name):
    return node("EnumLiteral", name=name)


def record(which):
    fields = [[field("Type"), tag(which)], [field("Value"), read("value")], [field("Target"), tag("empty")]]
    return steps(returns(node("RecordExpression", tname="Completion Record", fields=fields,
                              form=node("SyntaxLiteral", prefix=None))))


def method(constructor, value):
    return steps(let("g", node("ThisLiteral", hasArticle=True)), let("C", op(constructor, read(value))),
                 returns(op("? GeneratorResumeAbrupt", read("g"), read("C"), tag("empty"))))


def normal_method():
    return steps(returns(op("? GeneratorResume", node("ThisLiteral", hasArticle=False), read("value"), tag("empty"))))


def branded(kind):
    target = node("StringLiteral", s=f"%{kind}IteratorPrototype%", form=node("SyntaxLiteral"))
    call = node("InvokeAbstractOperationExpression", name="GeneratorResume",
                args=[node("ThisLiteral", hasArticle=False), tag("empty"), target],
                tag=node("AfterCall", c="suppress-effects"))
    return steps(returns(abrupt("?", call)))


def context_switch(message, result):
    proof = node("AssertStep", cond=node("ExpressionCondition", expr=node("YetExpression", str=RESTORED, block=None)))
    continuation = steps(proof, returns(abrupt("?", read("result"))))
    return (
        let("genContext", read("generator", "GeneratorContext")),
        let("methodContext", node("ReferenceExpression", ref=node("RunningExecutionContext"))),
        node("SuspendStep", variable=variable("methodContext"), remove=False),
        assign("generator", tag("executing"), "GeneratorState"),
        node("PushContextStep", ref=variable("genContext")),
        node("ResumeEvaluationStep", context=variable("genContext"), argument=message,
             param=[variable("result"), result], steps=continuation["BlockStep"]["block"]["StepBlock"]["steps"]),
    )


def resumption(normal, done=None):
    state = read("state")
    done = bit("done") if done is None else done
    validate = let("state", op("? GeneratorValidate", read("generator"), read("generatorBrand")))
    if normal:
        yielded = node("IsAreCondition", left=[state], negation=False,
                       right=[tag("suspended-start"), tag("suspended-yield")])
        return steps(
            validate,
            guard(pair(state, tag("completed")),
                  returns(op("CreateIteratorResultObject", node("UndefinedLiteral"), done))),
            node("AssertStep", cond=yielded),
            *context_switch(op("NormalCompletion", read("value")), "value"),
        )
    exit_record = read("abruptCompletion")
    return steps(
        validate,
        guard(pair(state, tag("suspended-start")), steps(assign("generator", tag("completed"), "GeneratorState"),
                                                        node("NoteStep", note=FINAL), assign("state", tag("completed")))),
        guard(pair(state, tag("completed")), steps(
            guard(predicate(exit_record, "Return"),
                  steps(returns(op("CreateIteratorResultObject", read("abruptCompletion", "Value"), done)))),
            returns(abrupt("?", exit_record)),
        )),
        node("AssertStep", cond=pair(state, tag("suspended-yield"))),
        *context_switch(exit_record, "Completion Record"),
    )


def witness(rule, body, prose):
    key = rule.clause
    if key in (schema.RESUME, schema.ABRUPT):
        require(prose == [RESTORED], "unexpected assertion on the resumed caller")
        normal = key == schema.RESUME
        values = project(body, resumption(normal))
        return (NORMAL if normal else ABRUPT).replace("@done", values["done"])
    require(not prose, "unexpected prose in generator entry")
    if key in (schema.RETURN_COMPLETION, schema.THROW_COMPLETION):
        returning = key == schema.RETURN_COMPLETION
        project(body, record("return" if returning else "throw"))
        name, op_name = ("returned", "Returned") if returning else ("thrown", "Raised")
        return f"""namespace Generator {{
    theorem esmeta_{name}(v: Value): {name}(v) = {op_name}(v) {{ Refl() }}
}}"""
    if key in schema.BRANDED:
        kind = schema.BRANDED[key]
        project(body, branded(kind))
        name = kind.lower() + "_next"
        return f"""namespace Generator {{
    theorem esmeta_{name}<Q, X>(c: Client<Q, X>, x: Value):
        c.{name}(x) = c.normal_resume(x, None, Some(JSString::ascii("%{kind}IteratorPrototype%")))
    {{
        Refl()
    }}
}}"""
    if key == schema.NEXT:
        project(body, normal_method())
        name, call = "next_value", "normal_resume(x, Some(v), None)"
    elif key == schema.RETURN:
        project(body, method("ReturnCompletion", "value"))
        name, call = "return_value", "abrupt(x, returned(v), None)"
    else:
        require(key == schema.THROW, "unexpected generator entry")
        project(body, method("ThrowCompletion", "exception"))
        name, call = "throw_value", "abrupt(x, thrown(v), None)"
    return f"""namespace Generator {{
    theorem esmeta_{name}<Q, X>(c: Client<Q, X>, x, v: Value): c.{name}(x, v) = c.{call} {{
        Refl()
    }}
}}"""


NORMAL = """namespace Generator {
    theorem esmeta_transfer<Q>(g: Slots<Q>, v: Option<Value>):
        g.transfer(v) = match g.phase {
            Completed => Immediate(AlreadyDone),
            Executing => Immediate(Reentrant),
            SuspendedStart => Immediate(RunStep(g.body.step(g.body.capture))),
            SuspendedYield(k) => ToYield(k, Ok(v)),
        }
    {
        Refl()
    }

    theorem esmeta_request<Q>(g: Slots<Q>, v: Option<Value>):
        g.request(v) = match g.transfer(v) {
            ToYield(k, msg) => RunStep(g.continue_with(k, msg)),
            Immediate(step) => step,
        }
    {
        Refl()
    }

    theorem esmeta_resume<Q, X>(c: Client<Q, X>, s: Heap<Q, X>, i: ℕ, g: Slots<Q>, v: Option<Value>):
        c.resume(i, g, v, s) = match g.request(v) {
            AlreadyDone => c.result(Undefined, @done).map(Object).run(s),
            Reentrant => c.properties().error(TypeError).run(s),
            RunStep(op) => c.run(activate(s, i, g), op, s),
        }
    {
        Refl()
    }

    theorem esmeta_normal_entry<Q, X>(c: Client<Q, X>, s: Heap<Q, X>, x: Value, v: Option<Value>, b: Option<JSString>):
        c.normal_resume(x, v, b).run(s) =
        validate(c.properties(), world(s).fields(), x, b).bind(λ r =>
            Eval::mk(λ t => c.resume(r.id, r.slots, v, t))).run(s)
    {
        Refl()
    }
}"""


ABRUPT = """namespace Generator {
    theorem esmeta_finish_exit<Q, X>(c: Client<Q, X>, e: Exit):
        c.finish_exit(e) = match e {
            Returned(v) => c.result(v, @done).map(Object),
            Raised(x) => Iteration::resume(Err(x)),
        }
    {
        Refl()
    }

    theorem esmeta_cancel<Q, X>(s: Heap<Q, X>, i: ℕ, g: Slots<Q>):
        cancel(s, i, g) = update(s, world(s).save(i, g with { phase = Completed }, world(s).stack))
    {
        Refl()
    }

    theorem esmeta_interrupt<Q, X>(c: Client<Q, X>, s: Heap<Q, X>, i: ℕ, g: Slots<Q>, e: Exit):
        c.interrupt(i, g, e, s) = match g.phase {
            Executing => c.properties().error(TypeError).run(s),
            SuspendedStart => c.finish_exit(e).run(cancel(s, i, g)),
            Completed => c.finish_exit(e).run(s),
            SuspendedYield(k) => c.run(activate(s, i, g), g.continue_with(k, Err(e)), s),
        }
    {
        Refl()
    }

    theorem esmeta_abrupt_entry<Q, X>(c: Client<Q, X>, s: Heap<Q, X>, x: Value, e: Exit, b: Option<JSString>):
        c.abrupt(x, e, b).run(s) =
        validate(c.properties(), world(s).fields(), x, b).bind(λ r =>
            Eval::mk(λ t => c.interrupt(r.id, r.slots, e, t))).run(s)
    {
        Refl()
    }
}"""
