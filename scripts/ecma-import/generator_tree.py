"""Independent constructor and resumption equations from ESMeta."""
import generator_schema as schema
import generator_resume_tree
import string_iteration_tree
from arguments_tree import intrinsic
from structured import require
from tree_patterns import abrupt, assign, bit, field, guard, let, node, op, pair, predicate, project, read, returns, steps, throw, variable


SUSPEND = "If _callerContext_ is not already suspended, suspend _callerContext_."


def component(var, name, *, possessive=False, postfix=False):
    form = node("Apo", desc=None) if possessive else node("Of")
    return node("Access", base=variable(var), name=name, kind=node("Component", hasPostfix=postfix), form=form)


def slots():
    names = [field(k) for k in ("GeneratorState", "GeneratorContext", "GeneratorBrand")]
    return node("ListExpression", form=node("LiteralSyntax", entries=names))


def create():
    extra = read("extraSlots")
    empty = node("ListExpression", form=node("EmptyList", isNewUsed=True, typeDesc=None))
    required = slots()
    blank = node("RecordExpression", tname="ExecutionContext", fields=[],
                 form=node("TextWithNoElement", prefix="a new", postfix=None))

    def put(key, value):
        return node("SetStep", ref=component("calleeContext", key), expr=value)

    return steps(
        node("NoteStep", note="_closure_ can contain uses of the Yield operation to yield an IteratorResult object."),
        guard(predicate(extra, "Present", True), assign("extraSlots", empty)),
        let("internalSlotsList", node("ListConcatExpression", exprs=[extra, required])),
        let("generator", op("OrdinaryObjectCreate", read("generatorPrototype"), read("internalSlotsList"))),
        assign("generator", read("generatorBrand"), "GeneratorBrand"),
        assign("generator", node("EnumLiteral", name="suspended-start"), "GeneratorState"),
        let("callerContext", node("ReferenceExpression", ref=node("RunningExecutionContext"))),
        let("calleeContext", blank),
        put("Function", node("NullLiteral")),
        put("Realm", node("ReferenceExpression", ref=node("CurrentRealmRecord"))),
        put("ScriptOrModule", node("ReferenceExpression", ref=component("callerContext", "ScriptOrModule",
                                                                       possessive=True))),
        node("YetStep", expr=node("YetExpression", str=SUSPEND, block=None)),
        node("PushContextStep", ref=variable("calleeContext")),
        node("PerformStep", expr=op("GeneratorStart", read("generator"), read("closure"))),
        node("RemoveContextStep", context=variable("calleeContext"),
             restoreTarget=node("Context", ref=variable("callerContext"))),
        returns(read("generator")),
    )


def list_record():
    create_result = op("CreateIteratorResultObject", read("E"), bit("flag"))
    suspend = node("PerformStep", expr=op("? GeneratorYield", create_result))
    loop = node("ForEachStep", ty=None, variable=variable("E"), expr=read("list"), forward=True, body=steps(suspend))
    body = steps(loop, returns(op("NormalCompletion", node("UndefinedLiteral"))))
    fn = node("AbstractClosureExpression", params=[], captured=[variable("list")], body=body)
    cells = [[field("Iterator"), read("iterator")], [field("NextMethod"), intrinsic("GeneratorPrototype", "next")],
             [field("Done"), bit("done")]]
    record = node("RecordExpression", tname="Iterator Record", fields=cells, form=node("SyntaxLiteral", prefix="the"))
    return steps(let("closure", fn),
                 let("iterator", op("CreateIteratorFromClosure", read("closure"), node("EnumLiteral", name="empty"),
                                    intrinsic("Iterator", "prototype"))), returns(record))


NO_GENERATOR = "If _genContext_ does not have a Generator component, return ~non-generator~."


def internal_slot(name, key):
    return node("HasFieldCondition", ref=variable(name), negation=False, field=[field(key)],
                form=node("InternalSlot"), tyOpt=None)


def validate():
    def require_slot(key):
        return node("PerformStep", expr=op("? RequireInternalSlot", read("generator"), field(key)))

    return steps(
        require_slot("GeneratorState"), require_slot("GeneratorBrand"),
        guard(pair(read("generator", "GeneratorBrand"), read("generatorBrand"), True), throw("mismatch")),
        node("AssertStep", cond=internal_slot("generator", "GeneratorContext")),
        let("state", read("generator", "GeneratorState")),
        guard(pair(read("state"), node("EnumLiteral", name="executing")), throw("busy")),
        returns(read("state")),
    )


def kind():
    return steps(
        let("genContext", node("ReferenceExpression", ref=node("RunningExecutionContext"))),
        node("YetStep", expr=node("YetExpression", str=NO_GENERATOR, block=None)),
        let("generator", node("ReferenceExpression", ref=component("genContext", "Generator", postfix=True))),
        guard(internal_slot("generator", "AsyncGeneratorState"), returns(node("EnumLiteral", name="async"))),
        returns(node("EnumLiteral", name="sync")),
    )


YIELD_CONTEXT = "_genContext_ is the execution context of a generator"
YIELD_RESTORED = "If control reaches here, then _genContext_ is the running execution context again"


def yielding():
    def assertion(text):
        return node("AssertStep", cond=node("ExpressionCondition", expr=node("YetExpression", str=text, block=None)))
    running = node("ReferenceExpression", ref=node("RunningExecutionContext"))
    base = component("genContext", "Generator", postfix=True)
    inner = steps(assertion(YIELD_RESTORED), returns(read("resumptionValue")))
    body = inner["BlockStep"]["block"]["StepBlock"]["steps"]
    return steps(
        let("genContext", running),
        assertion(YIELD_CONTEXT),
        let("generator", node("ReferenceExpression", ref=node("ValueOf", base=base))),
        node("AssertStep", cond=pair(op("GetGeneratorKind"), node("EnumLiteral", name="sync"))),
        assign("generator", node("EnumLiteral", name="suspended-yield"), "GeneratorState"),
        node("RemoveContextStep", context=variable("genContext"), restoreTarget=node("StackTop")),
        let("callerContext", running),
        node("ResumeStep", callerContext=variable("callerContext"), argument=op("NormalCompletion", read("iteratorResult")),
             generatorContext=variable("genContext"), param=variable("resumptionValue"), steps=body),
    )


YIELD_PROOF = """namespace Generator {
    theorem esmeta_yield_domain<Q>(a: Activation<Q>, f: ℕ → Bool):
        a.synchronous(f) = (a.frame.top.generator = Some(a.id) ∧ kind(a.frame.top, f) = Synchronous)
    {
        Refl()
    }

    theorem esmeta_give<Q, X>(a: Activation<Q>, s: Heap<Q, X>, i: ℕ, k: Resume<Q>):
        a.give(s, i, k) =
        (Ok(Object(i)), update(s, world(s).save(a.id, a.g with { phase = SuspendedYield(k) }, a.frame.restore())))
    {
        Refl()
    }

    theorem esmeta_yield_reply<Q>(g: Slots<Q>, k: Resume<Q>, m: Message):
        g.continue_with(k, m) = match k(m) {
            Ok(next) => g.body.step(next),
            Err(exit) => End(Err(exit)),
        }
    {
        Refl()
    }
}"""

START_ASSERT = ("If we return here, the generator either threw an exception or performed either an implicit "
                "or explicit return")


def body_head():
    def param(name, ty):
        return node("Param", name=name, ty=ty, kind=node("Normal"))

    params = [param("functionObject", "an E C M A Script Function Object"),
              param("argumentsList", "a List of ECMAScript language values")]
    return node("SyntaxDirectedOperationHead", target=node("Target", lhsName="GeneratorBody", idx=0, subIdx=0),
                methodName="EvaluateGeneratorBody", isStatic=False, withParams=params,
                retTy="a return completion or a throw completion")


def body():
    func, obj = read("functionObject"), read("G")
    proto = node("StringLiteral", s="%GeneratorPrototype%", form=node("SyntaxLiteral"))
    child = node("NonterminalLiteral", name="FunctionBody", flags=[], ordinal=None, hasArticle=False)
    return steps(
        node("PerformStep", expr=abrupt("?", op("FunctionDeclarationInstantiation", func, read("argumentsList")))),
        let("G", abrupt("?", op("OrdinaryCreateFromConstructor", func, proto, slots()))),
        assign("G", node("EnumLiteral", name="empty"), "GeneratorBrand"),
        assign("G", node("EnumLiteral", name="suspended-start"), "GeneratorState"),
        node("PerformStep", expr=op("GeneratorStart", obj, child)),
        returns(op("ReturnCompletion", obj)),
    )


def body_witness(rule, name, parsed, prose):
    require(rule.key == (schema.BODY, schema.PRODUCTION) and name == "GeneratorBody[0,0].EvaluateGeneratorBody"
            and not prose, "expected the runtime SDO on the GeneratorBody production")
    project(parsed["head"], body_head())
    project(parsed["body"], body())
    return """namespace Generator {
    theorem esmeta_install<Q, X>(e: Entry<Q, X>, n: FunctionNode, i: ℕ, s: Heap<Q, X>):
        let w := world(s);
        let ctx := w.stack.top with { generator = Some(i) };
        let g := Slots::mk(None, SuspendedStart, ctx, e.program(w.extra, n));
        e.install(n, i, s) = (Returned(Object(i)), update(s, w.save(i, g, w.stack with { top = ctx })))
    {
        Refl()
    }

    theorem esmeta_construct<Q, X>(e: Entry<Q, X>, n: FunctionNode, f: ℕ, s: Heap<Q, X>):
        let names := [GeneratorStateName, GeneratorContextName, GeneratorBrandName];
        let make := e.realms.ordinary_create_with(e.ops, f, generator_proto, Some(names), Dictionary::allocate);
        e.construct(n, f, s) = match make.run(s) {
            (Ok(i), t) => e.install(n, i, t),
            (Err(x), t) => (Raised(x), t),
        }
    {
        Refl()
    }

    theorem esmeta_generator_body<Q, X>(
        e: Entry<Q, X>, n: FunctionNode, f: ℕ, xs: List<Value>, s: Heap<Q, X>,
    ): e.evaluate_generator_body(n, f, xs, s) = match e.instantiate(f, xs).run(s) {
            (Ok(_), t) => e.construct(n, f, t),
            (Err(x), t) => (Raised(x), t),
        }
    {
        Refl()
    }
}"""


def starting():
    def body_type(name):
        return node("TypeCheckCondition", expr=read("generatorBody"), negation=False, ty=[name])

    running = node("ReferenceExpression", ref=node("RunningExecutionContext"))
    evaluate = node("InvokeSyntaxDirectedOperationExpression", base=read("generatorBody"), name="Evaluation",
                    args=[], prefix=None, tag=node("None"))
    invoke = node("InvokeAbstractClosureExpression", ref=variable("generatorBody"), args=[])
    result = read("result")
    throwing = steps(node("AssertStep", cond=predicate(result, "Throw")), returns(abrupt("?", result)))
    explicit = guard(predicate(result, "Return"), steps(let("resultValue", read("result", "Value"))), throwing)
    choose = node("IfStep", cond=predicate(result, "Normal"),
                  thenStep=steps(let("resultValue", node("UndefinedLiteral"))), elseStep=explicit,
                  elseConfig=node("ElseConfig", newLine=True, keyword="else", comma=False))
    body = steps(
        let("acGenContext", running),
        let("acGenerator", node("ReferenceExpression", ref=component("acGenContext", "Generator", postfix=True))),
        guard(body_type("a Parse Node"),
              steps(let("result", op("Completion", evaluate))),
              steps(node("AssertStep", cond=body_type("an Abstract Closure")), let("result", op("Completion", invoke)))),
        node("AssertStep", cond=node("ExpressionCondition", expr=node("YetExpression", str=START_ASSERT, block=None))),
        node("RemoveContextStep", context=variable("acGenContext"), restoreTarget=node("StackTop")),
        assign("acGenerator", node("EnumLiteral", name="completed"), "GeneratorState"),
        node("NoteStep", note="Once a generator enters the ~completed~ state it never leaves it and its associated "
             "execution context is never resumed. Any execution state associated with _acGenerator_ can be discarded "
             "at this point."),
        choose,
        returns(op("NormalCompletion", op("CreateIteratorResultObject", read("resultValue"), bit("done")))),
    )
    return steps(
        node("AssertStep", cond=pair(read("generator", "GeneratorState"), node("EnumLiteral", name="suspended-start"))),
        let("genContext", running),
        node("SetStep", ref=component("genContext", "Generator", postfix=True), expr=read("generator")),
        let("closure", node("AbstractClosureExpression", params=[], captured=[variable("generatorBody")], body=body)),
        node("SetEvaluationStateStep", context=variable("genContext"), func=variable("closure"), args=[]),
        assign("generator", read("genContext"), "GeneratorContext"),
        returns(node("EnumLiteral", name="unused")),
    )


START_PROOF = """namespace Generator {
    theorem esmeta_start<Q>(init: Initial<Q>, ctx: Context, input: Body<Q>):
        start(init, ctx, input) = ((), Slots::mk(init.brand, SuspendedStart,
            ctx with { generator = Some(init.id) },
            match input {
                Nullary(code) => code,
                FromSyntax(node, eval) => eval(node),
            }))
    {
        rw(start, init.ready);
        Refl()
    }

    theorem esmeta_completion<Q, X>(c: Client<Q, X>, answer: Reply):
        c.complete(answer) = match answer {
            Err(Raised(x)) => Iteration::resume(Err(x)),
            Err(Returned(x)) => c.result(x, @done).map(Object),
            Ok(_) => c.result(Undefined, @done).map(Object),
        }
    {
        Refl()
    }

    theorem esmeta_finish<Q, X>(c: Client<Q, X>, a: Activation<Q>, s: Heap<Q, X>, answer: Reply):
        c.finish_body(a, s, answer) =
            c.complete(answer).run(update(s, world(s).save(a.id, a.g with { phase = Completed }, a.frame.restore())))
    {
        Refl()
    }
}"""


def witness(rule, body, prose):
    if rule.clause == schema.START:
        require(prose == [START_ASSERT], "unexpected GeneratorStart assertion")
        values = project(body, starting())
        return START_PROOF.replace("@done", values["done"])
    if rule.clause == schema.STRING:
        return string_iteration_tree.witness(body, prose)
    if rule.clause == schema.YIELD:
        require(prose == [YIELD_CONTEXT, YIELD_RESTORED], "unexpected prose in GeneratorYield")
        project(body, yielding())
        return YIELD_PROOF
    if rule.clause in schema.METHODS:
        return generator_resume_tree.witness(rule, body, prose)
    if rule.clause == schema.VALIDATE:
        require(not prose, "unexpected validation prose")
        cases = project(body, validate())
        return f"""namespace Generator {{
    theorem esmeta_validate<S, Q>(ops: PropertyOps<S>, f: Fields<Q>, x: Value, b: Option<JSString>):
        validate(ops, f, x, b) =
        ops.require_internal_slot(x, f.state, λ i has => has(i)).bind(λ _ =>
            inspect(ops, x, f.brand).bind(λ pair => {{
                let (id, g) := pair;
                if g.brand == b {{
                    match g.phase {{
                        Executing => ops.error({cases["busy"]}),
                        _ => Eval::pure(Checked::mk(id, g)),
                    }}
                }} else {{
                    ops.error({cases["mismatch"]})
                }}
            }}))
    {{
        Refl()
    }}
}}"""
    if rule.clause == schema.KIND:
        require(prose == [NO_GENERATOR], "unexpected generator component test")
        project(body, kind())
        return """namespace Generator {
    theorem esmeta_kind(ctx: Context, has: ℕ → Bool): kind(ctx, has) =
        match ctx.generator {
            None => NotGenerator,
            Some(id) => if has(id) { Asynchronous } else { Synchronous },
        }
    {
        Refl()
    }
}"""
    if rule.clause == schema.CREATE:
        require(prose == [SUSPEND], "unexpected context suspension prose")
        project(body, create())
        return """namespace Generator {
    theorem esmeta_create<Q, X>(body: Code<Q>, brand: Option<JSString>, proto: ℕ, extra: Option<List<SlotName>>):
        create<Q, X>(body, brand, proto, extra) =
        Dictionary::allocate(Some(proto), Some((match extra {
            None => [],
            Some(xs) => xs,
        }) ++ [GeneratorStateName, GeneratorContextName, GeneratorBrandName])).bind(λ i =>
            Eval::mk(λ s => {
                let w := world(s);
                let saved := Context::mk(None, w.stack.top.realm, w.stack.top.source, None);
                let entered := w.stack.pause().push(saved, Stack::paused(w.stack));
                let init := Initial::mk<Q>(i, brand, SuspendedStart, Refl());
                (Ok(i), update(s, w.save(i, start(init, entered.top, Nullary(body)).snd, entered.restore())))
            }))
    {
        Refl()
    }
}"""
    require(rule.clause == schema.LIST and not prose, "unexpected list iterator clause or prose")
    x = project(body, list_record())
    return f"""namespace Generator {{
    theorem esmeta_capture_list(xs: List<Value>): list_body(xs).capture = xs {{ Refl() }}

    theorem esmeta_end_list(xs: List<Value>): list_body(xs).step([]) = End(Completion::normal(EndValue(Undefined))) {{ Refl() }}

    theorem esmeta_yield_list(xs, rest: List<Value>, item: Value):
        list_body(xs).step([item, ..rest]) = YieldValue(item, {x['flag']}, λ reply => match reply {{
            Ok(_) => Ok(rest),
            Err(e) => Err(e),
        }})
    {{
        Refl()
    }}

    theorem esmeta_list<X>(rt: Intrinsics, xs: List<Value>):
        list_record<X>(rt, xs) = create<List<Value>, X>(list_body(xs), None, rt.iterator_proto, None).bind(λ i =>
            Eval::pure(Iteration::Record::mk(i, Object(rt.next_method), {x['done']})))
    {{
        Refl()
    }}
}}"""
