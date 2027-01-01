"""Lower validated async control transfers to Heather continuations."""
import draft

NOTICE = f"""// Translated from tc39/ecma262@{draft.REVISION}, spec.html.
// © Ecma International. See LICENSE-ECMA. Regenerate with scripts/ecma-import/async_context.py --write.
"""


def protocol(plan):
    payload = {"~empty~": "None", "~unused~": "Some(UnusedReply)", "*undefined*": "Some(Language(Undefined))"}
    return f"Protocol::mk({str(plan.accepts_unused).lower()}, {payload[plan.signal]})"


def action(kind, x):
    message = {"Normal": f"normal(Some({x}))", "Throw": f"thrown({x})"}[kind]
    return f"λ {x} => {message}"


def promise(plan):
    return NOTICE + f"""import self::async_inputs;

namespace Async {{
    fn is_promise<S>(p: Promises<S>, x: Value, s: S) → Bool {{
        match x {{
            Object(id) => p.state_slot(id, s),
            _ => false,
        }}
    }}

    fn fresh<S>(p: Promises<S>, ctor: ℕ, x: Value) → Eval<S, ℕ> {{
        let cap <- p.create(ctor);
        let _ <- p.vm.call(Object(cap.resolve), Undefined, Some([x]));
        Eval::pure(cap.promise)
    }}

    fn ctor_key → PropertyKey {{ StringKey(JSString::ascii("{plan.key}")) }}

    fn promise_resolve<S>(p: Promises<S>, ctor: ℕ, x: Value) → Eval<S, ℕ> {{
        Eval::mk(λ s => match x {{
            Object(id) => if is_promise(p, x, s) {{
                p.vm.ops.get_object(id, ctor_key).bind(λ y =>
                    if y.same_value(Object(ctor)) {{ Eval::pure(id) }} else {{ fresh(p, ctor, x) }}).run(s)
            }} else {{
                fresh(p, ctor, x).run(s)
            }},
            _ => fresh(p, ctor, x).run(s),
        }})
    }}
}}
"""


def context(plan, other):
    normal, returned, thrown = plan.settlement
    return NOTICE + f"""import self::promise_resolve;

namespace Async {{
    fn normal<A>(v: Option<A>) → Statement::Record<A> {{ Statement::Record::mk(Normal(v), None) }}

    fn thrown(v: Value) → Statement::Record<Value> {{ Statement::Record::mk(Throwing(v), None) }}

    // RunSuspendedContext. The saved caller is supplied to this
    // particular transfer, including each later reaction.
    fn suspended<S, F>(f: Frames<S, F>, ctx: F, code: Code<S, F>, input: Statement::Record<Value>, s: S) → Turn<S, F> {{
        let caller := f.current(s);
        match code(input, f.enter(ctx, s)) {{
            None => FailedPremise,
            Some(resume) => resume(caller),
        }}
    }}

    // RunCallerContext and Await. The second protocol is a local
    // experiment for tc39/ecma262#3435, kept separate from the pin.
    fn draft → Protocol {{ {protocol(plan)} }}

    fn amended → Protocol {{ {protocol(other)} }}

    fn accepts(p: Protocol, value: Option<Payload>) → Bool {{
        match value {{
            Some(UnusedReply) => p.accepts_unused,
            _ => true,
        }}
    }}

    fn resume_handler<S, F>(
        f: Frames<S, F>,
        h: Handlers<F>,
        next: Code<S, F>,
        a: Result<Value, Value>,
        s: S,
    ) → Turn<S, F> {{
        match a {{
            Ok(v) => suspended(f, h.fulfilled.code.context, next, h.fulfilled.code.input(v), s),
            Err(e) => suspended(f, h.rejected.code.context, next, h.rejected.code.input(e), s),
        }}
    }}

    fn caller<S, F>(
        f: Frames<S, F>,
        p: Protocol,
        value: Option<Payload>,
        id: ℕ,
        h: Handlers<F>,
        next: Code<S, F>,
        s: S,
    ) → Answer<S, F> {{
        if accepts(p, value) {{
            Some(λ saved => Waiting(normal(value), f.enter(saved, s), id, h, resume_handler(f, h, next)))
        }} else {{
            None
        }}
    }}

    fn handlers<F>(rt: Builtin::Runtime, ctx: F) → Handlers<F> {{
        let yes := Handler::mk(ctx, {action(plan.actions[0], 'v')});
        let no := Handler::mk(ctx, {action(plan.actions[1], 'e')});
        Handlers::mk(Arg::anonymous(rt, yes, 1), Arg::anonymous(rt, no, 1))
    }}

    theorem creates<F>(rt: Builtin::Runtime, code: Handler<F>):
        Builtin::create(rt, Builtin::Request::mk(Builtin::Behaviour::mk(code, false), Arity(1),
            PublicName(StringKey(JSString::units([]))), [], Builtin::defaults)) = Some(Arg::anonymous(rt, code, 1))
    {{
        Refl()
    }}

    fn wait<S, F>(rt: Runtime<S, F>, p: Protocol, x: Value, next: Code<S, F>, s: S) → Answer<S, F> {{
        let ctx := rt.frames.current(s);
        match promise_resolve(rt.promises, rt.promises.intrinsic, x).run(s) {{
            (Err(e), t) => next(thrown(e), t),
            (Ok(id), t) => {{
                let h := handlers(rt.builtins, ctx);
                caller(rt.frames, p, p.signal, id, h, next, rt.register(id, h, t))
            }},
        }}
    }}

    // Each reaction ignores the returned Completion Record. A failed
    // specification premise is outside that return type.
    fn callback<S, F>(
        t: Turn<S, F>,
        answer: Result<Value, Value>,
        s: S,
    ) → Option<Step<S, F, Statement::Record<Value>>> {{
        match t {{
            Waiting(_, _, _, _, resume) => {{
                let u := resume(answer, s);
                let output := match u {{
                    FailedPremise => None,
                    _ => Some(normal(Some(Undefined))),
                }};
                Some(Step::mk(u, output))
            }},
            _ => None,
        }}
    }}

    // The return annotation of RunSuspendedContext also applies to
    // reactions whose caller intentionally discards the record.
    fn conforms(c: Statement::Record<Payload>) → Bool {{
        match c.effect {{
            Normal(None) => false,
            _ => true,
        }}
    }}

    fn check(c: Statement::Record<Payload>) → Option<Declaration::Token> {{
        match c.effect {{
            Normal(Some(UnusedReply)) => Some(Unused),
            _ => None,
        }}
    }}

    fn returned<S, F>(t: Turn<S, F>) → Option<Declaration::Token> {{
        match t {{
            FailedPremise => None,
            Completed(c, _) => check(c),
            Waiting(c, _, _, _, _) => check(c),
        }}
    }}

    // AsyncBlockStart. Settlement runs after removal of the async
    // context. A throw from a ! Call is a failed specification premise.
    fn notify<S, F>(rt: Runtime<S, F>, target: ℕ, x: Value, t: S, saved: F) → Turn<S, F> {{
        let caller := rt.frames.enter(saved, t);
        match rt.promises.vm.call(Object(target), Undefined, Some([x])).run(caller) {{
            (Ok(_), u) => Completed(normal(Some(UnusedReply)), rt.frames.enter(saved, u)),
            (Err(_), _) => FailedPremise,
        }}
    }}

    fn settle<S, F>(rt: Runtime<S, F>, cap: Capability) → Code<S, F> {{
        λ c t => match c.effect {{
            Normal(_) => Some(notify(rt, cap.{normal}, Undefined, t)),
            Returning(v) => Some(notify(rt, cap.{returned}, v, t)),
            Throwing(e) => Some(notify(rt, cap.{thrown}, e, t)),
            _ => None,
        }}
    }}

    fn closure<S, F>(rt: Runtime<S, F>, cap: Capability, body: Body<S, F>) → Code<S, F> {{
        λ _ => match body {{
            Parsed(eval) => eval(settle(rt, cap)),
            Closure(apply) => apply((), settle(rt, cap)),
        }}
    }}

    fn start<S, F>(
        rt: Runtime<S, F>,
        cap: Capability,
        body: Body<S, F>,
        ctx: F,
        s: S,
    ) → Step<S, F, Declaration::Token> {{
        let t := suspended(rt.frames, ctx, closure(rt, cap, body), normal(None), s);
        Step::mk(t, returned(t))
    }}

    // AwaitExpression : `await` UnaryExpression
    fn expression<S, F>(
        rt: Runtime<S, F>,
        p: Protocol,
        child: Declaration::Expression<S, F → Turn<S, F>>,
    ) → Run<S, F> {{
        λ k => child(
            λ ref => Declaration::propagate(rt.promises.vm.ops.get_value(ref), λ read => wait(rt, p, read.value, k), k),
            k,
        )
    }}

    // UnaryExpression : CoverAwaitExpressionAndAwaitUsingDeclarationHead
    fn cover<S, F, C>(node: C, covered: C → Run<S, F>) → Run<S, F> {{
        λ k => covered(node, k)
    }}
}}
"""
