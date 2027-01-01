"""Recover the registration equations from ESMeta's structured trees."""
import tree_patterns as t


def header(name, parameters, result):
    params = [t.node("Param", name=var, ty=ty, kind=t.node(mode)) for var, ty, mode in parameters]
    return t.node("AbstractOperationHead", isHostDefined=False, name=name, params=params, retTy=result)


VALUE = ("value", "an ECMAScript language value", "Normal")
KIND = ("kind", "~async-dispose~ or ~sync-dispose~", "Normal")
ADD = header("AddDisposableResource", [
    ("disposableResourceStack", "a List of Disposable Resource Records", "Normal"),
    VALUE, KIND, ("method", "a function object", "Optional"),
], "either a normal completion containing ~unused~ or a throw completion")
GET = header("GetDisposeMethod", [VALUE, KIND],
             "either a normal completion containing either a function object or *undefined*, or a throw completion")
REJECT = header("IfAbruptRejectPromise", [
    ("value", "unknown", "Normal"), ("capability", "unknown", "Normal"),
], "unknown")

UNDEFINED = t.node("UndefinedLiteral")
SYNC = t.node("EnumLiteral", name="sync-dispose")
ASYNC = t.node("EnumLiteral", name="async-dispose")


def record(v, k, m):
    fields = [[t.field("ResourceValue"), v], [t.field("Kind"), k], [t.field("DisposeMethod"), m]]
    return t.let("resource", t.node("RecordExpression", tname="DisposableResource Record", fields=fields,
                                    form=t.node("SyntaxLiteral", prefix="the")))


def add():
    v, k, m = t.read("value"), t.read("kind"), t.read("method")
    supplied = t.steps(t.node("AssertStep", cond=t.pair(v, UNDEFINED)), record(UNDEFINED, k, m))
    nullish = t.node("IsAreCondition", left=[v], right=[UNDEFINED, t.node("NullLiteral")], negation=False)
    done = t.returns(t.node("EnumLiteral", name="unused"))
    skip = t.steps(
        t.guard(t.pair(k, SYNC), done),
        t.node("NoteStep", note="When _value_ is either *undefined* or *null* and _kind_ is ~async-dispose~, "
               "we record that the resource was evaluated to ensure we will still perform an Await when "
               "resources are later disposed."),
        record(UNDEFINED, ASYNC, UNDEFINED),
    )
    lookup = t.steps(
        t.assign("method", t.op("? GetDisposeMethod", v, k)),
        t.guard(t.pair(m, UNDEFINED), t.throw("absent")),
        record(v, k, m),
    )
    return t.steps(
        t.node("IfStep", cond=t.predicate(m, "Present"), thenStep=supplied, elseStep=t.guard(nullish, skip, lookup),
               elseConfig=t.node("ElseConfig", newLine=True, keyword="else", comma=False)),
        t.node("AppendStep", elem=t.read("resource"), ref=t.variable("disposableResourceStack")),
        done,
    )


def values(*args):
    return t.node("ListExpression", form=t.node("LiteralSyntax", entries=list(args)))


def reject():
    v = t.read("value")
    tag = t.node("TypeCheckCondition", expr=v, negation=False, ty=["completion record"])
    reject_call = t.op("? Call", t.read("capability", "Reject"), UNDEFINED, values(t.read("value", "Value")))
    return t.steps(
        t.node("AssertStep", cond=tag),
        t.guard(t.predicate(v, "Abrupt"), t.steps(
            t.node("PerformStep", expr=reject_call),
            t.returns(t.read("capability", "Promise")),
        )),
        t.assign("value", t.abrupt("!", v)),
    )


def closure():
    promise = t.node("IntrinsicExpression", intr=t.node("Intrinsic", base="Promise", props=[]))
    call = t.op("Call", t.read("syncMethod"), t.read("obj"))
    resolve = t.op("! Call", t.read("promiseCapability", "Resolve"), UNDEFINED, values(UNDEFINED))
    body = t.steps(
        t.let("obj", t.node("ThisLiteral", hasArticle=True)),
        t.let("promiseCapability", t.op("! NewPromiseCapability", promise)),
        t.let("result", t.op("Completion", call)),
        t.node("InvokeShorthandStep", name="IfAbruptRejectPromise", args=[t.read("result"), t.read("promiseCapability")]),
        t.node("PerformStep", expr=resolve),
        t.returns(t.read("promiseCapability", "Promise")),
    )
    return t.node("AbstractClosureExpression", params=[], captured=[t.variable("syncMethod")], body=body)


def lookup(label):
    symbol = t.Choice(label, (("dispose", "dispose"), ("asyncDispose", "async_dispose")))
    return t.op("? GetMethod", t.read("value"), t.node("SymbolLiteral", sym=symbol))


def get():
    count = t.node("DecimalMathValueLiteral", n=t.Choice("arity", ((0, 0), (1, 1))))
    name = t.node("StringLiteral", s="", form=t.node("SyntaxLiteral"))
    return t.steps(
        t.guard(t.node("TypeCheckCondition", expr=t.read("value"), negation=True, ty=["an Object"]),
                t.throw("primitive")),
        t.guard(t.pair(t.read("kind"), SYNC), t.returns(lookup("sync"))),
        t.node("AssertStep", cond=t.pair(t.read("kind"), ASYNC)),
        t.let("asyncMethod", lookup("first")),
        t.guard(t.pair(t.read("asyncMethod"), UNDEFINED, True), t.returns(t.read("asyncMethod"))),
        t.let("syncMethod", lookup("fallback")),
        t.guard(t.pair(t.read("syncMethod"), UNDEFINED), t.returns(UNDEFINED)),
        t.let("closure", closure()),
        t.node("NoteStep", note="This function is not observable to user code. It is used to ensure that a "
               "Promise returned from a synchronous `%Symbol.dispose%` method will not be awaited and that "
               "a synchronous exception will be translated to a rejected Promise."),
        t.returns(t.op("CreateBuiltinFunction", t.read("closure"), count, name, values())),
    )


def project(addition, method, rejection):
    t.project(addition["head"], ADD)
    t.project(method["head"], GET)
    t.project(rejection["head"], REJECT)
    return (t.project(addition["body"], add()) | t.project(method["body"], get())
            | t.project(rejection["body"], reject()))


def equations(addition, method, rejection):
    keys = project(addition, method, rejection)
    return f"""
// Registration and the private wrapper, from three ESMeta trees.
namespace Registration {{
    theorem supplied_read<S>(c: Context<S>, k: Disposal::Kind, id: ℕ, valid: ∥c.vm.has_call(id)∥, s: S):
        prepare(c, k, Supplied(id, valid)).run(s) =
            (Ok(Some(Registered(k, None, DirectDispose(id)))), s)
    {{ Refl() }}

    theorem empty_read<S>(c: Context<S>, k: Disposal::Kind, s: S):
        let answer := match k {{
            SyncDispose => None,
            AsyncDispose => Some(Disposal::EmptyAsync<Method>),
        }};
        prepare(c, k, Initializer(Null)).run(s) = (Ok(answer), s)
            ∧ prepare(c, k, Initializer(Undefined)).run(s) = (Ok(answer), s)
    {{
        match k {{ _ => ⟨Refl(), Refl()⟩, }}
    }}

    theorem non_object<S>(c: Context<S>, k: Disposal::Kind, v: Value, missing: object_id(v) = None):
        get(c, v, k) = c.vm.ops.error({keys['primitive']})
    {{
        match v {{
            Object(_) => by ground(object_id),
            _ => Refl(),
        }}
    }}

    theorem from_object<S>(c: Context<S>, k: Disposal::Kind, n: ℕ):
        prepare(c, k, Initializer(Object(n))) =
            get(c, Object(n), k).bind(λ m => match m {{
                None => c.vm.ops.error({keys['absent']}),
                Some(f) => Eval::pure(Some(Registered(k, Some(n), f))),
            }})
    {{ Refl() }}

    theorem append_read<S>(c: Context<S>, k: Disposal::Kind, input: Input(c.vm.has_call), s: Active<S>):
        add(c, k, input).run(s) = {{
            let (m, t) := prepare(c, k, input).run(s.state);
            match m {{
                Err(e) => (Err(e), Active::mk(s.stack, t)),
                Ok(None) => (Ok(()), Active::mk(s.stack, t)),
                Ok(Some(x)) => (Ok(()), Active::mk(s.stack ++ [x], t)),
            }}
        }}
    {{ Refl() }}

    theorem sync_read<S>(c: Context<S>, obj: ℕ):
        get(c, Object(obj), SyncDispose) =
            c.vm.get_method(Object(obj), SymbolKey(c.keys.{keys['sync']})).map(λ m => match m {{
                None => None,
                Some(id) => Some(DirectDispose(id)),
            }})
    {{ Refl() }}

    theorem async_read<S>(c: Context<S>, obj: ℕ):
        get(c, Object(obj), AsyncDispose) = {{
            let m <- c.vm.get_method(Object(obj), SymbolKey(c.keys.{keys['first']}));
            match m {{
                Some(id) => Eval::pure(Some(DirectDispose(id))),
                None => c.vm.get_method(Object(obj), SymbolKey(c.keys.{keys['fallback']})).map(λ backup =>
                    match backup {{
                        None => None,
                        Some(id) => Some(AdaptDispose(Arg::anonymous(c.rt, id, {keys['arity']}))),
                    }}),
            }}
        }}
    {{ Refl() }}

    theorem resume_read<S>(vm: Calls<S>, cap: Capability<S>(vm), next: Value → Eval<S, Value>, x: Value):
        if_abrupt(vm, cap, Ok(x), next) = next(x)
            ∧ if_abrupt(vm, cap, Err(x), next) =
                vm.call(Object(cap.reject), Undefined, Some([x])).bind(λ _ => Eval::pure(Object(cap.promise)))
    {{ ⟨Refl(), Refl()⟩ }}

    theorem body_read<S>(vm: Calls<S>, make: New(vm), f: Builtin::Product<ℕ>, obj: Value, s: S):
        wrap(vm, make, f, obj).run(s) = {{
            let (cap, t) := make(f.realm, s);
            let (r, u) := vm.call(Object(f.code), obj, None).run(t);
            if_abrupt(vm, cap, r, λ _ => Eval::mk(λ v =>
                (Ok(Object(cap.promise)), vm.call(Object(cap.resolve), Undefined, Some([Undefined])).run(v).snd))).run(u)
        }}
    {{ Refl() }}

    theorem private_read(rt: Builtin::Runtime, id: ℕ):
        Builtin::create(rt, Builtin::Request::mk(Builtin::Behaviour::mk(id, false), Arity({keys['arity']}),
            PublicName(StringKey(JSString::units([]))), [], Builtin::defaults)) = Some(adapter(rt, id))
    {{ Refl() }}
}}
"""
