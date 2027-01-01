"""Independent equations from ESMeta's Iterator Record algorithms.

Check the complete tree before constructing a witness. In particular,
? on a saved local is different from ? on its original invocation.
"""
import iterator_schema as schema
from arguments_tree import intrinsic
from function_tree import literal
from structured import require
from tree_patterns import (TRUE, Choice, abrupt, assign, bit, field, guard, let,
                           node, op, pair, predicate, project, read, returns,
                           steps, variable)


def has_type(expr, ty="an Object", *, negative=False):
    return node("TypeCheckCondition", expr=expr, negation=negative, ty=[ty])


def key(label="key"):
    return Choice(label, tuple((literal(k), k) for k in ("done", "value")))


def unwrap(name):
    return returns(abrupt("?", read(name)))


def done(label):
    return assign("iteratorRecord", bit(label), "Done")


def caught(name):
    return (guard(predicate(read(name), "Throw"), steps(done("thrown"), unwrap(name))),
            assign(name, abrupt("!", read(name))))


def pattern(clause):
    obj, rec, result = read("obj"), read("iteratorRecord"), read("result")
    it = read("iteratorRecord", "Iterator")
    end = node("EnumLiteral", name="done")
    error = node("ThrowStep", name="TypeError")
    if clause == schema.COMPLETION:
        c = read("completionRecord")
        return steps(node("AssertStep", cond=has_type(c, "completion record")), returns(c))
    if clause == schema.DIRECT:
        fields = [[field("Iterator"), obj], [field("NextMethod"), read("nextMethod")], [field("Done"), bit("start")]]
        record = node("RecordExpression", tname="Iterator Record", fields=fields, form=node("SyntaxLiteral", prefix="the"))
        return steps(let("nextMethod", op("? Get", obj, literal("next"))),
                     let("iteratorRecord", record), returns(rec))
    if clause == schema.FROM:
        return steps(let("iterator", op("? Call", read("method"), obj)),
                     guard(has_type(read("iterator"), negative=True), error),
                     returns(op("? GetIteratorDirect", read("iterator"))))
    if clause == schema.NEXT:
        def invoke(*args):
            return steps(let("result", op("Completion", op("Call", read("iteratorRecord", "NextMethod"), it, *args))))

        args = node("ListExpression", form=node("LiteralSyntax", entries=[read("value")]))
        return steps(guard(predicate(read("value"), "Present", True), invoke(), invoke(args)),
                     *caught("result"), guard(has_type(result, negative=True), steps(done("invalid"), error)),
                     returns(result))
    if clause in (schema.COMPLETE, schema.VALUE):
        access = op("? Get", read("iteratorResult"), key())
        return steps(returns(op("ToBoolean", access) if clause == schema.COMPLETE else access))
    if clause == schema.STEP:
        return steps(let("result", op("? IteratorNext", rec)),
                     let("done", op("Completion", op("IteratorComplete", result))),
                     *caught("done"), guard(pair(read("done"), TRUE), steps(done("finished"), returns(end))),
                     returns(result))
    if clause == schema.STEP_VALUE:
        return steps(let("result", op("? IteratorStep", rec)), guard(pair(result, end), steps(returns(end))),
                     let("value", op("Completion", op("IteratorValue", result))),
                     guard(predicate(read("value"), "Throw"), steps(done("thrown"))), unwrap("value"))
    if clause == schema.CLOSE:
        inner = read("innerResult")
        value = read("innerResult", "Value")
        method = read("return")
        close = steps(let("return", value), guard(pair(method, node("UndefinedLiteral")), unwrap("completion")),
                      assign("innerResult", op("Completion", op("Call", method, read("iterator")))))
        return steps(node("AssertStep", cond=has_type(it)), let("iterator", it),
                     let("innerResult", op("Completion", op("GetMethod", read("iterator"), literal("return")))),
                     guard(predicate(inner, "Normal"), close),
                     guard(predicate(read("completion"), "Throw"), unwrap("completion")),
                     guard(predicate(inner, "Throw"), unwrap("innerResult")),
                     guard(has_type(value, negative=True), error), unwrap("completion"))
    if clause == schema.RESULT:
        def write(field, arg):
            call = op("! CreateDataPropertyOrThrow", obj, key(field), read(arg))
            return node("PerformStep", expr=call)
        return steps(let("obj", op("OrdinaryObjectCreate", intrinsic("Object", "prototype"))),
                     write("first", "value"), write("second", "done"), returns(obj))
    if clause == schema.TO_LIST:
        empty = node("ListExpression", form=node("EmptyList", isNewUsed=True, typeDesc=None))
        body = steps(let("next", op("? IteratorStepValue", rec)),
                     guard(pair(read("next"), end), steps(returns(read("values")))),
                     node("AppendStep", elem=read("next"), ref=variable("values")))
        return steps(let("values", empty), node("RepeatStep", cond=node("NoCondition"), body=body))
    require(clause == schema.CLOSE_ALL, "unexpected iterator clause")
    call = op("Completion", op("IteratorClose", read("iter"), read("completion")))
    loop = node("ForEachStep", ty=None, variable=variable("iter"), expr=read("iters"),
                forward=False, body=steps(assign("completion", call)))
    return steps(loop, unwrap("completion"))


def witness(rule, body, prose):
    require(not prose, "unexpected iterator prose")
    x = project(body, pattern(rule.clause))
    # State equations directly in terms of the calls and saved results.
    # Check auxiliary continuations too, even on inputs unreachable in
    # a particular surrounding expression.
    return "namespace Iteration {\n" + equation(rule.clause, x) + "\n}"


def equation(clause, x):
    if clause == schema.COMPLETION:
        return """    theorem esmeta_retain<A, E>(c: Result<A, E>): Completion::retain(c) = c { Refl() }

    theorem esmeta_capture<S, A>(action: Eval<S, A>, s: S):
        capture(action).run(s) = (Ok(action.run(s).fst), action.run(s).snd)
    {
        Refl()
    }"""
    if clause == schema.DIRECT:
        return f"""    theorem esmeta_direct<S>(vm: Calls<S>, id: ℕ):
        direct(vm, id) = vm.ops.get_object(id, StringKey(JSString::ascii("next"))).bind(
            λ m => Eval::pure(Record::mk(id, m, {x["start"]})))
    {{
        Refl()
    }}"""
    if clause == schema.FROM:
        return """    theorem esmeta_from_method<S>(vm: Calls<S>, v: Value, m: ℕ, ok: vm.has_call(m) = true):
        from_method(vm, v, m, ok) = vm.call(Object(m), v, None).bind(λ result => match result {
            Object(id) => direct(vm, id),
            _ => vm.ops.error(TypeError),
        })
    {
        Refl()
    }"""
    if clause == schema.NEXT:
        return f"""    theorem esmeta_next<S>(vm: Calls<S>, r: Record, s: S, v: Option<Value>):
        next(vm, v).run(Session::mk(r, s)) =
        capture(lift(vm.call(r.method, Object(r.iterator), v.map(λ x => [x])))).bind(accept(vm)).run(Session::mk(r, s))
    {{
        Refl()
    }}

    theorem esmeta_accept<S>(vm: Calls<S>, c: Result<Value, Value>):
        accept(vm, c) = match c {{
            Err(e) => mark({x["thrown"]}).bind(λ _ => resume(Err(e))),
            Ok(Object(id)) => Eval::pure(id),
            Ok(_) => mark({x["invalid"]}).bind(λ _ => lift(vm.ops.error(TypeError))),
        }}
    {{
        Refl()
    }}"""
    if clause == schema.COMPLETE:
        return f"""    theorem esmeta_complete<S>(vm: Calls<S>, host: Host, id: ℕ):
        complete(vm, host, id) = vm.ops.get_object(id, StringKey(JSString::ascii("{x["key"]}"))).map(host.to_boolean)
    {{
        Refl()
    }}"""
    if clause == schema.VALUE:
        return f"""    theorem esmeta_value<S>(vm: Calls<S>, id: ℕ):
        value(vm, id) = vm.ops.get_object(id, StringKey(JSString::ascii("{x["key"]}")))
    {{
        Refl()
    }}"""
    if clause == schema.STEP:
        return f"""    theorem esmeta_step<S>(vm: Calls<S>, h: Host):
        step(vm, h) = next(vm, None).bind(λ id => capture(lift(complete(vm, h, id))).bind(inspect(id)))
    {{
        Refl()
    }}

    theorem esmeta_inspect<S>(id: ℕ, c: Result<Bool, Value>):
        inspect<S>(id, c) = match c {{
            Err(e) => mark({x["thrown"]}).bind(λ _ => resume(Err(e))),
            Ok(true) => mark({x["finished"]}).bind(λ _ => Eval::pure(None)),
            Ok(false) => Eval::pure(Some(id)),
        }}
    {{
        Refl()
    }}"""
    if clause == schema.STEP_VALUE:
        return f"""    theorem esmeta_step_value<S>(vm: Calls<S>, h: Host):
        step_value(vm, h) = step(vm, h).bind(λ result => match result {{
            None => Eval::pure(None),
            Some(id) => capture(lift(value(vm, id))).bind(receive),
        }})
    {{
        Refl()
    }}

    theorem esmeta_receive<S>(c: Result<Value, Value>):
        receive<S>(c) = match c {{
            Err(e) => mark({x["thrown"]}).bind(λ _ => resume(Err(e))),
            Ok(v) => Eval::pure(Some(v)),
        }}
    {{
        Refl()
    }}"""
    if clause == schema.CLOSE:
        return """    theorem esmeta_close<S, A>(vm: Calls<S>, r: Record, c: Result<A, Value>):
        close(vm, r, c) =
        capture(vm.get_method(Object(r.iterator), StringKey(JSString::ascii("return")))).bind(
            close_method(vm, Object(r.iterator), c))
    {
        Refl()
    }

    theorem esmeta_close_method<S, A>(vm: Calls<S>, o: Value, c: Result<A, Value>, m: Result<Option<ℕ>, Value>):
        close_method(vm, o, c, m) = match m {
            Ok(None) => resume(c),
            Ok(Some(f)) => capture(vm.call(Object(f), o, None)).bind(combine(vm, c)),
            Err(e) => combine(vm, c, Err(e)),
        }
    {
        Refl()
    }

    theorem esmeta_combine<S, A>(vm: Calls<S>, c: Result<A, Value>, x: Result<Value, Value>):
        combine(vm, c, x) = match c {
            Err(e) => resume(Err(e)),
            Ok(v) => match x {
                Err(e) => resume(Err(e)),
                Ok(Object(_)) => Eval::pure(v),
                Ok(_) => vm.ops.error(TypeError),
            },
        }
    {
        Refl()
    }"""
    if clause == schema.RESULT:
        return f"""    theorem esmeta_result<S>(f: DescriptorFactory<S>, ops: PropertyOps<S>, v: Value, d: Bool):
        result_object(f, ops, v, d) = f.create(Some(f.proto), None).bind(λ o =>
            f.ordinary.create_or_throw(ops, o, StringKey(JSString::ascii("{x['first']}")), v).bind(λ _ =>
            f.ordinary.create_or_throw(ops, o, StringKey(JSString::ascii("{x['second']}")), Boolean(d)).bind(λ _ =>
            Eval::pure(o))))
    {{
        Refl()
    }}"""
    if clause == schema.TO_LIST:
        return """    theorem esmeta_collect_start<S>(vm: Calls<S>, h: Host):
        to_list(vm, h).initial = []
    {
        Refl()
    }

    theorem esmeta_collect_step<S>(vm: Calls<S>, h: Host, xs: List<Value>):
        to_list(vm, h).poll(xs) = step_value(vm, h).bind(λ item => match item {
            None => Eval::pure(CompleteList(xs)),
            Some(v) => Eval::pure(ExtendList(xs ++ [v])),
        })
    {
        Refl()
    }"""
    require(clause == schema.CLOSE_ALL, "unexpected iterator equation")
    return """    theorem esmeta_close_empty<S, A>(vm: Calls<S>, c: Result<A, Value>):
        close_all(vm, [], c) = resume(c)
    {
        Refl()
    }

    theorem esmeta_close_all<S, A>(vm: Calls<S>, r: Record, rs: List<Record>, c: Result<A, Value>):
        close_all(vm, [r, ..rs], c) = capture(close_all(vm, rs, c)).bind(λ saved => close(vm, r, saved))
    {
        Refl()
    }"""
