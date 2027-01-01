"""Check the independent built-in, captured method and completion trees.

The slot collection, append and allocation are unparsed in ESMeta. Check
the text in place and track the allocated variable through the remaining
assignments and calls. No structured coverage is claimed for that prose.
"""
import builtin_schema as schema
from closure_tree import assign, op, read
from declarative_tree import boolean, branch, field, ref, returned, var
from structured import block, require, unwrap, variable


def missing(key):
    return {"PredicateCondition": {"expr": ref(key), "negation": True, "op": {"Present": {}}}}


def default(step, key):
    then, _ = branch(step, missing(key))
    node = unwrap(then, "SetStep")
    require(node["ref"] == key, "wrong default target")
    return node["expr"]


def create(rule, body, prose):
    (realm, proto, flag, slots, append, alloc, save, link, extend, place, null, length, name, result) = block(body)
    params = [var(n[1:-1]) for n, _ in rule.parameters]
    _, count, title, _, r, p, prefix, a = params
    require(default(realm, r) == ref({"CurrentRealmRecord": {}}), "wrong default realm")
    target = {"IntrinsicField": {"base": field(r, "Intrinsics"),
                                 "intr": {"Intrinsic": {"base": "Function", "props": ["prototype"]}}}}
    require(default(proto, p) == ref(target), "wrong default intrinsic")
    initial = boolean(default(flag, a))
    opaque = [step[3:] for step in rule.steps[3:6]]
    require(opaque == prose, "changed built-in allocation prose")
    for node, text in zip((slots, append, alloc), opaque, strict=True):
        expr = unwrap(unwrap(node, "YetStep")["expr"], "YetExpression")
        require(expr == {"str": text, "block": None}, "changed order of built-in allocation steps")
    obj = var(opaque[2].split()[1][1:-1])
    require(obj not in params, "expected a new built-in function")
    assign(save, obj, "Async", ref(a))
    assign(link, obj, "Prototype", ref(p))
    ext = boolean(read(extend, obj, "Extensible"))
    assign(place, obj, "Realm", ref(r))
    assign(null, obj, "InitialName", {"NullLiteral": {}})
    short, long = branch(name, missing(prefix), otherwise=True)
    short_call, = block(short)
    long_call, = block(long)
    for node, expected in ((length, op("SetFunctionLength", ref(obj), ref(count))),
                           (short_call, op("SetFunctionName", ref(obj), ref(title))),
                           (long_call, op("SetFunctionName", ref(obj), ref(title), ref(prefix)))):
        require(unwrap(node, "PerformStep")["expr"] == expected, "wrong built-in length or name")
    require(returned(result) == ref(obj), "expected the new built-in")
    return f"""theorem esmeta_builtin<B>(rt: Builtin::Runtime, q: Builtin::Request<B>):
    Builtin::create(rt, q) = {{
        let realm := match q.options.realm {{ None => rt.current, Some(id) => id }};
        let parent := match q.options.proto {{ None => Some(rt.function_proto(realm)), Some(p) => p }};
        let async := match q.options.is_async {{ None => {initial}, Some(b) => b }};
        let ctor: Option<Closure::Construct> := if q.behaviour.constructor {{ Some(BuiltinConstruct) }} else {{ None }};
        let label <- FunctionInfo::label(rt.descriptions, q.name, Builtin::initial, q.options.prefix, rt.overwrite);
        Some(Builtin::Product::mk(q.behaviour.code, BuiltinCall, ctor, q.additional, realm, parent, {ext},
            [], label.update(None), Some(async), [
                Closure::Property::mk(FunctionInfo::length_key, FunctionInfo::cell(Number(FunctionInfo::as_number(q.length)))),
                Closure::Property::mk(FunctionInfo::name_key, FunctionInfo::cell(Str(label.name))),
            ]))
    }}
{{
    Refl()
}}"""


def accessor(rule, body):
    setter = rule.clause == schema.SET
    name, env = [var(n[1:-1]) for n, _ in rule.parameters]
    capture, make, note, result = block(body)
    closure = unwrap(capture, "LetStep")
    data = unwrap(closure["expr"], "AbstractClosureExpression")
    require(data["captured"] == [name, env], "wrong capture")
    params = data["params"]
    require(len(params) == int(setter), "wrong number of parameters")
    bindings = [variable(v) for v in [name, env, *params, closure["variable"]]]
    require(len(set(bindings)) == len(bindings), "duplicate captured binding")
    ret, = block(data["body"])
    wrapped = unwrap(returned(ret), "InvokeAbstractOperationExpression")
    inner, = wrapped["args"]
    require(returned(ret) == op("NormalCompletion", inner), "expected a normal completion")
    checked = unwrap(inner, "ReturnIfAbruptExpression")
    require(checked["check"] is False, "expected ! on captured access")
    call = unwrap(checked["expr"], "InvokeMethodExpression")
    method = "SetMutableBinding" if setter else "GetBindingValue"
    access = {"Access": {"base": env, "name": method, "kind": {"Component": {"hasPostfix": False}},
                         "form": {"Dot": {}}}}
    require(call["access"] == access and call["tag"] == {"None": {}} and call["args"][:-1] == [ref(name), *map(ref, params)],
            "expected the captured binding and value")
    strict = boolean(call["args"][-1])
    obj = unwrap(make, "LetStep")
    arity = unwrap(obj["expr"], "InvokeAbstractOperationExpression")["args"][1]
    length = unwrap(arity, "DecimalMathValueLiteral")["n"]
    require(type(length) is int and length in (0, 1), "expected zero or one")
    blank = {"StringLiteral": {"s": "", "form": {"SyntaxLiteral": {}}}}
    empty = {"ListExpression": {"form": {"LiteralSyntax": {"entries": []}}}}
    require(obj["expr"] == op("CreateBuiltinFunction", ref(closure["variable"]), arity, blank, empty),
            "wrong built-in arguments")
    label = variable(obj["variable"])
    require(label not in bindings[:2] + bindings[-1:] and returned(result) == ref(obj["variable"]),
            "wrong returned accessor")
    require(unwrap(note, "NoteStep")["note"] == f"_{label}_ is never directly accessible to ECMAScript code.",
            "wrong visibility note")
    kind = "Setter" if setter else "Getter"
    invoke = f"""theorem esmeta_put(f: Arg::Setter, s: Arg::Store, v: Value):
    Arg::put(f, s, v) = match s(f.environment).set_mutable_binding(f.name, v, {strict}) {{
        Err(_) => None,
        Ok(env) => Some((Ok(()), Arg::save(s, f.environment, env))),
    }}
{{
    Refl()
}}""" if setter else f"""theorem esmeta_get(f: Arg::Getter, s: Arg::Store):
    Arg::get(f, s) = match s(f.environment).inspect(f.name, {strict}) {{
        Some(Ok(v)) => Some(Ok(v)),
        _ => None,
    }}
{{
    Refl()
}}"""
    return f"""theorem esmeta_{kind.lower()}(rt: Builtin::Runtime, name: JSString, env: ℕ):
    Arg::{kind.lower()}(rt, name, env) = Builtin::create(rt,
        Builtin::Request::mk(Builtin::Behaviour::mk(Arg::{kind}::mk(name, env), false), Arity({length}),
            PublicName(StringKey(JSString::units([]))), [], Builtin::defaults))
{{
    Refl()
}}

{invoke}"""


def witness(rule, body, prose):
    if rule.clause == schema.CREATE:
        return create(rule, body, prose)
    require(not prose, "unexpected unparsed completion or capture step")
    if rule.clause == schema.NORMAL:
        step, = block(body)
        value = var(rule.parameters[0][0][1:-1])
        fields = [["Type", {"EnumLiteral": {"name": "normal"}}], ["Value", ref(value)],
                  ["Target", {"EnumLiteral": {"name": "empty"}}]]
        expected = [[{"FieldLiteral": {"name": key}}, expr] for key, expr in fields]
        require(returned(step) == {"RecordExpression": {"tname": "Completion Record", "fields": expected,
                                                         "form": {"SyntaxLiteral": {"prefix": None}}}},
                "wrong normal completion record")
        return """theorem esmeta_normal<A, E>(x: A): Completion::normal<A, E>(x) = Ok(x) { Refl() }"""
    return accessor(rule, body)
