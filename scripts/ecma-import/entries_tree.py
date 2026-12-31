"""Project whole ESMeta bodies for the three APIs, their filter and array builder."""
from source import ARRAY_FROM_LIST, GET_KEYS, OWN_NAMES, OWN_SYMBOLS, REFLECT_KEYS
from structured import require
from tree_patterns import (Choice, assign, compound, guard, let, method, node, op, pair,
                           project, read, ref, returns, steps, throw, variable)


def each(item, source, forward, *body):
    return node("ForEachStep", ty=None, variable=variable(item), expr=read(source),
                forward=forward, body=steps(*body))


def build():
    num = node("ConversionExpression", op=node("ToNumber"), expr=read("n"), form=node("SyntaxLiteral"))
    zero = node("DecimalMathValueLiteral", n=0)
    inc = node("BinaryExpression", left=read("n"), op=node("Add"), right=node("DecimalMathValueLiteral", n=1))
    forward = Choice("forward", ((True, True), (False, False)))
    create = op("! CreateDataPropertyOrThrow", read("array"), op("! ToString", num), read("e"))
    return steps(let("array", op("! ArrayCreate", zero)), let("n", zero),
                 each("e", "elements", forward, node("PerformStep", expr=create), assign("n", inc)),
                 returns(read("array")))


def snapshot(obj):
    return let("keys", method("?", obj, "OwnPropertyKeys", effects=True))


def check(var, ty, negative=False):
    return node("TypeCheckCondition", expr=read(var), negation=negative, ty=[ty])


def tag(label):
    return Choice(label, tuple((node("EnumLiteral", name=t), t) for t in ("symbol", "string")))


def select():
    def accepts(kind):
        return compound(check("nextKey", "a " + kind), "And", pair(read("type"), tag(kind.lower())))

    test = compound(accepts("Symbol"), "Or", accepts("String"))
    append = node("AppendStep", elem=read("nextKey"), ref=ref("nameList"))
    empty = node("ListExpression", form=node("EmptyList", isNewUsed=True, typeDesc=None))
    return steps(let("obj", op("? ToObject", read("O"))), snapshot("obj"), let("nameList", empty),
                 each("nextKey", "keys", True, guard(test, steps(append))), returns(read("nameList")))


def caller():
    return steps(returns(op("CreateArrayFromList", op("? GetOwnPropertyKeys", read("O"), tag("kind")))))


def reflect():
    return steps(guard(check("target", "an Object", True), throw("error")), snapshot("target"),
                 returns(op("CreateArrayFromList", read("keys"))))


def read_tree(rule, body, prose):
    require(not prose, "unexpected unparsed key step")
    handlers = {ARRAY_FROM_LIST: build, GET_KEYS: select, OWN_NAMES: caller,
                OWN_SYMBOLS: caller, REFLECT_KEYS: reflect}
    return project(body, handlers[rule.clause]())


def building(forward):
    xs = "elements" if forward else "elements.rev()"
    return f"""theorem ESMeta::build_array<X>(f: JSArray::Factory<X>, elements: List<Value>):
    JSArray::from_list(f, elements) = {{
        let a <- JSArray::create(f.vm.ops, f.prototype, 0, None);
        JSArray::fill(f, a, {xs}, 0)
    }}
{{
    Refl()
}}

theorem ESMeta::fill_array<X>(f: JSArray::Factory<X>, a: ℕ, elements: List<Value>, n: ℕ):
    JSArray::fill(f, a, elements, n) =
    match elements {{
        [] => Eval::pure(Some(a)),
        [v, ..rest] => {{
            let s <- f.vm.to_string(f.symbol, DecimalKey::extend(f.digits), Number(JSArray::num(n)));
            let write <- JSArray::write_element(f, a, StringKey(s), v);
            match write {{
                Some(_) => JSArray::fill(f, a, rest, Succ(n)),
                None => Eval::pure(None),
            }}
        }},
    }}
{{
    match elements {{ _ => Refl(), }}
}}"""


def filtering(symbol, string):
    def decide(label):
        if symbol == string:
            return "true" if symbol == label else "false"
        return "k.symbol()" if symbol == label else "! k.symbol()"

    return f"""theorem ESMeta::own_key_filter<S>(m: OwnMethods<S>, o: PropertyOps<S>, v: Value, t: KeyKind):
    m.get_keys(o, v, t) = {{
        let id <- o.to_object(v);
        let names <- m.keys(id);
        Eval::pure(names.filter(λ k => match t {{
            KeepStrings => {decide("string")},
            KeepSymbols => {decide("symbol")},
        }}))
    }}
{{
    Refl()
}}"""


def witness(rule, body, prose):
    fields = read_tree(rule, body, prose)
    if rule.clause == ARRAY_FROM_LIST:
        return building(**fields)
    if rule.clause == GET_KEYS:
        return filtering(**fields)
    if rule.clause == REFLECT_KEYS:
        return f"""theorem ESMeta::own_keys<X>(f: JSArray::Factory<X>, m: OwnMethods<JSArray::Heap<X>>, v: Value):
    JSArray::own_keys(f, m, v) =
    match v {{
        Object(id) => {{
            let keys <- m.keys(id);
            JSArray::from_list(f, keys.map(PropertyKey::value))
        }},
        _ => f.vm.ops.error({fields['error']}),
    }}
{{
    Refl()
}}"""
    api = "names" if rule.clause == OWN_NAMES else "symbols"
    kind = "KeepStrings" if fields["kind"] == "string" else "KeepSymbols"
    return f"""theorem ESMeta::object_{api}<X>(f: JSArray::Factory<X>, m: OwnMethods<JSArray::Heap<X>>, v: Value):
    JSArray::{api}(f, m, v) = {{
        let projected <- m.get_keys(f.vm.ops, v, {kind});
        JSArray::from_list(f, projected.map(PropertyKey::value))
    }}
{{
    Refl()
}}"""
