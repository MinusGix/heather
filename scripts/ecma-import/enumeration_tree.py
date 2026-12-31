"""Independently project enumeration from ESMeta, including empty and literal Lists."""
from entries_tree import each
from source import ENUMERABLE, OBJECT_ENTRIES, OBJECT_KEYS, OBJECT_VALUES
from structured import require
from tree_patterns import (Choice, bit, compound, guard, let, method, node, op, pair,
                           project, read, ref, returns, steps)


KINDS = {"key": "EnumKeys", "value": "EnumValues", "key+value": "EnumEntries"}


def tag(label):
    return Choice(label, tuple((node("EnumLiteral", name=t), k) for t, k in KINDS.items()))


def algorithm():
    def branch(label):
        return pair(read("kind"), tag(label))

    def append(var):
        return node("AppendStep", elem=read(var), ref=ref("results"))

    def literal(k, v):
        return node("LiteralSyntax", entries=[read(k), read(v)])

    members = Choice("value_first", ((literal("key", "value"), False), (literal("value", "key"), True)))
    entry = op("CreateArrayFromList", node("ListExpression", form=members))
    allocate = steps(node("AssertStep", cond=branch("entries")), let("entry", entry), append("entry"))
    get = let("value", op("? Get", read("O"), read("key")))
    by_value = steps(get, guard(branch("values"), steps(append("value")), allocate))
    choose = steps(guard(branch("names"), steps(append("key")), by_value))
    visible = compound(pair(read("desc"), node("UndefinedLiteral"), True), "And",
                       pair(read("desc", "Enumerable"), bit("enumerable")))
    lookup = let("desc", method("?", "O", "GetOwnProperty", read("key"), effects=True))
    ty = Choice("symbol", ((["a String"], False), (["a Symbol"], True)))
    wanted = node("TypeCheckCondition", expr=read("key"), negation=False, ty=ty)
    body = guard(wanted, steps(lookup, guard(visible, choose)))
    forward = Choice("forward", ((True, True), (False, False)))
    empty = node("ListExpression", form=node("EmptyList", isNewUsed=True, typeDesc=None))
    return steps(let("ownKeys", method("?", "O", "OwnPropertyKeys", effects=True)),
                 let("results", empty), each("key", "ownKeys", forward, body), returns(read("results")))


def caller(result):
    return steps(let("obj", op("? ToObject", read("O"))),
                 let(result, op("? EnumerableOwnProperties", read("obj"), tag("mode"))),
                 returns(op("CreateArrayFromList", read(result))))


def read_tree(rule, body, prose):
    require(not prose, "unexpected unparsed enumeration step")
    if rule.clause == ENUMERABLE:
        data = project(body, algorithm())
        require(len({data["names"], data["values"], data["entries"]}) == 3, "inconsistent kind assertion")
        return data
    result = {OBJECT_KEYS: "keyList", OBJECT_VALUES: "valueList", OBJECT_ENTRIES: "entryList"}[rule.clause]
    return project(body, caller(result))


def enumerate_tree(forward, symbol, enumerable, names, values, entries, value_first):
    xs = "xs" if forward else "xs.rev()"
    test = "k.symbol()" if symbol else "! k.symbol()"
    fields = "val, k.value()" if value_first else "k.value(), val"
    return f"""theorem ESMeta::enumerable_own_properties<X>(
    f: JSArray::Factory<X>, m: OwnMethods<JSArray::Heap<X>>, id: ℕ, mode: EnumerationKind,
): JSArray::enumerable(f, m, id, mode) = {{
    let xs <- m.keys(id);
    Enumeration::collect({xs}, Enumeration::visit(f, m, id, mode))
}}
{{
    Refl()
}}

theorem ESMeta::enumerable_visit<X>(
    f: JSArray::Factory<X>, m: OwnMethods<JSArray::Heap<X>>, id: ℕ, mode: EnumerationKind, k: PropertyKey,
): Enumeration::visit(f, m, id, mode, k) =
    if {test} {{
        let d <- m.lookup(id, k);
        match d {{
            Some(p) => if p.enumerable() == {enumerable} {{
                Enumeration::selected(f, id, mode, k)
            }} else {{
                Eval::pure(SkipKey)
            }},
            None => Eval::pure(SkipKey),
        }}
    }} else {{
        Eval::pure(SkipKey)
    }}
{{
    Refl()
}}

theorem ESMeta::enumerable_selection<X>(
    f: JSArray::Factory<X>, id: ℕ, mode: EnumerationKind, k: PropertyKey,
): Enumeration::selected(f, id, mode, k) =
    match mode {{
        {names} => Eval::pure(EmitValue(k.value())),
        {values} => f.vm.ops.get_object(id, k).map(λ v => EmitValue(v)),
        {entries} => {{
            let val <- f.vm.ops.get_object(id, k);
            let a <- JSArray::from_list(f, [{fields}]);
            match a {{
                Some(n) => Eval::pure(EmitValue(Object(n))),
                None => Eval::pure(UnbuiltEntry),
            }}
        }},
    }}
{{
    match mode {{ _ => Refl(), }}
}}"""


def witness(rule, body, prose):
    fields = read_tree(rule, body, prose)
    if rule.clause == ENUMERABLE:
        return enumerate_tree(**fields)
    api = {OBJECT_KEYS: "keys", OBJECT_ENTRIES: "entries", OBJECT_VALUES: "values"}[rule.clause]
    return f"""theorem ESMeta::object_{api}<X>(f: JSArray::Factory<X>, m: OwnMethods<JSArray::Heap<X>>, arg: Value):
    JSArray::{api}(f, m, arg) = {{
        let id <- f.vm.ops.to_object(arg);
        let out <- JSArray::enumerable(f, m, id, {fields["mode"]});
        match out {{
            Some(vs) => JSArray::from_list(f, vs),
            None => Eval::pure(None),
        }}
    }}
{{
    Refl()
}}"""
