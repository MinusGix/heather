"""Rebuild CreateListFromArrayLike equations from the independent ESMeta tree."""
from structured import require
from tree_patterns import (Choice, assign, binary, compound, guard, let, node, op, pair,
                           predicate, project, read, ref, returns, steps, throw)


def domain(label):
    return Choice(label, tuple((node("EnumLiteral", name=t), t) for t in ("all", "property-key")))


def pattern():
    kind = "validElementTypes"
    absent = predicate(read(kind), "Present", True)
    obj = node("TypeCheckCondition", expr=read("obj"), negation=True, ty=["an Object"])
    empty = node("ListExpression", form=node("EmptyList", isNewUsed=True, typeDesc=None))
    cond = node("While", cond=binary(read("index"), "LessThan", read("len")))
    num = node("ConversionExpression", op=node("ToNumber"), expr=read("index"), form=node("SyntaxLiteral"))
    bad = node("TypeCheckCondition", expr=read("next"), negation=True, ty=["a Symbol or a String"])
    checked = compound(pair(read(kind), domain("checked")), "And", bad)
    inc = node("BinaryExpression", left=read("index"), op=node("Add"), right=node("DecimalMathValueLiteral", n=1))
    body = steps(let("indexName", op("! ToString", num)),
                 let("next", op("? Get", read("obj"), read("indexName"))),
                 guard(checked, throw("element_error")),
                 node("AppendStep", elem=read("next"), ref=ref("list")), assign("index", inc))
    return steps(guard(absent, assign(kind, domain("default"))), guard(obj, throw("object_error")),
                 let("len", op("? LengthOfArrayLike", read("obj"))),
                 let("list", empty), let("index", node("DecimalMathValueLiteral", n=0)),
                 node("RepeatStep", cond=cond, body=body), returns(read("list")))


def witness(body, prose):
    require(not prose, "unexpected unparsed list step")
    data = project(body, pattern())
    default = "EveryValue" if data["default"] == "all" else "PropertyKeys"

    def result(kind):
        call = "ArrayLike::collect(vm, symbol, d, policy, x, "
        if data["checked"] != kind:
            return call + "λ v => Some(v))"
        return call + "ArrayLike::as_key).map(λ ks => ks.map(PropertyKey::value))"

    return f"""theorem ESMeta::read_list_item<S, A>(
    vm: Calls<S>, symbol: ℕ, d: DecimalFormat, obj: ℕ, check: Value → Option<A>, i: ℕ,
): ArrayLike::item(vm, symbol, d, obj, check, i) = {{
    let key <- vm.to_string(symbol, DecimalKey::extend(d), Number(JSArray::num(i)));
    let v <- vm.ops.get_object(obj, StringKey(key));
    match check(v) {{
        None => vm.ops.error({data["element_error"]}),
        Some(x) => Eval::pure(x),
    }}
}}
{{
    Refl()
}}

theorem ESMeta::list_while<S, A>(
    vm: Calls<S>, symbol: ℕ, d: DecimalFormat, obj: ℕ, check: Value → Option<A>, left, i: ℕ,
): Eval::tabulate(ArrayLike::item(vm, symbol, d, obj, check), left, i) =
    match left {{
        Zero => Eval::pure([]),
        Succ(n) => {{
            let v <- ArrayLike::item(vm, symbol, d, obj, check, i);
            let rest <- Eval::tabulate(ArrayLike::item(vm, symbol, d, obj, check), n, Succ(i));
            Eval::pure([v, ..rest])
        }},
    }}
{{
    match left {{ _ => Refl(), }}
}}

theorem ESMeta::capture_length<S, A>(
    vm: Calls<S>, symbol: ℕ, d: DecimalFormat, policy: NumericText::Policy, x: Value, check: Value → Option<A>,
): ArrayLike::collect(vm, symbol, d, policy, x, check) =
    match x {{
        Object(obj) => {{
            let size <- vm.length_of_array_like(symbol, policy, obj);
            Eval::tabulate(ArrayLike::item(vm, symbol, d, obj, check), size.value, 0)
        }},
        _ => vm.ops.error({data["object_error"]}),
    }}
{{
    Refl()
}}

theorem ESMeta::list_domain<S>(
    vm: Calls<S>, symbol: ℕ, d: DecimalFormat, policy: NumericText::Policy, x: Value, tag: Option<ListDomain>,
): vm.list_from_array_like(symbol, d, policy, x, tag) =
    match tag.unwrap_or({default}) {{
        PropertyKeys => {result("property-key")},
        EveryValue => {result("all")},
    }}
{{
    Refl()
}}"""
