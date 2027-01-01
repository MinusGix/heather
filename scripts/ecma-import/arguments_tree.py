"""An independent reading of ESMeta's two arguments object trees.

Match both loops including the placement of the append, the two guards
and the actual value passed to each writer. The formal list assertion is
one unparsed sentence. Retain its text and position separately.
"""
import arguments_schema as schema
from block_tree import sdo
from closure_tree import assign, op
from declarative_tree import boolean, branch, field, ref, returned, var
from structured import block, require, unwrap, variable


def intrinsic(base, *props):
    return {"IntrinsicExpression": {"intr": {"Intrinsic": {"base": base, "props": list(props)}}}}


def names(*fields):
    entries = [{"FieldLiteral": {"name": k}} for k in fields]
    return {"ListExpression": {"form": {"LiteralSyntax": {"entries": entries}}}}


def number(v):
    return {"ConversionExpression": {"op": {"ToNumber": {}}, "expr": ref(v), "form": {"SyntaxLiteral": {}}}}


def integer(n):
    return {"DecimalMathValueLiteral": {"n": n}}


def normal(expr):
    return {"ReturnIfAbruptExpression": {"expr": expr, "check": False}}


def perform(node):
    marked = unwrap(unwrap(node, "PerformStep")["expr"], "ReturnIfAbruptExpression")
    require(marked["check"] is False, "expected ! on property definition")
    return marked["expr"]


def comparison(v, relation, rhs):
    return {"BinaryCondition": {"left": ref(v), "op": {relation: {}}, "right": rhs}}


def loop(node, condition):
    data = unwrap(node, "RepeatStep")
    require(data["cond"] == {"While": {"cond": condition}}, "wrong loop direction or bound")
    return block(data["body"])


def set_counter(step, lhs, rhs, operation):
    change = {"BinaryExpression": {"left": ref(rhs), "op": {operation: {}}, "right": integer(1)}}
    require(unwrap(step, "SetStep") == {"ref": lhs, "expr": change}, "wrong arguments index update")


def count(v):
    return {"NumberOfExpression": {"name": "elements", "pre": None, "expr": ref(v), "exclude": None}}


def at(seq, i):
    return ref({"IndexLookup": {"base": seq, "index": ref(i)}})


def flags(expr, prefix, *, data):
    fields = unwrap(expr, "RecordExpression")
    require(fields["tname"] == "PropertyDescriptor" and fields["form"] == {"SyntaxLiteral": {"prefix": None}},
            "expected a property descriptor")
    pairs = [(unwrap(k, "FieldLiteral")["name"], v) for k, v in fields["fields"]]
    attrs = (["Writable"] if data else []) + ["Enumerable", "Configurable"]
    require(pairs[:len(prefix)] == prefix and [k for k, _ in pairs[len(prefix):]] == attrs,
            "wrong descriptor values or attributes")
    return ", ".join(boolean(v) for k, v in pairs[len(prefix):])


def public(step, obj, key, value):
    expr = perform(step)
    if isinstance(key, str):
        key = {"StringLiteral": {"s": key, "form": {"SyntaxLiteral": {}}}}
    record = unwrap(expr, "InvokeAbstractOperationExpression")["args"][-1]
    require(expr == op("DefinePropertyOrThrow", ref(obj), key, record), "wrong public property definition")
    if value is None:
        poison = intrinsic("ThrowTypeError")
        return flags(record, [("Get", poison), ("Set", poison)], data=False)
    return flags(record, [("Value", value)], data=True)


def reverse(steps, let, i, length, ns, total, table, env, key):
    remember, last, descend = steps
    visited = let(remember, {"ListExpression": {"form": {"EmptyList": {"isNewUsed": True, "typeDesc": None}}}})
    set_counter(last, i, total, "Sub")
    choose, guard, previous = loop(descend, comparison(i, "GreaterThanEqual", integer(0)))
    name = let(choose, at(ns, i))
    unique = {"ContainsCondition": {"list": ref(visited), "negation": True, "target": {"Expr": {"expr": ref(name)}}}}
    yes, _ = branch(guard, unique)
    append, supplied = block(yes)
    require(unwrap(append, "AppendStep") == {"elem": ref(name), "ref": visited}, "wrong visited name")
    yes, _ = branch(supplied, comparison(i, "LessThan", ref(length)))
    read, write, define = block(yes)
    get = let(read, op("MakeArgGetter", ref(name), ref(env)))
    put = let(write, op("MakeArgSetter", ref(name), ref(env)))
    call = unwrap(perform(define), "InvokeMethodExpression")
    require(call["access"] == field(table, "DefineOwnProperty") and call["tag"] == {"None": {}},
            "expected the private map definition")
    index, record = call["args"]
    require(index == key, "wrong index on the private map")
    set_counter(previous, i, i, "Sub")
    return flags(record, [("Set", ref(put)), ("Get", ref(get))], data=False)


def witness(rule, body, prose):
    mapped = rule.clause == schema.MAPPED
    steps = block(body)
    args = [var(name[1:-1]) for name, _ in rule.parameters]
    bound = set(map(variable, args))

    def let(step, init):
        node = unwrap(step, "LetStep")
        key = variable(node["variable"])
        require(key not in bound and node["expr"] == init, "wrong arguments binding")
        bound.add(key)
        return node["variable"]

    proto = intrinsic("Object", "prototype")
    if mapped:
        func, formals, values, env = args
        assertion, size, basic, *methods = steps[:8]
        text = rule.steps[0].removeprefix("1. Assert: ").removesuffix(".")
        require(prose == [text] and unwrap(assertion, "AssertStep")["cond"] == {
            "ExpressionCondition": {"expr": {"YetExpression": {"str": text, "block": None}}}},
            "missing or changed simple parameter assertion")
        length = let(size, count(values))
        obj = let(basic, op("MakeBasicObject", names("Prototype", "Extensible", "ParameterMap")))
        for step, (method, suffix) in zip(methods, schema.METHODS.items(), strict=True):
            require(unwrap(step, "SetAsStep") == {"ref": field(obj, method), "verb": "specified",
                                                  "id": "sec-arguments-exotic-objects-" + suffix},
                    "wrong exotic method installation")
        assign(steps[8], obj, "Prototype", proto)
        table = let(steps[9], op("OrdinaryObjectCreate", {"NullLiteral": {}}))
        assign(steps[10], obj, "ParameterMap", ref(table))
        ns = let(steps[11], sdo(ref(formals), "BoundNames", article=True))
        total = let(steps[12], count(ns))
        start, ascend, header = steps[13:16]
    else:
        require(not prose and len(steps) == 9, "changed unmapped allocation")
        values, = args
        length = let(steps[0], count(values))
        obj = let(steps[1], op("OrdinaryObjectCreate", proto, names("ParameterMap")))
        assign(steps[2], obj, "ParameterMap", {"UndefinedLiteral": {}})
        header, start, ascend = steps[3:6]
    i = let(start, integer(0))
    read, write, advance = loop(ascend, comparison(i, "LessThan", ref(length)))
    v = let(read, at(values, i))
    key = normal(op("ToString", number(i)))
    require(perform(write) == op("CreateDataPropertyOrThrow", ref(obj), key, ref(v)), "wrong argument value or key")
    set_counter(advance, i, i, "Add")
    link = reverse(steps[16:-3], let, i, length, ns, total, table, env, key) if mapped else None
    iterator, callee, result = steps[-3:]
    require(returned(result) == ref(obj), "expected the arguments object itself")
    return equation(public(header, obj, "length", number(length)),
                    public(iterator, obj, {"SymbolLiteral": {"sym": "iterator"}}, intrinsic("Array", "prototype", "values")),
                    public(callee, obj, "callee", ref(func) if mapped else None), link)


def equation(length, iterator, callee, link):
    prefix = f"""        let size := Closure::Property::mk(JSArray::length, DataProperty(Number(JSArray::num(xs.len())), {length}));
        let iterator := Closure::Property::mk(SymbolKey(c.iterator), DataProperty(Object(c.values), {iterator}));"""
    if not link:
        return f"""namespace Arguments {{
    theorem esmeta_elements(c: Intrinsics, v: Value, xs: List<Value>, i: ℕ):
        elements(c.digits, [], i) = []
        ∧ elements(c.digits, [v, ..xs], i) =
        [Closure::Property::mk(JSArray::key_at(c.digits, i), DataProperty(v, true, true, true)),
            ..elements(c.digits, xs, Succ(i))]
    {{
        ⟨Refl(), Refl()⟩
    }}

    theorem esmeta_unmapped(c: Intrinsics, fresh: ℕ, xs: List<Value>):
        unmapped(c, fresh, xs) = {{
{prefix}
            let last := Closure::Property::mk(callee, AccessorProperty(Some(c.throw_type_error), Some(c.throw_type_error), {callee}));
            let obj := CreationHeap::ready(Some(c.parent), [parameter_slot]).set(parameter_slot, Data(Undefined));
            Product::mk(fresh, obj, None, [size, ..elements(c.digits, xs, 0)] ++ [iterator, last], Succ(fresh))
        }}
    {{
        Refl()
    }}
}}"""
    return f"""namespace Arguments {{
    theorem esmeta_scan(c: Intrinsics, env, n, first, i: ℕ, name: JSString, ns: List<JSString>):
        scan(c, env, n, first, [], i) = Scan::mk([], [], first)
            ∧ scan(c, env, n, first, [name, ..ns], i) = {{
                let t := scan(c, env, n, first, ns, Succ(i));
                if Lexical::includes(t.seen, name) {{
                    t
                }} else {{
                    let newer := t.seen ++ [name];
                    if i < n {{
                        let g := Arg::anonymous(c.functions, Arg::Getter::mk(name, env), 0);
                        let p := Arg::anonymous(c.functions, Arg::Setter::mk(name, env), 1);
                        let cell := Link::mk(i, JSArray::key_at(c.digits, i), t.next, g, p, {link});
                        Scan::mk(newer, [cell, ..t.links], t.next + 2)
                    }} else {{ Scan::mk(newer, t.links, t.next) }}
                }}
            }}
    {{
        ⟨Refl(), Refl()⟩
    }}

    theorem esmeta_mapped(c: Intrinsics, fresh, func, env: ℕ, ps: Names::FormalParameters, xs: List<Value>, ok: Simple(ps)):
        mapped(c, fresh, func, env, ps, xs, ok) = {{
{prefix}
            let last := Closure::Property::mk(callee, DataProperty(Object(func), {callee}));
            let id := Succ(fresh);
            let rows := scan(c, env, xs.len(), Succ(id), Names::formals(ps), 0);
            let map := ParameterMap::mk(id, CreationHeap::ready(None, []), rows.links);
            let obj := CreationHeap::ready(Some(c.parent), [parameter_slot]).set(parameter_slot, Data(Object(id)));
            Product::mk(fresh, obj, Some(map), elements(c.digits, xs, 0) ++ [size, iterator, last], rows.next)
        }}
    {{
        Refl()
    }}
}}"""
