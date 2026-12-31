"""Independent equations for ESMeta's creation tree and owner search.

The active-context search has three opaque steps. Check their exact
positions, including the name used by the structured final return.
The slot layout is a reference to a table outside the operation tree.
"""
from block_tree import sdo
from declarative_tree import boolean, field, ref, returned, var
from structured import block, require, unwrap, variable


def active(rule, body, prose):
    first, bind, miss, result = block(body)
    lines = [line[3:] for line in rule.steps[:3]]
    require(prose == lines, "expected three context search fragments")
    for step, text in zip((first, bind, miss), lines, strict=True):
        expr = unwrap(unwrap(step, "YetStep")["expr"], "YetExpression")
        require(expr == {"str": text, "block": None}, "changed context search prose")
    name = lines[1].split()[1]
    component = {"base": var(name[1:-1]), "name": "ScriptOrModule",
                 "kind": {"Component": {"hasPostfix": False}}, "form": {"Apo": {"desc": None}}}
    require(returned(result) == ref({"Access": component}), "wrong context component or return variable")
    return """theorem esmeta_active(stack: List<Option<Closure::Owner>>, x: Closure::Owner):
    Closure::active([]) = None
    ∧ Closure::active([None, ..stack]) = Closure::active(stack)
    ∧ Closure::active([Some(x), ..stack]) = Some(x)
{
    ⟨Refl(), Refl(), Refl()⟩
}"""


def op(name, *args):
    return {"InvokeAbstractOperationExpression": {"name": name, "args": list(args), "tag": {"None": {}}}}


def read(step, obj, key):
    data = unwrap(step, "SetStep")
    require(data["ref"] == field(obj, key), f"expected assignment to the new function's {key}")
    return data["expr"]


def assign(step, obj, key, expr):
    require(read(step, obj, key) == expr, f"wrong value in {key}")


def choice(step, test):
    node = unwrap(step, "IfStep")
    guard = unwrap(node["cond"], "IsAreCondition")
    require(guard["left"] == [test] and guard["negation"] is False, "wrong ThisMode test")
    value, = guard["right"]
    return value, node["thenStep"], node["elseStep"]


def mode(step, obj):
    name = unwrap(read(step, obj, "ThisMode"), "EnumLiteral")["name"]
    values = {"global": "GlobalThis", "lexical": "LexicalThis", "strict": "StrictThis"}
    require(name in values, "unexpected ThisMode")
    return values[name]


def create(rule, body, prose):
    require(not prose, "expected a fully structured OrdinaryFunctionCreate")
    names = [p[1:-1] for p, _ in rule.parameters]
    bound = set(names)
    proto, text, params, code, kind, env, private = (ref(var(name)) for name in names)

    def let(step, expected):
        node = unwrap(step, "LetStep")
        name = variable(node["variable"])
        require(name not in bound and node["expr"] == expected, "wrong function creation initializer")
        bound.add(name)
        return node["variable"]

    (table, new, call, source, formal, ecma, test, save, branches, cls, close, capture, owner,
     realm, home, fields, methods, init, count, length, result) = block(body)
    keys = let(table, {"XRefExpression": {"kind": {"InternalSlots": {}},
                                         "id": "table-internal-slots-of-ecmascript-function-objects"}})
    f = let(new, op("OrdinaryObjectCreate", proto, ref(keys)))
    assign(call, f, "Call", {"XRefExpression": {"kind": {"Definition": {}},
                                              "id": "sec-ecmascript-function-objects-call-thisargument-argumentslist"}})
    assign(source, f, "SourceText", text)
    assign(formal, f, "FormalParameters", params)
    assign(ecma, f, "ECMAScriptCode", code)
    strict = let(test, op("IsStrict", code))
    assign(save, f, "Strict", ref(strict))
    guard, first, other = choice(branches, kind)
    tag = unwrap(guard, "EnumLiteral")["name"]
    require(tag in ("lexical-this", "non-lexical-this"), "unknown this mode flag")
    flag, second, third = choice(other, ref(strict))
    arms = [mode(node, f) for node in (first, second, third)]
    is_class = boolean(read(cls, f, "IsClassConstructor"))
    assign(close, f, "Environment", env)
    assign(capture, f, "PrivateEnvironment", private)
    assign(owner, f, "ScriptOrModule", op("GetActiveScriptOrModule"))
    assign(realm, f, "Realm", ref({"CurrentRealmRecord": {}}))
    assign(home, f, "HomeObject", {"UndefinedLiteral": {}})
    empty = {"ListExpression": {"form": {"EmptyList": {"isNewUsed": True, "typeDesc": None}}}}
    assign(fields, f, "Fields", empty)
    assign(methods, f, "PrivateMethods", empty)
    assign(init, f, "ClassFieldInitializerName", {"EnumLiteral": {"name": "empty"}})
    n = let(count, sdo(params, "ExpectedArgumentCount", article=True))
    require(unwrap(length, "PerformStep")["expr"] == op("SetFunctionLength", ref(f), ref(n)),
            "wrong target or argument count for length")
    require(returned(result) == ref(f), "expected the fresh function as the result")
    return equation(tag, boolean(flag), arms, is_class)


def equation(tag, flag, arms, is_class):
    this = "q.lexical" if tag == "lexical-this" else "! q.lexical"
    test = "strict" if flag == "true" else "! strict"
    first, second, third = arms
    return f"""namespace Closure {{
    fn from_tree(rt: Runtime, q: Request) → Product {{
        let strict := Strict::is_strict(q.body.code);
        let mode: Mode := if {this} {{ {first} }} else {{ if {test} {{ {second} }} else {{ {third} }} }};
        let data := Slots::mk(q.environment, q.private_env, q.params, q.body, None, rt.realm,
            active(rt.stack), mode, strict, None, q.source, [], [], None, {is_class});
        let count := Parameters::profile(q.params.form).count;
        Product::mk(CreationHeap::ready(Some(q.proto), layout), ECMAScriptCall, None, data, [
            Property::mk(FunctionInfo::length_key, DataProperty(Number(FunctionInfo::as_number(Arity(count))), false, false, true)),
        ])
    }}

    theorem esmeta_creation(rt: Runtime, q: Request): create(rt, q) = from_tree(rt, q) {{ Refl() }}
}}"""
