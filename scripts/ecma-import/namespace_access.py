"""Check receivers, symbol dispatch, live environment reads and descriptor tests."""
from dataclasses import dataclass, field
import re

import namespace_schema as ns
from references import Reader

NORMAL = {
    ns.SET_PROTO: ("SetImmutablePrototype", "module_prototype.hthr / Module::null_prototype"),
    ns.HAS: ("OrdinaryHasProperty", "module_symbols.hthr / Module::symbol_has"),
    ns.READ: ("OrdinaryGet", "module_symbols.hthr / Module::symbol_get"),
    ns.DEFINE: ("OrdinaryDefineOwnProperty", "module_symbols.hthr / Module::symbol_define"),
    ns.DELETE: ("OrdinaryDelete", "module_symbols.hthr / Module::symbol_delete"),
}


@dataclass
class Plan:
    before: dict = field(default_factory=dict)
    flags: tuple = ()


def bit(r, prefix="Return "):
    flag, = r.match(re.escape(prefix) + r"\*(true|false)\*\.")
    return flag


def symbol(r, key, obj, name, *args, split=False, marker="! "):
    prefix = f"If {key} is a Symbol, "
    if split:
        r.expect(prefix + "then")
        prefix = "Return "
    else:
        prefix += "return "
    r.expect(f"{prefix}{marker}{name}({', '.join((obj, key, *args))}).", int(split))


def read(rule):
    r, p = Reader(rule), Plan()
    n = r.names
    c = rule.clause
    obj = rule.receiver
    key = n.get("_P_")
    if c == ns.IMMUTABLE:
        current = r.method(n["_O_"], "[[GetPrototypeOf]]", (), 0, bind=True)
        p.before[r.index + 1] = {current: "Object|Null"}
        p.flags = bit(r, f"If SameValue({n['_V_']}, {current}) is *true*, return "), bit(r)
    elif c in (ns.SET_IMMUTABLE, ns.SET_PROTO):
        marker = "!" if c == ns.SET_PROTO else "?"
        r.expect(f"Return {marker} SetImmutablePrototype({obj}, {n['_V_']}).")
    elif c == ns.GET_PROTO:
        r.expect("Return *null*.")
    elif c in (ns.EXTENSIBLE, ns.PREVENT, ns.WRITE):
        p.flags = bit(r),
    elif c in (ns.HAS, ns.DELETE):
        symbol(r, key, obj, "OrdinaryHasProperty" if c == ns.HAS else "OrdinaryDelete", split=c == ns.DELETE)
        exports = r.bind(f"{obj}.[[Exports]]")
        p.flags = bit(r, f"If {exports} contains {key}, return "), bit(r)
    elif c == ns.KEYS:
        exports = r.bind(f"{obj}.[[Exports]]")
        symbols = r.bind(f"OrdinaryOwnPropertyKeys({obj})")
        r.expect(f"Return the list-concatenation of {exports} and {symbols}.")
    elif c == ns.READ:
        symbol(r, key, obj, "OrdinaryGet", n["_Receiver_"], split=True)
        exports = r.bind(f"{obj}.[[Exports]]")
        r.expect(f"If {exports} does not contain {key}, return *undefined*.")
        module = r.bind(f"{obj}.[[Module]]")
        binding = r.bind(f"{module}.ResolveExport({key})")
        p.before[r.index] = {module: "Module", key: "String"}
        r.expect(f"Assert: {binding} is a ResolvedBinding Record.")
        target = r.bind(f"{binding}.[[Module]]")
        r.expect(f"Assert: {target} is not *undefined*.")
        r.expect(f"If {binding}.[[BindingName]] is ~namespace~, then")
        r.expect(f"Return GetModuleNamespace({target}).", 1)
        p.before[r.index] = {target: "Module"}
        env = r.bind(f"{target}.[[Environment]]")
        r.expect(f"If {env} is ~empty~, throw a *ReferenceError* exception.")
        r.expect(f"Return ? {env}.GetBindingValue({binding}.[[BindingName]], *true*).")
        p.before[r.index] = {env: "ModuleEnvironment", binding: "StringBinding"}
    elif c == ns.OWN:
        symbol(r, key, obj, "OrdinaryGetOwnProperty", marker="")
        exports = r.bind(f"{obj}.[[Exports]]")
        r.expect(f"If {exports} does not contain {key}, return *undefined*.")
        value = r.bind(f"? {obj}.[[Get]]({key}, {obj})")
        p.before[r.index] = {key: "String"}
        flags = ", ".join(re.escape(f"[[{k}]]: ") + r"\*(true|false)\*"
                          for k in ("Writable", "Enumerable", "Configurable"))
        p.flags = r.match(re.escape("Return PropertyDescriptor { [[Value]]: " + value + ", ") + flags + r" \}\.")
    elif c == ns.DEFINE:
        desc = n["_Desc_"]
        symbol(r, key, obj, "OrdinaryDefineOwnProperty", desc)
        old = r.bind(f"? {obj}.[[GetOwnProperty]]({key})")
        p.before[r.index] = {key: "String"}
        r.expect(f"If {old} is *undefined*, return *false*.")
        for slot, flag in (("Configurable", "true"), ("Enumerable", "false"), ("Writable", "false")):
            if slot == "Writable":
                r.expect(f"If IsAccessorDescriptor({desc}) is *true*, return *false*.")
            article = "an" if slot == "Enumerable" else "a"
            r.expect(f"If {desc} has {article} [[{slot}]] field and {desc}.[[{slot}]] is *{flag}*, return *false*.")
        r.expect(f"If {desc} has a [[Value]] field, return SameValue({desc}.[[Value]], {old}.[[Value]]).")
        p.before[r.index] = {old: "Descriptor"}
        p.flags = bit(r),
    else:
        raise ValueError(f"unexpected namespace method {rule.label}")
    r.finish()
    return p

def emit(rule):
    c = rule.clause
    p = read(rule)
    if c == ns.IMMUTABLE:
        yes, no = p.flags
        return f"""fn Module::set_immutable_prototype<S>(get: ℕ → Eval<S, Option<ℕ>>, id: ℕ, proto: Option<ℕ>) → Eval<S, Bool> {{
    let old <- get(id);
    if Module::prototype_value(proto).same_value(Module::prototype_value(old)) {{
        Eval::pure({yes})
    }} else {{
        Eval::pure({no})
    }}
}}"""
    if c == ns.SET_IMMUTABLE:
        return """fn Module::immutable_set_prototype<S>(get: ℕ → Eval<S, Option<ℕ>>, id: ℕ, proto: Option<ℕ>) → Eval<S, Bool> {
    Module::set_immutable_prototype(get, id, proto)
}"""
    if c == ns.GET_PROTO:
        return "fn Module::namespace_prototype → Option<ℕ> { None }"
    if c == ns.SET_PROTO:
        return """fn Module::namespace_set_prototype<S>(id: ℕ, proto: Option<ℕ>) → Eval<S, Bool> {
    Module::set_immutable_prototype(λ _ => Eval::pure(Module::namespace_prototype), id, proto)
}"""
    if c in (ns.EXTENSIBLE, ns.PREVENT, ns.WRITE):
        name = {ns.EXTENSIBLE: "extensible", ns.PREVENT: "prevent_extensions",
                ns.WRITE: "set(key: PropertyKey, value, receiver: Value)"}[c]
        return f"fn Module::namespace_{name} → Bool {{ {p.flags[0]} }}"
    if c in (ns.HAS, ns.DELETE):
        yes, no = p.flags
        name = "has" if c == ns.HAS else "delete"
        test = ("! " if c == ns.DELETE else "") + "v.symbol_own(sym).is_some()"
        return f"""fn Module::NamespaceRef::{name}(v: Module::NamespaceRef, key: PropertyKey) → Bool {{
    match key {{
        SymbolKey(sym) => {test},
        StringKey(x) => if v.obj.exports.any(λ k => k == x) {{ {yes} }} else {{ {no} }},
    }}
}}"""
    if c == ns.KEYS:
        return """fn Module::NamespaceRef::keys(v: Module::NamespaceRef) → List<PropertyKey> {
    let symbols := KeyHistory::arrange([SymbolKey(v.tag_symbol)]);
    v.obj.exports.map(λ k => StringKey(k)) ++ symbols
}"""
    if c == ns.READ:
        return """fn Module::namespace_binding<A>(
    net: Module::Network,
    envs: Module::Table<A>,
    h: Module::NamespaceHeap,
    binding: Module::Resolved,
) → Module::Access<Value> {
    let target := binding.module_id;
    match binding.binding {
        NamespaceName => match Module::get_module_namespace(net, target, h) {
            Ok((i, t)) => AccessOk(Object(i), t),
            Err(e) => AccessInvalid(NamespaceIssue(e)),
        },
        DirectName(key) => match envs(target) {
            None => AccessThrow(ReferenceError, h),
            Some(env) => match Module::get_binding_value(envs, 1, env, key, true) {
                Outside => AccessInvalid(InvalidEnvironment),
                SuspendedRead => AccessInvalid(ReadLimit),
                Answer(Err(error)) => AccessThrow(error, h),
                Answer(Ok(value)) => AccessOk(value, h),
            },
        },
    }
}

fn Module::NamespaceRef::get<A>(
    v: Module::NamespaceRef,
    net: Module::Network,
    envs: Module::Table<A>,
    h: Module::NamespaceHeap,
    key: PropertyKey,
    receiver: Value,
) → Module::Access<Value> {
    match key {
        SymbolKey(sym) => AccessOk(v.symbol_value(sym), h),
        StringKey(x) => {
            if ! v.obj.exports.any(λ k => k == x) {
                AccessOk(Undefined, h)
            } else {
                let q := Module::Query::mk(v.obj.owner, x);
                match Module::resolve_loaded(net.graph, net.ids, q) {
                    ResolvedExport(Success(binding), _) => Module::namespace_binding(net, envs, h, binding),
                    _ => AccessInvalid(NoBinding),
                }
            }
        },
    }
}"""
    if c == ns.OWN:
        return f"""fn Module::NamespaceRef::own<A>(
    v: Module::NamespaceRef,
    net: Module::Network,
    envs: Module::Table<A>,
    h: Module::NamespaceHeap,
    key: PropertyKey,
) → Module::Access<Option<OwnProperty>> {{
    match key {{
        SymbolKey(sym) => AccessOk(v.symbol_own(sym), h),
        StringKey(x) => {{
            if ! v.obj.exports.any(λ k => k == x) {{
                AccessOk(None, h)
            }} else {{
                v.get(net, envs, h, key, Object(v.id)).map(
                    λ value => Some(DataProperty(value, {", ".join(p.flags)})),
                )
            }}
        }},
    }}
}}"""
    if c == ns.DEFINE:
        return f"""fn Module::namespace_edit(d: PropertyDescriptor, current: Option<OwnProperty>) → Bool {{
    match current {{
        Some(DataProperty(old, _, _, _)) => {{
            if d.configurable.is_some() && d.configurable.unwrap_or(false) {{
                false
            }} else if d.enumerable.is_some() && ! d.enumerable.unwrap_or(false) {{
                false
            }} else if d.is_accessor() {{
                false
            }} else if d.writable().is_some() && ! d.writable().unwrap_or(false) {{
                false
            }} else {{
                match d.value() {{
                    Some(value) => value.same_value(old),
                    None => {p.flags[0]},
                }}
            }}
        }},
        _ => false,
    }}
}}

fn Module::NamespaceRef::define<A>(
    v: Module::NamespaceRef,
    net: Module::Network,
    envs: Module::Table<A>,
    h: Module::NamespaceHeap,
    key: PropertyKey,
    d: PropertyDescriptor,
) → Module::Access<Bool> {{
    match key {{
        SymbolKey(sym) => AccessOk(v.symbol_define(sym, d), h),
        StringKey(_) => v.own(net, envs, h, key).map(Module::namespace_edit(d)),
    }}
}}"""
    raise ValueError(f"unexpected namespace operation {rule.label}")
