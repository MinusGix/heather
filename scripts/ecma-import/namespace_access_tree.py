"""ESMeta projection of namespace and immutable prototype methods."""
import namespace_schema as ns
import tree_patterns as t
from module_names_tree import contains
from structured import require


O = t.read("O")
P = t.read("P")
D = t.read("Desc")
U = t.node("UndefinedLiteral")
EXPORTS = t.let("exports", t.read("O", "Exports"))
MISSING = t.guard(contains("exports", P, True), t.returns(U))


def type_is(expr, name):
    return t.node("TypeCheckCondition", expr=expr, negation=False, ty=[name])


def symbols(name, *args, split=False):
    give = t.returns(t.op(name, O, P, *args))
    return t.guard(type_is(P, "a Symbol"), t.steps(give) if split else give)


def read():
    binding = t.read("binding", "BindingName")
    namespace = t.guard(t.pair(binding, t.node("EnumLiteral", name="namespace")),
                        t.steps(t.returns(t.op("GetModuleNamespace", t.read("targetModule")))))
    empty = t.guard(t.pair(t.read("targetEnv"), t.node("EnumLiteral", name="empty")),
                    t.node("ThrowStep", name="ReferenceError"))
    get = t.component_call("targetEnv", "GetBindingValue", binding, t.TRUE)
    return t.steps(symbols("! OrdinaryGet", t.read("Receiver"), split=True), EXPORTS, MISSING,
                   t.let("m", t.read("O", "Module")), t.let("binding", t.component_call("m", "ResolveExport", P)),
                   t.assertion(type_is(t.read("binding"), "a Resolved Binding Record")),
                   t.let("targetModule", t.read("binding", "Module")), t.assertion(t.pair(t.read("targetModule"), U, True)),
                   namespace, t.let("targetEnv", t.read("targetModule", "Environment")), empty, t.returns(t.abrupt("?", get)))


def own():
    fields = [[t.field("Value"), t.read("value")]] + [
        [t.field(k), t.bit(k)] for k in ("Writable", "Enumerable", "Configurable")]
    descriptor = t.node("RecordExpression", tname="PropertyDescriptor", fields=fields,
                        form=t.node("SyntaxLiteral", prefix=None))
    return t.steps(symbols("OrdinaryGetOwnProperty"), EXPORTS, MISSING, t.let("value", t.method("?", "O", "Get", P, O)),
                   t.returns(descriptor))


def supplied(slot):
    return t.node("HasFieldCondition", ref=t.variable("Desc"), negation=False, field=[t.field(slot)],
                  form=t.node("Field"), tyOpt=None)


def reject(slot, value):
    return t.guard(t.compound(supplied(slot), "And", t.pair(t.read("Desc", slot), value)), t.returns(t.FALSE))


def define():
    test = t.op("SameValue", t.read("Desc", "Value"), t.read("current", "Value"))
    return t.steps(symbols("! OrdinaryDefineOwnProperty", D), t.let("current", t.method("?", "O", "GetOwnProperty", P)),
                   t.guard(t.pair(t.read("current"), U), t.returns(t.FALSE)), reject("Configurable", t.TRUE),
                   reject("Enumerable", t.FALSE), t.guard(t.pair(t.op("IsAccessorDescriptor", D), t.TRUE), t.returns(t.FALSE)),
                   reject("Writable", t.FALSE), t.guard(supplied("Value"), t.returns(test)), t.returns(t.bit("empty")))


def pattern(c):
    if c == ns.IMMUTABLE:
        same = t.op("SameValue", t.read("V"), t.read("current"))
        return t.steps(t.let("current", t.method("?", "O", "GetPrototypeOf", effects=True)),
                       t.guard(t.pair(same, t.TRUE), t.returns(t.bit("yes"))), t.returns(t.bit("no")))
    if c in (ns.SET_PROTO, ns.SET_IMMUTABLE):
        op = ("!" if c == ns.SET_PROTO else "?") + " SetImmutablePrototype"
        return t.steps(t.returns(t.op(op, O, t.read("V"))))
    if c == ns.GET_PROTO:
        return t.steps(t.returns(t.node("NullLiteral")))
    if c in (ns.PREVENT, ns.EXTENSIBLE, ns.WRITE):
        return t.steps(t.returns(t.bit("result")))
    if c in (ns.HAS, ns.DELETE):
        method = "! OrdinaryHasProperty" if c == ns.HAS else "! OrdinaryDelete"
        return t.steps(symbols(method, split=c == ns.DELETE), EXPORTS,
                       t.guard(contains("exports", P), t.returns(t.bit("yes"))), t.returns(t.bit("no")))
    if c == ns.KEYS:
        return t.steps(EXPORTS, t.let("symbolKeys", t.op("OrdinaryOwnPropertyKeys", O)),
                       t.returns(t.node("ListConcatExpression", exprs=[t.read("exports"), t.read("symbolKeys")])))
    return {ns.READ: read, ns.OWN: own, ns.DEFINE: define}[c]()

def witness(rule, body, prose):
    c = rule.clause
    require(c in ns.ACCESS and not prose, "unexpected namespace method or prose")
    found = t.project(body, pattern(c))
    if c == ns.IMMUTABLE:
        return f"""theorem immutable_request<S>(get: ℕ → Eval<S, Option<ℕ>>, i: ℕ, p: Option<ℕ>):
    Module::set_immutable_prototype(get, i, p) =
        get(i).bind(λ x => if Module::prototype_value(p).same_value(Module::prototype_value(x)) {{
            Eval::pure({found['yes']})
        }} else {{ Eval::pure({found['no']}) }})
{{ Refl() }}"""
    if c == ns.SET_IMMUTABLE:
        return """theorem immutable_set<S>:
    Module::immutable_set_prototype<S> = Module::set_immutable_prototype<S>
{ Refl() }"""
    if c == ns.SET_PROTO:
        return """theorem namespace_parent<S>(i: ℕ, p: Option<ℕ>):
    Module::namespace_set_prototype<S>(i, p) =
        Module::set_immutable_prototype<S>(λ _ => Eval::pure(Module::namespace_prototype), i, p)
{ Refl() }"""
    if c == ns.GET_PROTO:
        return "theorem namespace_null: Module::namespace_prototype = None { Refl() }"
    if c in (ns.PREVENT, ns.EXTENSIBLE):
        name = "prevent_extensions" if c == ns.PREVENT else "extensible"
        return f"theorem test_{name}: Module::namespace_{name} = {found['result']} {{ Refl() }}"
    if c == ns.WRITE:
        return f"""theorem namespace_write(k: PropertyKey, value, receiver: Value):
    Module::namespace_set(k, value, receiver) = {found['result']}
{{ Refl() }}"""
    if c in (ns.HAS, ns.DELETE):
        name = "has" if c == ns.HAS else "delete"
        op = "" if c == ns.HAS else "! "
        return f"""theorem namespace_{name}(r: Module::NamespaceRef, p: JSString, sym: ℕ):
    r.{name}(StringKey(p)) = (if r.obj.exports.any(λ x => x == p) {{ {found['yes']} }} else {{ {found['no']} }})
        ∧ r.{name}(SymbolKey(sym)) = ({op}r.symbol_own(sym).is_some())
{{ ⟨Refl(), Refl()⟩ }}"""
    if c == ns.KEYS:
        return """theorem namespace_concat(r: Module::NamespaceRef):
    r.keys() = r.obj.exports.map(λ k => StringKey(k)) ++ KeyHistory::arrange([SymbolKey(r.tag_symbol)])
{ Refl() }"""
    if c == ns.READ:
        return """theorem namespace_read<A>(r: Module::NamespaceRef, net: Module::Network, envs: Module::Table<A>,
    h: Module::NamespaceHeap, k: JSString, receiver: Value, sym: ℕ):
    r.get(net, envs, h, SymbolKey(sym), receiver) = AccessOk(r.symbol_value(sym), h)
    ∧ r.get(net, envs, h, StringKey(k), receiver) = (if ! r.obj.exports.any(λ x => x == k) {
        AccessOk(Undefined, h)
    } else {
        match Module::resolve_loaded(net.graph, net.ids, Module::Query::mk(r.obj.owner, k)) {
            ResolvedExport(Success(binding), _) => Module::namespace_binding(net, envs, h, binding),
            _ => AccessInvalid(NoBinding),
        }
    })
{ ⟨Refl(), Refl()⟩ }

theorem namespace_lookup_paths<A>(net: Module::Network, envs: Module::Table<A>, h: Module::NamespaceHeap,
    id: ℕ, key: JSString):
    Module::namespace_binding(net, envs, h, Module::Resolved::mk(id, NamespaceName)) =
        (match Module::get_module_namespace(net, id, h) {
            Ok((i, t)) => AccessOk(Object(i), t),
            Err(e) => AccessInvalid(NamespaceIssue(e)),
        })
    ∧ Module::namespace_binding(net, envs, h, Module::Resolved::mk(id, DirectName(key))) =
        match envs(id) {
            None => AccessThrow(ReferenceError, h),
            Some(env) => match Module::get_binding_value(envs, 1, env, key, true) {
                Outside => AccessInvalid(InvalidEnvironment),
                SuspendedRead => AccessInvalid(ReadLimit),
                Answer(Err(e)) => AccessThrow(e, h),
                Answer(Ok(v)) => AccessOk(v, h),
            },
        }
{ ⟨Refl(), Refl()⟩ }"""
    if c == ns.OWN:
        flags = ", ".join(found[k] for k in ("Writable", "Enumerable", "Configurable"))
        return f"""theorem namespace_own<A>(r: Module::NamespaceRef, net: Module::Network, envs: Module::Table<A>,
    h: Module::NamespaceHeap, k: JSString, sym: ℕ):
    r.own(net, envs, h, SymbolKey(sym)) = AccessOk(r.symbol_own(sym), h)
    ∧ r.own(net, envs, h, StringKey(k)) = (if ! r.obj.exports.any(λ x => x == k) {{
        AccessOk(None, h)
    }} else {{
        r.get(net, envs, h, StringKey(k), Object(r.id)).map(λ x => Some(DataProperty(x, {flags})))
    }})
{{ ⟨Refl(), Refl()⟩ }}"""
    return f"""theorem namespace_define<A>(r: Module::NamespaceRef, net: Module::Network, envs: Module::Table<A>,
    h: Module::NamespaceHeap, k: JSString, sym: ℕ, d: PropertyDescriptor):
    r.define(net, envs, h, SymbolKey(sym), d) = AccessOk(r.symbol_define(sym, d), h)
    ∧ r.define(net, envs, h, StringKey(k), d) = r.own(net, envs, h, StringKey(k)).map(Module::namespace_edit(d))
{{ ⟨Refl(), Refl()⟩ }}

theorem namespace_restrict(d: PropertyDescriptor, x: Value):
    Module::namespace_edit(d, Some(DataProperty(x, true, true, false))) =
        if d.configurable.is_some() && d.configurable.unwrap_or(false) {{ false }}
        else if d.enumerable.is_some() && ! d.enumerable.unwrap_or(false) {{ false }}
        else if d.is_accessor() {{ false }}
        else if d.writable().is_some() && ! d.writable().unwrap_or(false) {{ false }}
        else {{ match d.value() {{ Some(v) => v.same_value(x), None => {found['empty']}, }} }}
{{ Refl() }}"""
