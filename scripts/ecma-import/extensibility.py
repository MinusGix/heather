"""Lower [[IsExtensible]] and its callers, preserving trap and target order."""
from private_ops import refusal
from references import Reader, bit
from source import ORDINARY_EXT, PROXY_EXT


def proxy(r, obj):
    r.expect(f"Perform ? ValidateNonRevokedProxy({obj}).")
    target = r.bind(f"{obj}.[[ProxyTarget]]")
    handler = r.bind(f"{obj}.[[ProxyHandler]]")
    r.expect(f"Assert: {handler} is an Object.")
    trap = r.bind(f'? GetMethod({handler}, *"isExtensible"*)')
    r.expect(f"If {trap} is *undefined*, then")
    r.expect(f"Return ? IsExtensible({target}).", 1)
    offered = r.bind(f"ToBoolean(? Call({trap}, {handler}, « {target} »))")
    actual = r.bind(f"? IsExtensible({target})")
    error = refusal(r, f"{offered} is not {actual}")
    r.expect(f"Return {offered}.")
    return f"""fn ProxyStatus::is_extensible<S>(
    proxy: ProxyStatus,
    vm: Calls<S>,
    host: Host,
    targets: Extensibility<S>,
) → Eval<S, Bool> {{
    let link <- proxy.validated(vm.ops);
    let handler := Object(link.handler);
    let trap <- vm.get_method(handler, StringKey(JSString::ascii("isExtensible")));
    match trap {{
        None => targets.is_extensible(link.target),
        Some(id) => {{
            let reply <- vm.call(Object(id), handler, Some([Object(link.target)]));
            let offered := host.to_boolean(reply);
            let actual <- targets.is_extensible(link.target);
            if offered == actual {{ Eval::pure(offered) }} else {{ vm.ops.error({error}) }}
        }},
    }}
}}"""


def validate(r):
    obj = r.names["_proxy_"]
    error = refusal(r, f"{obj}.[[ProxyTarget]] is *null*")
    r.expect(f"Assert: {obj}.[[ProxyHandler]] is not *null*.")
    r.expect("Return ~unused~.")
    # Retain evidence of both slots for the two immediate projections
    # in the caller. The operation itself has no observable return value.
    return f"""fn ProxyStatus::validated<S>(proxy: ProxyStatus, ops: PropertyOps<S>) → Eval<S, ProxyLink> {{
    match proxy {{
        Revoked => ops.error({error}),
        Live(link) => Eval::pure(link),
    }}
}}

fn ProxyStatus::validate_non_revoked<S>(proxy: ProxyStatus, ops: PropertyOps<S>) → Eval<S, Unit> {{
    proxy.validated(ops).map(λ _ => ())
}}"""


def extensibility(rule):
    r = Reader(rule)
    if rule.clause == PROXY_EXT:
        code = proxy(r, rule.receiver)
    elif rule.clause == ORDINARY_EXT:
        r.expect(f"Return OrdinaryIsExtensible({rule.receiver}).")
        code = """fn ObjectHeap::is_extensible<X>(obj: ℕ) → Eval<ObjectHeap<X>, Bool> {
    Eval::mk(λ s => (Ok(s.ordinary_is_extensible(obj)), s))
}"""
    elif rule.name == "OrdinaryIsExtensible":
        r.expect(f"Return {r.names['_O_']}.[[Extensible]].")
        code = """fn ObjectHeap::ordinary_is_extensible<X>(heap: ObjectHeap<X>, obj: ℕ) → Bool { heap.extensible(obj) }"""
    elif rule.name == "ValidateNonRevokedProxy":
        code = validate(r)
    elif rule.name == "IsExtensible":
        r.method(r.names["_O_"], "[[IsExtensible]]", [], 0)
        code = """fn Extensibility::is_extensible<S>(methods: Extensibility<S>, obj: ℕ) → Eval<S, Bool> {
    methods.query(obj)
}"""
    elif rule.name == "Object.isExtensible":
        obj = r.names["_O_"]
        answer, = r.match(rf"If {obj} is not an Object, return (\*(?:true|false)\*)\.")
        r.expect(f"Return ? IsExtensible({obj}).")
        code = f"""fn Extensibility::object_value<S>(methods: Extensibility<S>, value: Value) → Eval<S, Bool> {{
    match value {{
        Object(id) => methods.is_extensible(id),
        _ => Eval::pure({bit(answer)}),
    }}
}}"""
    elif rule.name == "Reflect.isExtensible":
        obj = r.names["_target_"]
        error = refusal(r, f"{obj} is not an Object")
        r.method(obj, "[[IsExtensible]]", [], 0)
        code = f"""fn Extensibility::reflect_value<S>(methods: Extensibility<S>, ops: PropertyOps<S>, value: Value) → Eval<S, Bool> {{
    match value {{
        Object(id) => methods.query(id),
        _ => ops.error({error}),
    }}
}}"""
    else:
        raise ValueError(f"unsupported operation {rule.name}")
    r.finish()
    return code
