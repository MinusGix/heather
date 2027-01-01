"""Lower the descriptor trap without moving any target or descriptor reads."""
from proof_groups import compare_group


def definition(plan, prefix=""):
    return f"""namespace ProxyGet {{
    fn {prefix}missing<S>(
        ops: PropertyOps<S>,
        ext: Extensibility<S>,
        target: ℕ,
        current: Option<OwnProperty>,
    ) → Eval<S, Option<OwnProperty>> {{
        match current {{
            None => Eval::pure(None),
            Some(old) => {{
                if ! old.configurable() {{
                    return ops.error({plan.hidden_fixed});
                }}
                let open <- ext.is_extensible(target);
                if ! open {{ ops.error({plan.hidden_closed}) }} else {{ Eval::pure(None) }}
            }},
        }}
    }}

    fn {prefix}validate(open: Bool, current: Option<OwnProperty>, offered: OwnProperty) → Option<Allocation> {{
        if ! offered.describe().compatible(open, current) {{
            return Some({plan.incompatible});
        }}
        if offered.configurable() {{
            return None;
        }}
        match current {{
            None => Some({plan.invented_fixed}),
            Some(old) => if old.configurable() {{
                Some({plan.invented_fixed})
            }} else if offered.describe().writable() == Some(false) && old.describe().writable() == Some(true) {{
                Some({plan.frozen})
            }} else {{
                None
            }},
        }}
    }}

    fn {prefix}present<S>(
        vm: Calls<S>,
        host: Host,
        ext: Extensibility<S>,
        target, obj: ℕ,
        current: Option<OwnProperty>,
    ) → Eval<S, Option<OwnProperty>> {{
        let open <- ext.is_extensible(target);
        let desc <- vm.to_property_descriptor(host, Object(obj));
        let offered := desc.complete();
        match {prefix}validate(open, current, offered) {{
            Some(error) => vm.ops.error(error),
            None => Eval::pure(Some(offered)),
        }}
    }}

    fn {prefix}report<S>(
        vm: Calls<S>,
        host: Host,
        ext: Extensibility<S>,
        method: OwnLookup<S>,
        target: ℕ,
        k: PropertyKey,
        result: Value,
    ) → Eval<S, Option<OwnProperty>> {{
        match result {{
            Undefined => {{
                let current <- method(target, k);
                {prefix}missing(vm.ops, ext, target, current)
            }},
            Object(obj) => {{
                let current <- method(target, k);
                {prefix}present(vm, host, ext, target, obj, current)
            }},
            _ => vm.ops.error({plan.bad_result}),
        }}
    }}
}}

fn ProxyStatus::{prefix}get_own<S>(
    proxy: ProxyStatus,
    vm: Calls<S>,
    host: Host,
    ext: Extensibility<S>,
    method: OwnLookup<S>,
    k: PropertyKey,
) → Eval<S, Option<OwnProperty>> {{
    let link <- proxy.validated(vm.ops);
    let handler := Object(link.handler);
    let trap <- vm.get_method(handler, StringKey(JSString::ascii("{plan.trap}")));
    match trap {{
        None => method(link.target, k),
        Some(id) => {{
            let result <- vm.call(Object(id), handler, Some([Object(link.target), k.value()]));
            ProxyGet::{prefix}report(vm, host, ext, method, link.target, k, result)
        }},
    }}
}}"""


def compare(rule, plan):
    return compare_group(rule, definition(plan, "candidate_"))
