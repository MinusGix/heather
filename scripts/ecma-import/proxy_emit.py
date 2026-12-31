"""Emit the private partition, cancellation passes and effectful proxy method."""


def definition(plan, prefix=""):
    locked = "p.configurable()" if plan.configurable == "true" else "! p.configurable()"
    early = "open" if plan.early == "true" else "! open"
    done = "open" if plan.done == "true" else "! open"
    return f"""namespace ProxyKeys {{
    fn {prefix}classify(k: PropertyKey, desc: Option<OwnProperty>, tail: Groups) → Groups {{
        let locked := match desc {{
            None => false,
            Some(p) => {locked},
        }};
        if locked {{ tail with {{ fixed = [k, ..tail.fixed] }} }} else {{ tail with {{ other = [k, ..tail.other] }} }}
    }}

    fn {prefix}inspect<S>(m: OwnMethods<S>, id: ℕ, keys: List<PropertyKey>) → Eval<S, Groups> {{
        match keys {{
            [] => Eval::pure(Groups::mk([], [])),
            [k, .._] with (rest) => {{
                let desc <- m.lookup(id, k);
                let tail <- rest;
                Eval::pure({prefix}classify(k, desc, tail))
            }},
        }}
    }}

    fn {prefix}consume(required: List<PropertyKey>) → List<PropertyKey> → Option<List<PropertyKey>> {{
        match required {{
            [] => λ xs => Some(xs),
            [k, .._] with (next) => λ xs => match remove(k, xs) {{
                None => None,
                Some(rest) => next(rest),
            }},
        }}
    }}

    fn {prefix}verdict(open: Bool, g: Groups, offered: List<PropertyKey>) → Option<Allocation> {{
        if {early} && g.fixed.is_nil() {{
            return None;
        }}
        match {prefix}consume(g.fixed, offered) {{
            None => Some({plan.missing_fixed}),
            Some(rest) => if {done} {{
                None
            }} else {{
                match {prefix}consume(g.other, rest) {{
                    Some([]) => None,
                    None => Some({plan.missing_other}),
                    Some([_, .._]) => Some({plan.leftover}),
                }}
            }},
        }}
    }}

    fn {prefix}check<S>(
        ops: PropertyOps<S>,
        ext: Extensibility<S>,
        m: OwnMethods<S>,
        target: ℕ,
        offered: List<PropertyKey>,
    ) → Eval<S, List<PropertyKey>> {{
        if duplicate(offered) {{
            return ops.error({plan.duplicate});
        }}
        let open <- ext.is_extensible(target);
        let keys <- m.keys(target);
        let g <- {prefix}inspect(m, target, keys);
        match {prefix}verdict(open, g, offered) {{
            None => Eval::pure(offered),
            Some(kind) => ops.error(kind),
        }}
    }}
}}

fn ProxyStatus::{prefix}own_keys<S>(
    proxy: ProxyStatus,
    vm: Calls<S>,
    symbol: ℕ,
    d: DecimalFormat,
    policy: NumericText::Policy,
    ext: Extensibility<S>,
    m: OwnMethods<S>,
) → Eval<S, List<PropertyKey>> {{
    let link <- proxy.validated(vm.ops);
    let handler := Object(link.handler);
    let trap <- vm.get_method(handler, StringKey(JSString::ascii("{plan.trap}")));
    match trap {{
        None => m.keys(link.target),
        Some(id) => {{
            let array <- vm.call(Object(id), handler, Some([Object(link.target)]));
            let offered <- ArrayLike::keys(vm, symbol, d, policy, array);
            ProxyKeys::{prefix}check(vm.ops, ext, m, link.target, offered)
        }},
    }}
}}"""


def compare(rule, plan):
    return f"""// {rule.label}
{definition(plan, "candidate_")}

theorem ProxyStatus::compare_own_keys<S>(
    proxy: ProxyStatus, vm: Calls<S>, symbol: ℕ, d: DecimalFormat, policy: NumericText::Policy,
    ext: Extensibility<S>, m: OwnMethods<S>,
):
    proxy.candidate_own_keys(vm, symbol, d, policy, ext, m) = proxy.own_keys(vm, symbol, d, policy, ext, m)
{{
    Refl()
}}"""
