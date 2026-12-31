"""Check both branches, all three loops, and the effects on each dynamic call."""
from entries_tree import each, check
from structured import require
from tree_patterns import (bit, compound, guard, let, method, node, op, pair, predicate, project,
                           read, ref, returns, steps, throw)


FIXED = "targetNonconfigurableKeys"
OTHER = "targetConfigurableKeys"
PENDING = "uncheckedResultKeys"


def partition():
    def append(name):
        return steps(node("AppendStep", elem=read("key"), ref=ref(name)))

    present = pair(read("desc"), node("UndefinedLiteral"), True)
    locked = pair(read("desc", "Configurable"), bit("flag"))
    lookup = method("?", "target", "GetOwnProperty", read("key"), effects=True)
    return each("key", "targetKeys", True, let("desc", lookup),
                guard(compound(present, "And", locked), append(FIXED), append(OTHER)))


def consume(name, error):
    missing = node("ContainsCondition", list=read(PENDING), negation=True, target=node("Expr", expr=read("key")))
    remove = node("RemoveStep", target=node("Element", elem=read("key")), prep="from", list=read(PENDING))
    return each("key", name, True, guard(missing, throw(error)), remove)


def pattern():
    keys = method("?", "target", "OwnPropertyKeys", effects=True)
    trap = node("StringLiteral", s="ownKeys", form=node("SyntaxLiteral"))
    args = node("ListExpression", form=node("LiteralSyntax", entries=[read("target")]))
    array = op("? Call", read("trap"), read("handler"), args)
    items = op("? CreateListFromArrayLike", read("trapResultArray"), node("EnumLiteral", name="property-key"))
    empty = node("ListExpression", form=node("EmptyList", isNewUsed=True, typeDesc=None))
    early = compound(pair(read("extensibleTarget"), bit("early")), "And", predicate(read(FIXED), "Empty"))
    success = returns(read("trapResult"))
    return steps(
        node("PerformStep", expr=op("? ValidateNonRevokedProxy", read("O"))),
        let("target", read("O", "ProxyTarget")), let("handler", read("O", "ProxyHandler")),
        node("AssertStep", cond=check("handler", "an Object")),
        let("trap", op("? GetMethod", read("handler"), trap)),
        guard(pair(read("trap"), node("UndefinedLiteral")), steps(returns(keys))),
        let("trapResultArray", array), let("trapResult", items),
        guard(predicate(read("trapResult"), "Duplicated"), throw("duplicates")),
        let("extensibleTarget", op("? IsExtensible", read("target"))),
        let("targetKeys", keys),
        node("AssertStep", cond=check("targetKeys", "a List of either Symbols or Strings")),
        node("AssertStep", cond=predicate(read("targetKeys"), "Duplicated", True)),
        let(OTHER, empty), let(FIXED, empty), partition(),
        guard(early, steps(success)),
        let(PENDING, node("ListCopyExpression", expr=read("trapResult"))),
        consume(FIXED, "absent"), guard(pair(read("extensibleTarget"), bit("done")), success),
        consume(OTHER, "omitted"), guard(predicate(read(PENDING), "Empty", True), throw("extra")), success)


def read_tree(body, prose):
    require(not prose, "unexpected unparsed proxy step")
    return project(body, pattern())


def witness(body, prose):
    p = read_tree(body, prose)
    lock = "v.configurable()" if p["flag"] == "true" else "! v.configurable()"
    early = "b" if p["early"] == "true" else "! b"
    done = "b" if p["done"] == "true" else "! b"
    return f"""theorem ESMeta::proxy_partition(k: PropertyKey, d: Option<OwnProperty>, g: ProxyKeys::Groups):
    ProxyKeys::classify(k, d, g) = {{
        let permanent := match d {{
            Some(v) => {lock},
            None => false,
        }};
        if permanent {{ ProxyKeys::Groups::mk([k, ..g.fixed], g.other) }}
        else {{ ProxyKeys::Groups::mk(g.fixed, [k, ..g.other]) }}
    }}
{{
    Refl()
}}

theorem ESMeta::proxy_descriptors<S>(m: OwnMethods<S>, a: ℕ, xs: List<PropertyKey>):
    ProxyKeys::inspect(m, a, xs) = match xs {{
        [] => Eval::pure(ProxyKeys::Groups::mk([], [])),
        [k, ..ks] => m.lookup(a, k).bind(λ d => ProxyKeys::inspect(m, a, ks).map(ProxyKeys::classify(k, d))),
    }}
{{
    match xs {{ _ => Refl(), }}
}}

theorem ESMeta::proxy_remove(ks, xs: List<PropertyKey>):
    ProxyKeys::consume(ks, xs) = match ks {{
        [] => Some(xs),
        [k, ..rest] => match ProxyKeys::remove(k, xs) {{
            Some(ys) => ProxyKeys::consume(rest, ys),
            None => None,
        }},
    }}
{{
    match ks {{ _ => Refl(), }}
}}

theorem ESMeta::proxy_invariants(b: Bool, g: ProxyKeys::Groups, xs: List<PropertyKey>):
    ProxyKeys::verdict(b, g, xs) =
    if {early} && g.fixed.is_nil() {{ None }} else {{
        match ProxyKeys::consume(g.fixed, xs) {{
            None => Some({p['absent']}),
            Some(ys) => if {done} {{ None }} else {{
                match ProxyKeys::consume(g.other, ys) {{
                    None => Some({p['omitted']}),
                    Some([]) => None,
                    Some([_, .._]) => Some({p['extra']}),
                }}
            }},
        }}
    }}
{{
    Refl()
}}

theorem ESMeta::proxy_validate<S>(
    ops: PropertyOps<S>, ext: Extensibility<S>, m: OwnMethods<S>, a: ℕ, xs: List<PropertyKey>,
):
    ProxyKeys::check(ops, ext, m, a, xs) =
    if ProxyKeys::duplicate(xs) {{ ops.error({p['duplicates']}) }} else {{
        let b <- ext.is_extensible(a);
        let order <- m.keys(a);
        let parts <- ProxyKeys::inspect(m, a, order);
        match ProxyKeys::verdict(b, parts, xs) {{
            Some(failure) => ops.error(failure),
            None => Eval::pure(xs),
        }}
    }}
{{
    Refl()
}}

theorem ESMeta::proxy_keys<S>(
    p: ProxyStatus, vm: Calls<S>, sym: ℕ, fmt: DecimalFormat, policy: NumericText::Policy,
    ext: Extensibility<S>, m: OwnMethods<S>,
):
    p.own_keys(vm, sym, fmt, policy, ext, m) = {{
        let slots <- p.validated(vm.ops);
        let h := Object(slots.handler);
        let f <- vm.get_method(h, StringKey(JSString::ascii("ownKeys")));
        match f {{
            None => m.keys(slots.target),
            Some(t) => {{
                let a <- vm.call(Object(t), h, Some([Object(slots.target)]));
                ArrayLike::keys(vm, sym, fmt, policy, a).bind(ProxyKeys::check(vm.ops, ext, m, slots.target))
            }},
        }}
    }}
{{
    Refl()
}}"""
