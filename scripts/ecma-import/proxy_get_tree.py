"""Recover the descriptor trap, including the writable invariant, from ESMeta."""
from entries_tree import check
from structured import require
from tree_patterns import (FALSE, TRUE, compound, field, guard, let, method, node, op, pair, project,
                           read, ref, returns, steps, throw)


def writable(name):
    return node("HasFieldCondition", ref=ref(name), negation=False, field=[field("Writable")],
                form=node("Field"), tyOpt=None)


def pattern():
    absent = node("UndefinedLiteral")
    trap = node("StringLiteral", s="getOwnPropertyDescriptor", form=node("SyntaxLiteral"))
    args = node("ListExpression", form=node("LiteralSyntax", entries=[read("target"), read("P")]))
    target = method("?", "target", "GetOwnProperty", read("P"), effects=True)
    invalid = compound(check("trapResultObj", "an Object", True), "And",
                       pair(read("trapResultObj"), absent, True))
    query = let("extensibleTarget", op("? IsExtensible", read("target")))
    missing = pair(read("targetDesc"), absent)
    early = steps(
        guard(missing, returns(absent)),
        guard(pair(read("targetDesc", "Configurable"), FALSE), throw("hidden_fixed")),
        query,
        guard(pair(read("extensibleTarget"), FALSE), throw("hidden_closed")),
        returns(absent))
    flexible = pair(read("targetDesc", "Configurable"), TRUE)
    read_only = compound(writable("resultDesc"), "And", pair(read("resultDesc", "Writable"), FALSE))
    fixed = steps(
        guard(compound(missing, "Or", flexible), steps(throw("invented_fixed"))),
        guard(read_only, steps(
            node("AssertStep", cond=writable("targetDesc")),
            guard(pair(read("targetDesc", "Writable"), TRUE), throw("frozen")))))
    return steps(
        node("PerformStep", expr=op("? ValidateNonRevokedProxy", read("O"))),
        let("target", read("O", "ProxyTarget")), let("handler", read("O", "ProxyHandler")),
        node("AssertStep", cond=check("handler", "an Object")),
        let("trap", op("? GetMethod", read("handler"), trap)),
        guard(pair(read("trap"), absent), steps(returns(target))),
        let("trapResultObj", op("? Call", read("trap"), read("handler"), args)),
        guard(invalid, throw("bad_result")),
        let("targetDesc", target),
        guard(pair(read("trapResultObj"), absent), early),
        query,
        let("resultDesc", op("? ToPropertyDescriptor", read("trapResultObj"))),
        node("PerformStep", expr=op("CompletePropertyDescriptor", read("resultDesc"))),
        let("valid", op("IsCompatiblePropertyDescriptor", read("extensibleTarget"),
                        read("resultDesc"), read("targetDesc"))),
        guard(pair(read("valid"), FALSE), throw("incompatible")),
        guard(pair(read("resultDesc", "Configurable"), FALSE), fixed),
        returns(read("resultDesc")))


def read_tree(body, prose):
    require(not prose, "unparsed proxy descriptor lookup")
    return project(body, pattern())


def witness(body, prose):
    p = read_tree(body, prose)
    return f"""theorem ESMeta::proxy_hide<S>(
    ops: PropertyOps<S>, ext: Extensibility<S>, id: ℕ, before: Option<OwnProperty>,
): ProxyGet::missing(ops, ext, id, before) =
    match before {{
        None => Eval::pure(None),
        Some(d) => if ! d.configurable() {{ ops.error({p["hidden_fixed"]}) }} else {{
            ext.is_extensible(id).bind(λ b =>
                if ! b {{ ops.error({p["hidden_closed"]}) }} else {{ Eval::pure(None) }})
        }},
    }}
{{
    Refl()
}}

theorem ESMeta::proxy_compatible(b: Bool, before: Option<OwnProperty>, d: OwnProperty):
    ProxyGet::validate(b, before, d) =
    if ! d.describe().compatible(b, before) {{ Some({p["incompatible"]}) }} else if d.configurable() {{ None }} else {{
        match before {{
            None => Some({p["invented_fixed"]}),
            Some(was) => if was.configurable() {{
                Some({p["invented_fixed"]})
            }} else if d.describe().writable() == Some(false) && was.describe().writable() == Some(true) {{
                Some({p["frozen"]})
            }} else {{ None }},
        }}
    }}
{{
    Refl()
}}

theorem ESMeta::proxy_descriptor<S>(
    c: Calls<S>, h: Host, ext: Extensibility<S>, id, value: ℕ, before: Option<OwnProperty>,
):
    ProxyGet::present(c, h, ext, id, value, before) = {{
        let b <- ext.is_extensible(id);
        let p <- c.to_property_descriptor(h, Object(value));
        match ProxyGet::validate(b, before, p.complete()) {{
            Some(e) => c.ops.error(e),
            None => Eval::pure(Some(p.complete())),
        }}
    }}
{{
    Refl()
}}

theorem ESMeta::proxy_report<S>(
    c: Calls<S>, h: Host, ext: Extensibility<S>, lookup: OwnLookup<S>, id: ℕ, key: PropertyKey, v: Value,
):
    ProxyGet::report(c, h, ext, lookup, id, key, v) =
    match v {{
        Undefined => lookup(id, key).bind(ProxyGet::missing(c.ops, ext, id)),
        Object(o) => lookup(id, key).bind(ProxyGet::present(c, h, ext, id, o)),
        _ => c.ops.error({p["bad_result"]}),
    }}
{{
    Refl()
}}

theorem ESMeta::proxy_lookup<S>(
    p: ProxyStatus, c: Calls<S>, h: Host, ext: Extensibility<S>, lookup: OwnLookup<S>, key: PropertyKey,
):
    p.get_own(c, h, ext, lookup, key) = {{
        let slots <- p.validated(c.ops);
        let owner := Object(slots.handler);
        let method <- c.get_method(owner, StringKey(JSString::ascii("getOwnPropertyDescriptor")));
        match method {{
            None => lookup(slots.target, key),
            Some(f) => c.call(Object(f), owner, Some([Object(slots.target), key.value()])).bind(
                ProxyGet::report(c, h, ext, lookup, slots.target, key)),
        }}
    }}
{{
    Refl()
}}"""
