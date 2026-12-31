"""Compile descriptor checks into a command and interpret it at most once."""
from define_model import VALIDATE
from source import COMPATIBLE_DESC, DEFINE_ORDINARY, VALIDATE_DESC
from structured import require


PARAMS = "d: PropertyDescriptor, extensible: Bool, current: Option<OwnProperty>"
ARGS = "d, extensible, current"
SIG = {
    VALIDATE_DESC: ("PropertyDescriptor", "validate", "", PARAMS, "Definition", ARGS),
    COMPATIBLE_DESC: ("PropertyDescriptor", "compatible", "", PARAMS, "Bool", ARGS),
    DEFINE_ORDINARY: ("DefineOps", "define_own", "<S>", "ops: DefineOps<S>, id: ℕ, key: PropertyKey, d: PropertyDescriptor",
                      "Eval<S, Bool>", "ops, id, key, d"),
}


def answer(bit):
    return {"true": "Unchanged", "false": "Refuse"}[bit]


def validation(plan, prefix):
    v, w, g, p, e, c = plan.defaults
    cw, cr = plan.configurable
    ww, wr = plan.writable
    return f"""// The steps below are pure until apply_at receives a destination.
// The attribute table supplies the defaults for creation and for
// replacement when the kind changes.
fn PropertyDescriptor::{prefix}create(d: PropertyDescriptor) → OwnProperty {{
    let e := d.enumerable.unwrap_or({e});
    let c := d.configurable.unwrap_or({c});
    if d.is_accessor() {{
        AccessorProperty(d.getter().unwrap_or({g}), d.setter().unwrap_or({p}), e, c)
    }} else {{
        DataProperty(d.value().unwrap_or({v}), d.writable().unwrap_or({w}), e, c)
    }}
}}

// Steps 11–22. Some is an immediate return with no property write.
fn PropertyDescriptor::{prefix}early_return(d: PropertyDescriptor, old: OwnProperty) → Option<Bool> {{
    if d.is_generic() && ! d.enumerable.is_some() && ! d.configurable.is_some() {{
        Some({plan.empty})
    }} else if old.configurable() {{
        None
    }} else if d.configurable.is_some() && {"" if cw == "true" else "! "}d.configurable.unwrap_or(false) {{
        Some({cr})
    }} else if d.enumerable.is_some() && ! (d.enumerable.unwrap_or(false) == old.enumerable()) {{
        Some({plan.enumerable})
    }} else if ! d.is_generic() && ! (d.is_accessor() == old.describe().is_accessor()) {{
        Some({plan.kind})
    }} else {{
        match old {{
            AccessorProperty(g, p, _, _) => {{
                let get := PropertyDescriptor::method_value(d.getter().unwrap_or(None));
                let put := PropertyDescriptor::method_value(d.setter().unwrap_or(None));
                if d.getter().is_some() && ! get.same_value(PropertyDescriptor::method_value(g)) {{
                    Some({plan.getter})
                }} else if d.setter().is_some() && ! put.same_value(PropertyDescriptor::method_value(p)) {{
                    Some({plan.setter})
                }} else {{
                    None
                }}
            }},
            DataProperty(x, w, _, _) => {{
                if w {{
                    None
                }} else if d.writable().is_some() && {"" if ww == "true" else "! "}d.writable().unwrap_or(false) {{
                    Some({wr})
                }} else {{
                    d.value().map(λ v => v.same_value(x))
                }}
            }},
        }}
    }}
}}

// Step 23. A generic edit keeps the existing kind and every omitted field.
fn PropertyDescriptor::{prefix}amend(d: PropertyDescriptor, old: OwnProperty) → OwnProperty {{
    let e := d.enumerable.unwrap_or(old.enumerable());
    let c := d.configurable.unwrap_or(old.configurable());
    match old {{
        DataProperty(x, w, _, _) => if d.is_accessor() {{
            AccessorProperty(d.getter().unwrap_or({g}), d.setter().unwrap_or({p}), e, c)
        }} else {{
            DataProperty(d.value().unwrap_or(x), d.writable().unwrap_or(w), e, c)
        }},
        AccessorProperty(g, p, _, _) => if d.is_data() {{
            DataProperty(d.value().unwrap_or({v}), d.writable().unwrap_or({w}), e, c)
        }} else {{
            AccessorProperty(d.getter().unwrap_or(g), d.setter().unwrap_or(p), e, c)
        }},
    }}
}}

fn PropertyDescriptor::{prefix}validate({PARAMS}) → Definition {{
    match current {{
        None => if extensible {{ Install(d.{prefix}create()) }} else {{ {answer(plan.closed)} }},
        Some(old) => match d.{prefix}early_return(old) {{
            None => Install(d.{prefix}amend(old)),
            Some(ok) => if ok {{ Unchanged }} else {{ Refuse }},
        }},
    }}
}}"""


def body(key, plan):
    require(plan.operation == VALIDATE and plan.target == (key == DEFINE_ORDINARY), "invalid definition target")
    if not plan.target:
        return 'd.validate(extensible, current).apply_at(None, StringKey(JSString::ascii("")), ()).fst'
    return """let current <- ops.own(id, key);
    let extensible <- ops.extensible(id);
    apply Eval::mk;
    λ s => {
        let (ok, next) := d.validate(extensible, current).apply_at(Some(ops.put(id)), key, s);
        (Ok(ok), next)
    }"""


def definition(key, plan, prefix=""):
    if key == VALIDATE_DESC:
        return validation(plan, prefix)
    owner, name, generic, params, output, _ = SIG[key]
    return f"""fn {owner}::{prefix}{name}{generic}({params}) → {output} {{
    {body(key, plan)}
}}"""


def compare(rule, plan):
    owner, name, generic, params, _, args = SIG[rule.clause]
    return f"""// {rule.label}
{definition(rule.clause, plan, "candidate_")}

theorem {owner}::compare_{name}{generic}({params}):
    {owner}::candidate_{name}({args}) = {owner}::{name}({args})
{{
    Refl()
}}"""
