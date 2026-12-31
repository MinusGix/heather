"""Compile Reflect's argument processing once for ordinary and specialized internal methods."""
from source import REFLECT_DELETE, REFLECT_HAS, REFLECT_GET, REFLECT_SET

# Internal methods can be instantiated with the regular result type
# or a result that also records an unavailable buffer observation.
FORMS = {
    REFLECT_DELETE: ("delete_property", "Bool", ()),
    REFLECT_HAS: ("has", "Bool", ()),
    REFLECT_GET: ("get", "Value", ("receiver",)),
    REFLECT_SET: ("set", "Bool", ("value", "receiver")),
}


def signature(clause):
    method, result, extra = FORMS[clause]
    arguments = ", ".join(("vm", "symbol", "digits", "target", "input", *extra))
    group = "target, input, value" if "value" in extra else "target, input"
    params = ["vm: Calls<S>", "symbol: ℕ", "digits: DecimalFormat", group + ": Value"]
    if "receiver" in extra:
        params.append("receiver: Option<Value>")
    hook = "ℕ → PropertyKey → " + "Value → " * len(extra) + "Eval<S, A>"
    return method, result, params, arguments, hook


def ordinary(clause, params, args, method):
    # The host's delete operation is passed separately, as in DeleteBinding.
    if clause == REFLECT_DELETE:
        return [*params, "delete: Deletion<S>"], args + ", delete", "delete"
    return params, args, f"vm.ops.{method}"


def definition(clause, plan, prefix=""):
    name, result, params, args, hook = signature(clause)
    default = ""
    if plan.default:
        default = f"""let receiver := match receiver {{
                None => {plan.default},
                Some(given) => given,
            }};
            """
    operands = ", ".join(("id", "key", *plan.arguments))
    lines = ",\n    ".join(params)
    public, _, call = ordinary(clause, params, args, plan.method)
    wrapper = ", ".join(public) if clause == REFLECT_HAS else "\n    " + ",\n    ".join(public) + ",\n"
    return f"""fn Calls::{prefix}dispatch_{name}<S, A>(
    {lines},
    method: {hook},
) → Eval<S, A> {{
    match target {{
        Object(id) => {{
            let key <- vm.to_property_key(symbol, digits, input);
            {default}method({operands})
        }},
        _ => vm.ops.error({plan.failure}),
    }}
}}

fn Calls::{prefix}reflect_{name}<S>({wrapper}) → Eval<S, {result}> {{
    Calls::{prefix}dispatch_{name}({args}, {call})
}}"""


def compare(rule, plan):
    name, _, params, args, hook = signature(rule.clause)
    public, supplied, _ = ordinary(rule.clause, params, args, name)
    params = ", ".join(public)
    candidate = definition(rule.clause, plan, "candidate_")
    return f"""// {rule.label}
{candidate}

theorem Calls::compare_reflect_{name}<S, A>({params}, method: {hook}):
    Calls::candidate_dispatch_{name}({args}, method) = Calls::dispatch_{name}({args}, method)
        ∧ Calls::candidate_reflect_{name}({supplied}) = Calls::reflect_{name}({supplied})
{{
    ⟨Refl(), Refl()⟩
}}"""
