"""Compile Reflect's argument processing once for ordinary and specialized internal methods."""
from source import REFLECT_HAS, REFLECT_GET, REFLECT_SET

# Internal methods can be instantiated with the regular result type
# or a result that also records an unavailable buffer observation.
FORMS = {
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
    ordinary = ", ".join(params) if clause == REFLECT_HAS else f"\n    {lines},\n"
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

fn Calls::{prefix}reflect_{name}<S>({ordinary}) → Eval<S, {result}> {{
    Calls::{prefix}dispatch_{name}({args}, vm.ops.{plan.method})
}}"""


def compare(rule, plan):
    name, _, params, args, hook = signature(rule.clause)
    params = ", ".join(params)
    candidate = definition(rule.clause, plan, "candidate_")
    return f"""// {rule.label}
{candidate}

theorem Calls::compare_reflect_{name}<S, A>({params}, method: {hook}):
    Calls::candidate_dispatch_{name}({args}, method) = Calls::dispatch_{name}({args}, method)
        ∧ Calls::candidate_reflect_{name}({args}) = Calls::reflect_{name}({args})
{{
    ⟨Refl(), Refl()⟩
}}"""
