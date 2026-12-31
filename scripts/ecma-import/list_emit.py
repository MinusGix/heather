"""Compile the checked Repeat to induction on the captured number of reads.

A checked access returns the String or Symbol itself as the witness.
The public operation projects the witnesses to ECMAScript values.
"""


def definition(plan, prefix=""):
    default = "PropertyKeys" if plan.default_keys else "EveryValue"
    collect = f"ArrayLike::{prefix}collect(vm, symbol, digits, policy, input, "

    def branch(keys):
        if keys == plan.check_keys:
            return "\n            " + collect + "ArrayLike::as_key).map(λ ks => ks.map(PropertyKey::value))"
        return " " + collect + "λ v => Some(v))"

    return f"""fn ArrayLike::{prefix}item<S, A>(
    vm: Calls<S>,
    symbol: ℕ,
    digits: DecimalFormat,
    obj: ℕ,
    check: Value → Option<A>,
    index: ℕ,
) → Eval<S, A> {{
    let name <- vm.to_string(symbol, DecimalKey::extend(digits), Number(JSArray::num(index)));
    let next <- vm.ops.get_object(obj, StringKey(name));
    match check(next) {{
        Some(v) => Eval::pure(v),
        None => vm.ops.error({plan.item_error}),
    }}
}}

fn ArrayLike::{prefix}collect<S, A>(
    vm: Calls<S>,
    symbol: ℕ,
    digits: DecimalFormat,
    policy: NumericText::Policy,
    input: Value,
    check: Value → Option<A>,
) → Eval<S, List<A>> {{
    match input {{
        Object(obj) => {{
            let len <- vm.length_of_array_like(symbol, policy, obj);
            Eval::tabulate(ArrayLike::{prefix}item(vm, symbol, digits, obj, check), len.value, 0)
        }},
        _ => vm.ops.error({plan.object_error}),
    }}
}}

fn Calls::{prefix}list_from_array_like<S>(
    vm: Calls<S>,
    symbol: ℕ,
    digits: DecimalFormat,
    policy: NumericText::Policy,
    input: Value,
    valid: Option<ListDomain>,
) → Eval<S, List<Value>> {{
    match valid.unwrap_or({default}) {{
        EveryValue =>{branch(False)},
        PropertyKeys =>{branch(True)},
    }}
}}"""


def compare(rule, plan):
    return f"""// {rule.label}
{definition(plan, 'candidate_')}

theorem Calls::compare_list_from_array_like<S>(
    vm: Calls<S>, symbol: ℕ, digits: DecimalFormat, policy: NumericText::Policy, input: Value, valid: Option<ListDomain>,
): vm.candidate_list_from_array_like(symbol, digits, policy, input, valid)
    = vm.list_from_array_like(symbol, digits, policy, input, valid)
{{
    Refl()
}}"""
