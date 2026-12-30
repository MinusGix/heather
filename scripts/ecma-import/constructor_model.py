"""Number and Boolean share a construction tail, but convert differently."""
import re

from references import Reader
from source import PARAMETER
from structured import require


def number_input(r, value):
    r.expect(f"If {value} is present, then")
    prim = r.bind(f"? ToNumeric({value})", 1)
    result, = r.match(rf"If {prim} is a BigInt, let ({PARAMETER.pattern}) be 𝔽\(ℝ\({prim}\)\)\.", 1)
    require(result not in r.bound, "shadowed Number input")
    r.bound.add(result)
    r.match(rf"(?:Else|Otherwise), let {result} be {prim}\.", 1)
    r.expect("Else,")
    sign, = r.match(rf"Let {result} be \*([+-])0\*<sub>𝔽</sub>\.", 1)
    negative = "true" if sign == "-" else "false"
    return result, f"""fn Calls::number_input<S>(
    vm: Calls<S>,
    symbol: ℕ,
    policy: NumericText::Policy,
    value: Option<Value>,
) → Eval<S, JSNumber> {{
    match value {{
        Some(arg) => {{
            let prim <- vm.to_numeric(symbol, policy, arg);
            match prim {{
                AsBigInt(z) => Eval::pure(SafeInteger::from_integer(z)),
                AsNumber(n) => Eval::pure(n),
            }}
        }},
        None => Eval::pure(JSNumber::zero({negative})),
    }}
}}"""


def operation(rule):
    r = Reader(rule)
    kind = rule.name
    value = r.names["_value_"]
    if kind == "Number":
        result, helper = number_input(r, value)
        prefix = helper + "\n\n"
        params = "symbol: ℕ,\n    policy: NumericText::Policy,\n    value: Option<Value>"
        owner, binding, ops = "Calls", "vm: Calls<CreationHeap<X>>", "vm.ops"
        convert = "let data <- vm.number_input(symbol, policy, value);"
    else:
        require(kind == "Boolean", "unknown primitive constructor")
        result = r.bind(f"ToBoolean({value})")
        prefix, params = "", "host: Host,\n    value: Value"
        owner, binding, ops = "PropertyOps", "ops: PropertyOps<CreationHeap<X>>", "ops"
        convert = "let data := host.to_boolean(value);"

    r.expect(f"If NewTarget is *undefined*, return {result}.")
    proto = f'*"%{kind}.prototype%"*'
    slot = f"[[{kind}Data]]"
    obj = r.bind(f"? OrdinaryCreateFromConstructor(NewTarget, {proto}, « {slot} »)")
    r.expect(f"Set {obj}.{slot} to {result}.")
    r.expect(f"Return {obj}.")
    r.finish()
    return prefix + f"""fn {owner}::{kind.lower()}_constructor<X>(
    {binding},
    realms: Realms<CreationHeap<X>>,
    new_target: Option<ℕ>,
    {params},
) → Eval<CreationHeap<X>, Value> {{
    {convert}
    match new_target {{
        None => Eval::pure({kind}(data)),
        Some(ctor) => {{
            let id <- realms.ordinary_create_from_constructor({ops}, ctor, {kind}Proto, Some([{kind}DataName]));
            Eval::mk(λ s => (Ok(Object(id)), s.initialize(id, {kind}DataName, {kind}(data))))
        }},
    }}
}}"""
