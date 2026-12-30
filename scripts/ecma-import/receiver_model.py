"""Lower primitive receiver checks and the prototype methods that use them.

The return type fixes the slot payload. Treat each assertion as a type
obligation on the selected field, including BigInt's direct slot read.
"""
import re
from textwrap import indent

from source import PARAMETER, PRIMITIVES, UNBOX_BUILTINS, parse
from structured import require


PAYLOAD = {"Number": "JSNumber", "Boolean": "Bool", "String": "JSString", "BigInt": "ℤ", "Symbol": "ℕ"}


def flat(steps):
    require(all(not step.branch for step in steps), "unexpected nested control flow")
    return [step.text for step in steps]


def operation(rule):
    steps = parse(rule)
    if rule.clause in UNBOX_BUILTINS:
        return method(rule, steps)

    require(len(steps) == 3, "expected two guards then a throw")
    test, obj, fallback = steps
    (value, _), = rule.parameters
    m = re.fullmatch(re.escape(value) + r" is a ([A-Za-z]+)", test.text)
    require(m and m[1] in PRIMITIVES and rule.name == f"This{m[1]}Value", "receiver type disagrees with the result")
    kind = m[1]
    require(flat(test.branch) == [f"Return {value}"], "expected the primitive receiver")
    slot = f"[[{kind}Data]]"
    require(obj.text == f"{value} is an Object and {value} has a {slot} internal slot", "wrong data slot guard")
    payload = f"{value}.{slot}"
    body = flat(obj.branch)
    if body and body[0].startswith("Let "):
        local = re.fullmatch(f"Let ({PARAMETER.pattern}) be " + re.escape(payload), body.pop(0))
        require(local and local[1] != value, "expected a fresh binding for the selected slot")
        payload = local[1]
    require(body == [f"Assert: {payload} is a {kind}", f"Return {payload}"], "expected an asserted slot read")
    require(flat([fallback]) == ["Throw a *TypeError* exception"], "missing receiver TypeError")
    constructor = "Str" if kind == "String" else kind
    return f"""fn Receiver::this_{kind.lower()}_value<S>(rt: Receiver<S>, value: Value) → Eval<S, {PAYLOAD[kind]}> {{
    match value {{
        {constructor}(x) => Eval::pure(x),
        Object(id) => rt.read(id, λ slots => slots.{kind.lower()}_data),
        _ => rt.ops.error(TypeError),
    }}
}}"""


def string_result(step):
    text, = flat([step])
    m = re.fullmatch(r'Return \*"(true|false)"\*', text)
    require(m, "expected a Boolean spelling")
    return "Eval::pure(Value::string([" + ", ".join(str(ord(c)) for c in m[1]) + "]))"


def method(rule, steps):
    kind, _, method_name = rule.name.partition(".prototype")
    name = {".valueOf": "value_of", ".toString": "to_string", "[Symbol.toPrimitive]": "to_primitive"}[method_name]
    extra = ", hint: Value" if name == "to_primitive" else ""
    actual = f"? This{kind}Value(*this* value)"
    if kind == "Boolean" and name == "to_string":
        require(len(steps) == 3, "expected a Boolean and two spellings")
        bind, test, no = steps
        let = re.fullmatch(f"Let ({PARAMETER.pattern}) be " + re.escape(actual), flat([bind])[0])
        require(let and test.text == f"{let[1]} is *true*", "expected a test of the unboxed Boolean")
        yes, = test.branch
        body = f"""if x {{
    {string_result(yes)}
}} else {{
    {string_result(no)}
}}"""
    else:
        require(flat(steps) == [f"Return {actual}"], "expected checked receiver forwarding")
        constructor = "Str" if kind == "String" else kind
        body = f"Eval::pure({constructor}(x))"
    return f"""fn Receiver::{kind.lower()}_{name}<S>(rt: Receiver<S>, receiver: Value{extra}) → Eval<S, Value> {{
    let x <- rt.this_{kind.lower()}_value(receiver);
{indent(body, '    ')}
}}"""
