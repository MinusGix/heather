"""Read IsCallable, IsConstructor and typeof, including the reference test before GetValue."""
import re

from references import bit, one_return
from source import PARAMETER, parse


TYPE_LABEL = '[id="step-typeof-web-compat-insertion-point", normative-optional]'
TYPE_NAMES = {"undefined", "object", "string", "symbol", "boolean", "number", "bigint", "function"}


def callable_test(rule):
    name, expected, query = {
        "IsCallable": ("is_callable", "Call", "has_call"),
        "IsConstructor": ("is_constructor", "Construct", "has_construct"),
    }[rule.name]
    primitive, method, default = parse(rule.bind_parameters())
    if primitive.text != "_argument_ is not an Object" or method.text != f"_argument_ has a [[{expected}]] internal method":
        raise ValueError("expected the Object guard and internal method test")
    other = bit(one_return(primitive.branch))
    yes, no = bit(one_return(method.branch)), bit(one_return([default]))
    call = f"{query}(id)" if (yes, no) == ("true", "false") else f"if {query}(id) {{ {yes} }} else {{ {no} }}"
    return f"""fn Value::{name}(argument: Value, {query}: ℕ → Bool) → Bool {{
    match argument {{
        Object(id) => {call},
        _ => {other},
    }}
}}"""


def string(steps):
    result = one_return(steps)
    if not re.fullmatch(r'\*"[a-z]+"\*', result) or result[2:-2] not in TYPE_NAMES:
        raise ValueError(f"expected a typeof result string, got {result!r}")
    return f"Eval::pure(TypeName::{result[2:-2]})"


def type_of(rule, tags, web_host):
    read, ref, get, *cases, assertion, web, call, default = parse(rule)
    match = re.fullmatch(r"Let (" + PARAMETER.pattern + r") be \? Evaluation of \|UnaryExpression\|", read.text)
    if not match or read.branch:
        raise ValueError("expected Evaluation of the unary operand")
    val = match[1]
    if ref.text != f"{val} is a Reference Record":
        raise ValueError("expected the Reference Record guard")
    check, = ref.branch
    if check.text != f"IsUnresolvableReference({val}) is *true*":
        raise ValueError("expected the unresolvable reference test before GetValue")
    if get.text != f"Set {val} to ? GetValue({val})" or get.branch:
        raise ValueError("expected GetValue of the operand")
    # This assertion only follows after exactly the seven primitive types
    # have returned. Keep the source's decision for each literal.
    arms = {}
    for step in cases:
        ty = step.text.removeprefix(val + " is ")
        if ty == step.text or ty not in tags or ty in arms:
            raise ValueError(f"step {step.number}: duplicate or unrecognized typeof case")
        arms[ty] = string(step.branch)
    if (arms.keys() != tags.keys() - {"an Object"} or assertion.branch
            or assertion.text != "Assert: " + val + " is an Object"):
        raise ValueError("unjustified Object assertion")
    if web.text != f"{TYPE_LABEL} {web_host}":
        raise ValueError("expected the optional web rule before the callability test")
    marked, = web.branch
    if marked.text != f"{val} has an [[IsHTMLDDA]] internal slot":
        raise ValueError("expected the IsHTMLDDA slot test")
    if call.text != f"{val} has a [[Call]] internal method":
        raise ValueError("expected the Call internal method test")
    primitive = "\n".join(f"        {tags[ty]} => {answer}," for ty, answer in arms.items())
    return f"""fn PropertyOps::type_of<S>(
    ops: PropertyOps<S>,
    host: Host,
    has_call: ℕ → Bool,
    operand: Eval<S, Target<S, PropertyName<S>>>,
) → Eval<S, Value> {{
    let target <- operand;
    let unresolved := match target {{
        Immediate(_) => false,
        Located(ref) => ref.is_unresolvable(),
    }};
    if unresolved {{
        return {string(check.branch)};
    }}
    let read <- ops.get_value(target);
    match read.value {{
{primitive}
        Object(id) => {{
            let legacy := match host {{
                Standard => false,
                Web(marked) => marked(id),
            }};
            if legacy {{
                return {string(marked.branch)};
            }}
            if has_call(id) {{
                {string(call.branch)}
            }} else {{
                {string([default])}
            }}
        }},
    }}
}}"""
