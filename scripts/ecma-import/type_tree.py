"""An independent reading of typeof from ESMeta's Evaluation nodes."""
from assignment_tree import let, positive, syntax
from structured import (block, checked, evaluation_production, operation, reference, require, substeps,
                        unwrap, variable)
from type_queries import TYPE_NAMES
from value_steps import WEB_RULE, condition


# Only the outer host test is opaque to ESMeta. Read its child from JSON.
TYPEOF_WEB = WEB_RULE.replace("step-to-boolean-", "step-typeof-")


def branch(node):
    data = unwrap(node, "IfStep")
    require(data["elseStep"] is None, "unexpected alternative in typeof")
    return data["cond"], data["thenStep"]


def result(node):
    text = unwrap(unwrap(node, "ReturnStep")["expr"], "StringLiteral")
    require(text["form"] == {"SyntaxLiteral": {}} and text["s"] in TYPE_NAMES, "unknown typeof name")
    return "Eval::pure(TypeName::" + text["s"] + ")"


def typeof_witness(algorithm, parsed, grammar):
    production = evaluation_production(parsed["head"], grammar)
    require(production == algorithm.production, f"unexpected production {production}")
    first, check, load, *cases, assertion, legacy, callable_, other = block(parsed["body"])
    val, expr = let(first, ())
    require(not syntax(checked(expr), "Evaluation", "UnaryExpression"), "unexpected typeof arguments")
    test, check_ref = branch(check)
    require(condition(test) == f"_{val}_ is a Reference Record", "expected reference guard")
    inner, = block(check_ref)
    unresolved, missing = branch(inner)
    name, (arg,) = operation(positive(unresolved))
    require(name == "IsUnresolvableReference" and reference(arg) == val, "unexpected reference test")
    update = unwrap(load, "SetStep")
    name, (arg,) = operation(checked(update["expr"]))
    require(name == "GetValue" and reference(arg) == variable(update["ref"]) == val, "unexpected read")

    types = {"*undefined*": "Undefined", "*null*": "Null", "a String": "Str(_)", "a Symbol": "Symbol(_)",
             "a Boolean": "Boolean(_)", "a Number": "Number(_)", "a BigInt": "BigInt(_)"}
    arms = []
    for case in cases:
        guard, yes = branch(case)
        lhs, _, ty = condition(guard).partition(" is ")
        require(lhs == f"_{val}_" and ty in types, "unexpected or repeated typeof case")
        arms.append(f"            {types.pop(ty)} => {result(yes)},")
    obj = condition(unwrap(assertion, "AssertStep")["cond"])
    require(not types and obj == f"_{val}_ is an Object", "unjustified Object assertion")
    web = unwrap(unwrap(legacy, "YetStep")["expr"], "YetExpression")
    require(web["str"] == TYPEOF_WEB, "unreviewed host condition")
    slot, = substeps(web["block"])
    marked, exotic = branch(slot)
    require(condition(marked) == f"_{val}_ has an [[IsHTMLDDA]] internal slot", "unexpected web test")
    call, function = branch(callable_)
    require(condition(call) == f"_{val}_ has a [[Call]] internal method", "unexpected method test")
    primitives = "\n".join(arms)
    return f"""// {production}
theorem typeof_json<S>(
    ops: PropertyOps<S>, host: Host, has_call: ℕ → Bool, operand: Eval<S, Target<S, PropertyName<S>>>,
):
    ops.type_of(host, has_call, operand) = {{
        let x <- operand;
        let skip := match x {{
            Located(ref) => ref.is_unresolvable(),
            Immediate(_) => false,
        }};
        if skip {{
            return {result(missing)};
        }}
        let read <- ops.get_value(x);
        match read.value {{
{primitives}
            Object(id) => {{
                let special := match host {{
                    Web(slot) => slot(id),
                    Standard => false,
                }};
                if special {{
                    {result(exotic)}
                }} else if has_call(id) {{
                    {result(function)}
                }} else {{
                    {result(other)}
                }}
            }},
        }}
    }}
{{
    Refl()
}}"""
