"""Order comparisons recovered from ESMeta operation and Evaluation nodes."""
from property_tree import Steps
from reference_tree import reference_steps
from structured import checked, evaluation_production, operation, reference, require, unwrap


def order_steps(name, body, prose):
    expected = ["_x_ and _y_ are finite"] if name == "Number::lessThan" else []
    require(prose == expected, "unexpected unparsed numeric condition")
    steps = reference_steps(body)
    if name != "IsLessThan":
        return steps
    # The JSON nodes expand a shared predicate and lose the spelling
    # of the second conjunction. Restore only these two exact clauses.
    spellings = {
        "1. Assert: _nx_ is a BigInt and _ny_ is a Number, or if _nx_ is a Number and _ny_ is a BigInt.":
        "1. Assert: _nx_ is a BigInt and _ny_ is a Number, or _nx_ is a Number and _ny_ is a BigInt.",
        "1. If _nx_ is *NaN* or _ny_ is *NaN*, return *undefined*.":
        "1. If _nx_ or _ny_ is *NaN*, return *undefined*.",
    }
    return tuple(spellings.get(s, s) for s in steps)


def order_witness(algorithm, parsed, grammar):
    production = evaluation_production(parsed["head"], grammar)
    require(algorithm.production == production, "unexpected relational expression")
    method = {"<": "lt", ">": "gt", "<=": "le", ">=": "ge"}[algorithm.name]
    reader = Steps(parsed["body"])
    left = reader.read("RelationalExpression")
    right = reader.read("ShiftExpression")
    result, expr = reader.bind()
    name, (x, y, flag) = operation(checked(expr))
    require(name == "IsLessThan" and {reference(x), reference(y)} == {left, right},
            "expected comparison of both read values")
    values = {left: "x", right: "y"}
    yes, no, missing = {"TrueLiteral": {}}, {"FalseLiteral": {}}, {"UndefinedLiteral": {}}
    require(flag in (yes, no), "expected Boolean conversion order")
    args = f"{values[reference(x)]}, {values[reference(y)]}, {'true' if flag == yes else 'false'}"
    test, then = reader.guard("IsAreCondition")
    res, = test["left"]
    require(reference(res) == result and test["negation"] is False and unwrap(then, "ReturnStep")["expr"] == no,
            "expected false for the unordered result")
    final = reader.result()
    if test["right"] == [missing]:
        require(reference(final) == result, "expected comparison result")
        bit = "b"
    else:
        require(test["right"] == [yes, missing] and final == yes, "expected true only for an ordered false")
        bit = "! b"
    require(not reader.steps, "unexpected trailing comparison steps")
    compare = (f"vm.is_less_than(symbol, policy, {args}).map("
               f"λ r => Boolean(match r {{ None => false, Some(b) => {bit} }}))")
    return f"""// {production}
theorem {method}_json<S>(vm: Calls<S>, symbol: ℕ, policy: NumericText::Policy, l, r: Operand<S>, s: S):
    vm.{method}(symbol, policy, l, r).run(s) = {{
        let (a, t) := l.read().run(s);
        match a {{
            Err(e) => (Err(e), t),
            Ok(x) => {{
                let (b, u) := r.read().run(t);
                match b {{
                    Err(e) => (Err(e), u),
                    Ok(y) => {compare}.run(u),
                }}
            }},
        }}
    }}
{{
    Operand::both_step(l, r, λ x y => {compare}, s)
}}"""
