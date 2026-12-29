"""Recover the released steps, including the two disputed ! sites."""
from assignment_tree import positive
from loose import LABEL
from object_tree import condition
from property_tree import Steps
from reference_tree import reference_steps
from source import PRODUCTIONS
from structured import checked, evaluation_production, operation, reference, require, substeps, unwrap, variable


def web_branch(node):
    """Conjunction with three terms and the HTMLDDA internal slot."""
    def part(expr):
        if "HasFieldCondition" not in expr:
            return condition(expr)
        test = unwrap(expr, "HasFieldCondition")
        field, = test["field"]
        name = unwrap(field, "FieldLiteral")["name"]
        require(test["form"] == {"InternalSlot": {}} and test["negation"] is False and test["tyOpt"] is None,
                "expected a positive slot test")
        return f"_{variable(test['ref'])}_ has an [[{name}]] internal slot"

    branch = unwrap(node, "IfStep")
    first = unwrap(branch["cond"], "CompoundCondition")
    rest = unwrap(first["right"], "CompoundCondition")
    require(first["op"] == rest["op"] == {"And": {}} and branch["elseStep"] is None,
            "expected three conjuncts")
    require(unwrap(branch["thenStep"], "ReturnStep")["expr"] == {"TrueLiteral": {}}, "expected return true")
    a, b, c = map(part, (first["left"], rest["left"], rest["right"]))
    return f"  1. If {a}, {b}, and {c}, return *true*."


def loose_steps(body, prose, web_host):
    expected = f"{LABEL} If {web_host}, then"
    require(prose == [expected], "expected exactly one unparsed web condition")

    def optional(yet):
        require(yet["str"] == expected, "unrecognized optional step")
        yield "1. " + yet["str"]
        yield from (web_branch(s) for s in substeps(yet["block"]))

    return reference_steps(body, optional=optional)


def loose_witness(algorithm, parsed, grammar):
    production = evaluation_production(parsed["head"], grammar)
    require(production == algorithm.production, "unexpected equality expression")
    method = PRODUCTIONS[algorithm.clause][production]
    reader = Steps(parsed["body"])
    left = reader.read("EqualityExpression")
    right = reader.read("RelationalExpression")
    if "LetStep" in reader.steps[0]:
        var, expr = reader.bind()
        guard = unwrap(reader.take(), "IfStep")
        require(guard["elseStep"] is None and reference(positive(guard["cond"])) == var,
                "expected a test of the comparison")
        require(unwrap(guard["thenStep"], "ReturnStep")["expr"] == {"FalseLiteral": {}}
                and reader.result() == {"TrueLiteral": {}}, "expected a Boolean negation")
        result = "! b"
    else:
        expr = reader.result()
        result = "b"
    name, (first, second) = operation(checked(expr))
    require(name == "IsLooselyEqual" and not reader.steps, "expected a final loose comparison")
    names = {left: "x", right: "y"}
    args = f"{names[reference(first)]}, {names[reference(second)]}"
    compare = f"vm.loosely_equal(host, symbol, policy, {args}).map(λ b => Boolean({result}))"
    return f"""// {production}
theorem {method}_json<S>(
    vm: Calls<S>, host: Host, symbol: ℕ, policy: NumericText::Policy, l, r: Operand<S>, s: S,
):
    vm.{method}(host, symbol, policy, l, r).run(s) = {{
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
