"""Check exceptional arithmetic directly from ESMeta's expression trees.

Substitute let-bound terms as we walk the tree. The ecmarkup reader
retains let bindings and has its own parser and path checks.
"""
from arithmetic_tree import term
from partial_arithmetic import NAMES
from structured import block, reference, require, unwrap, variable


def conversion(node, name):
    data = unwrap(node, "ConversionExpression")
    require(data["op"] == {name: {}} and data["form"] == {"SyntaxLiteral": {}},
            f"expected a {name} conversion")
    return data["expr"]


def comparison(node, ints):
    if "CompoundCondition" in node:
        data = unwrap(node, "CompoundCondition")
        require(data["op"] == {"And": {}}, "expected a conjunction")
        a, _ = comparison(data["left"], ints)
        b, _ = comparison(data["right"], ints)
        # Failure of a conjunction excludes neither individual condition.
        return f"({a} && {b})", None
    data = unwrap(node, "BinaryCondition")
    lhs = reference(data["left"])
    require(lhs in ints and data["right"] == {"BigIntLiteral": {"bigInt": 0}}
            and type(data["right"]["BigIntLiteral"]["bigInt"]) is int, "expected a BigInt zero test")
    if data["op"] == {"Eq": {}}:
        return f"{ints[lhs]} == OfNat(0)", ("nonzero", lhs)
    require(data["op"] == {"LessThan": {}}, "unsupported BigInt comparison")
    return f"{ints[lhs]} < OfNat(0)", ("natural", lhs)


def quotient(node, ints, facts):
    expr = unwrap(node, "BinaryExpression")
    require(expr["op"] == {"Div": {}}, "expected mathematical division")
    x, y = (reference(conversion(expr[k], "ToMath")) for k in ("left", "right"))
    require(x in ints and y in ints and ("nonzero", y) in facts, "expected a guarded BigInt ratio")
    return f"Rat::mul(Rat::of_int({ints[x]}), Rat::recip(Rat::of_int({ints[y]})))"


def integer(node, ints, ratios, facts):
    if "ConversionExpression" in node:
        expr = unwrap(conversion(node, "ToBigInt"), "MathFuncExpression")
        require(expr["op"] == {"Truncate": {}} and len(expr["args"]) == 1, "expected truncate")
        name = reference(expr["args"][0])
        require(name in ratios, "truncate must take a rational")
        return f"JSIndex::truncate({ratios[name]})"
    if "MathOpExpression" in node:
        expr = unwrap(node, "MathOpExpression")
        require(expr["op"] == {"Pow": {}} and len(expr["args"]) == 2, "expected a power")
        base, power = map(reference, expr["args"])
        require(base in ints and power in ints and ("natural", power) in facts, "expected a natural exponent")
        return f"{ints[base]} ^ Int::nat_abs({ints[power]})"
    return term(node, ints)


def witness(rule, body):
    method = NAMES[rule.name.removeprefix("BigInt::")]
    ints = {original.strip("_"): canonical.strip("_") for original, canonical in rule.parameters}
    args = ", ".join(ints.values())
    ratios, facts = {}, set()

    def outcome(node):
        if "ThrowStep" in node:
            error = unwrap(node, "ThrowStep")["name"]
            require(error in ("TypeError", "RangeError"), "unexpected BigInt exception")
            return f"ops.error({error})"
        require(not rule.header.endswith("): a throw completion"), "throw-only operation returned")
        value = integer(unwrap(node, "ReturnStep")["expr"], ints, ratios, facts)
        return f"Eval::pure({value})"

    *steps, last = block(body)
    guards = []
    for item in steps:
        if "LetStep" in item:
            step = unwrap(item, "LetStep")
            name = variable(step["variable"])
            require(name not in ratios and name not in ints, "shadowed arithmetic binding")
            expr = step["expr"]
            if "BinaryExpression" in expr and expr["BinaryExpression"]["op"] == {"Div": {}}:
                ratios[name] = quotient(expr, ints, facts)
            else:
                ints[name] = integer(expr, ints, ratios, facts)
        else:
            step = unwrap(item, "IfStep")
            require(step["elseStep"] is None, "unexpected arithmetic alternative")
            condition, fact = comparison(step["cond"], ints)
            guards.append((condition, outcome(step["thenStep"])))
            if fact:
                facts.add(fact)

    result = outcome(last)
    for test, early in reversed(guards):
        result = f"if {test} {{ {early} }} else {{ {result} }}"
    return f"""theorem ESMeta::bigint_{method}<S>(ops: PropertyOps<S>, {args}: ℤ):
    JSBigInt::{method}(ops, {args}) = ({result})
{{ Refl() }}"""
