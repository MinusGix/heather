"""Check logical assignment directly from ESMeta's parsed branch and call nodes."""
from source import PRODUCTIONS
from structured import block, checked, evaluation_production, operation, reference, require, unwrap, variable


def nonterminal(expr):
    nt = unwrap(expr, "NonterminalLiteral")
    require(nt["ordinal"] is None and not nt["flags"], "unexpected nonterminal modifiers")
    return nt["name"]


def syntax(expr, name, base, prefix=None):
    call = unwrap(expr, "InvokeSyntaxDirectedOperationExpression")
    require(call["name"] == name and nonterminal(call["base"]) == base and call["prefix"] == prefix
            and call["tag"] == {"None": {}}, f"expected {name} of {base}")
    return [reference(arg) for arg in call["args"]]


def let(node, bound):
    stmt = unwrap(node, "LetStep")
    var = variable(stmt["variable"])
    require(var not in bound, f"shadowed binding {var}")
    return var, stmt["expr"]


def guard(node, value):
    """Obtain the keep test independently of the operator spelling."""
    pred = unwrap(node, "IsAreCondition")
    left, = pred["left"]
    if pred["negation"] is True:
        require(reference(left) == value and pred["right"] == [{"UndefinedLiteral": {}}, {"NullLiteral": {}}],
                "expected the two nullish values")
        return "! (read.value == Undefined || read.value == Null)", False
    name, (var,) = operation(left)
    require(pred["negation"] is False and name == "ToBoolean" and reference(var) == value, "expected truthiness")
    rhs, = pred["right"]
    require(rhs in ({"TrueLiteral": {}}, {"FalseLiteral": {}}), "expected Boolean literal")
    neg = "! " if "FalseLiteral" in rhs else ""
    return f"{neg}host.to_boolean(read.value)", True


def positive(node):
    test = unwrap(node, "IsAreCondition")
    require(test["negation"] is False and test["right"] == [{"TrueLiteral": {}}], "expected is true")
    item, = test["left"]
    return item


def assignment_witness(algorithm, parsed, grammar):
    production = evaluation_production(parsed["head"], grammar)
    require(production == algorithm.production, f"unexpected production {production}")
    lhs, _, rhs = production.split(" : ")[1].split()
    first, get, stop, choose, put, ret = block(parsed["body"], anchors=True)
    ref, expr = let(first, ())
    require(not syntax(checked(expr), "Evaluation", lhs), "unexpected LHS arguments")
    val, expr = let(get, (ref,))
    name, (target,) = operation(checked(expr))
    require(name == "GetValue" and reference(target) == ref, "expected a read of the left reference")

    early = unwrap(stop, "IfStep")
    test, host = guard(early["cond"], val)
    saved = unwrap(early["thenStep"], "ReturnStep")
    require(early["elseStep"] is None and reference(saved["expr"]) == val, "expected return of the left value")

    branch = unwrap(choose, "IfStep")
    both = unwrap(branch["cond"], "CompoundCondition")
    name, (arg,) = operation(positive(both["left"]))
    require(both["op"] == {"And": {}} and name == "IsAnonymousFunctionDefinition" and nonterminal(arg) == rhs,
            "expected anonymous RHS and identifier LHS")
    require(not syntax(positive(both["right"]), "IsIdentifierRef", lhs), "unexpected identifier test arguments")

    string, named = block(branch["thenStep"])
    ident, expr = let(string, (ref, val))
    require(not syntax(expr, "StringValue", lhs, "the"), "unexpected name arguments")
    dest, expr = let(named, (ref, val, ident))
    require(syntax(checked(expr), "NamedEvaluation", rhs) == [ident], "unexpected inferred name")

    ordinary, read = block(branch["elseStep"])
    other, expr = let(ordinary, (ref, val))
    require(not syntax(checked(expr), "Evaluation", rhs), "unexpected RHS arguments")
    result, expr = let(read, (ref, val, other))
    name, (src,) = operation(checked(expr))
    require(result == dest and name == "GetValue" and reference(src) == other, "expected a read of the RHS")
    write, args = operation(checked(unwrap(put, "PerformStep")["expr"]))
    require(write == "PutValue" and list(map(reference, args)) == [ref, result], "write must reuse the left reference")
    require(reference(unwrap(ret, "ReturnStep")["expr"]) == result, "expected return of the RHS value")

    # Compare whole actions. Spell out the branch join, evaluation, read
    # and write here, independently of the direct reader's for_target.
    method = PRODUCTIONS[algorithm.clause][production]
    param, arg = ("host: Host, ", "host, ") if host else ("", "")
    return f"""// {production}
theorem {method}_agrees<S, R, K>(
    {param}ops: AssignmentOps<S, R, K>,
    left: LeftHand<S, R>,
    right: RightHand<S>,
):
    ops.{method}({arg}left, right) = left.evaluate.bind(λ original =>
        ops.get_value(original).bind(λ read =>
            if {test} {{
                Eval::pure(read.value)
            }} else {{
                let action := match (right, left.identifier) {{
                    (Anonymous(allocate), Some(id)) => allocate(Some(id)).map(Object),
                    _ => right.operand().bind(λ r => r.get_value()),
                }};
                action.bind(λ v => ops.put_value(read.reference, v).bind(λ _ => Eval::pure(v)))
            }}
        )
    )
{{
    Refl()
}}"""
