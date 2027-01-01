"""Independent equations for the String iterator from ESMeta's nested loop."""
from arguments_tree import intrinsic
from structured import require
from tree_patterns import assign, binary, bit, let, node, op, project, read, returns, steps, variable


def pattern():
    text, pos = read("s"), read("position")
    following = node("BinaryExpression", left=pos, op=node("Add"), right=read("cp", "CodeUnitCount"))
    item = node("SubstringExpression", expr=text, to=read("nextIndex"), **{"from": pos})
    result = op("CreateIteratorResultObject", read("resultString"), bit("done"))
    loop = steps(
        let("cp", op("CodePointAt", text, pos)),
        let("nextIndex", following),
        let("resultString", item),
        assign("position", read("nextIndex")),
        node("PerformStep", expr=op("? GeneratorYield", result)),
    )
    body = steps(
        let("len", node("LengthExpression", expr=text)),
        let("position", node("DecimalMathValueLiteral", n=0)),
        node("RepeatStep", cond=node("While", cond=binary(pos, "LessThan", read("len"))), body=loop),
        returns(op("NormalCompletion", node("EnumLiteral", name="unused"))),
    )
    brand = node("StringLiteral", s="%StringIteratorPrototype%", form=node("SyntaxLiteral"))
    return steps(
        let("O", node("ThisLiteral", hasArticle=True)),
        node("PerformStep", expr=op("? RequireObjectCoercible", read("O"))),
        let("s", op("? ToString", read("O"))),
        let("closure", node("AbstractClosureExpression", params=[], captured=[variable("s")], body=body)),
        returns(op("CreateIteratorFromClosure", read("closure"), brand, intrinsic("StringIteratorPrototype"))),
    )


def witness(body, prose):
    require(not prose, "unexpected String iterator prose")
    captured = project(body, pattern())
    return """namespace Generator {
    theorem esmeta_string_start(text: JSString): string_body(text).capture = 0 { Refl() }

    theorem esmeta_string_step(text: JSString, i: ℕ):
        string_body(text).step(i) = if valid: i < text.value.len() {
            let j := i + UTF16::at_index(text, i, valid).count;
            YieldValue(Str(substring(text, i, j)), @done, λ message => match message {
                Ok(_) => Ok(j),
                Err(exit) => Err(exit),
            })
        } else {
            End(Completion::normal(UnusedResult))
        }
    {
        Refl()
    }

    theorem esmeta_string_iterator<X>(
        vm: Calls<Heap<ℕ, X>>, key: ℕ, fmt: DecimalFormat, proto: ℕ, x: Value,
    ): string_iterator(vm, key, fmt, proto, x) =
        vm.require_object_coercible(x).bind(λ _ => vm.to_string(key, fmt, x).bind(λ text =>
            create<ℕ, X>(string_body(text), Some(JSString::ascii("%StringIteratorPrototype%")), proto, None)))
    {
        Refl()
    }
}""".replace("@done", captured["done"])
