"""Build property and membership equations from structured Evaluation nodes."""
from assignment_tree import let, syntax
from object_tree import access
from structured import block, checked, evaluation_production, operation, reference, require, unwrap


class Steps:
    def __init__(self, body):
        self.steps = block(body)
        self.bound = set()

    def take(self):
        require(self.steps, "missing evaluation step")
        return self.steps.pop(0)

    def bind(self):
        name, expr = let(self.take(), self.bound)
        self.bound.add(name)
        return name, expr

    def spelling(self):
        name, expr = self.bind()
        require(not syntax(expr, "StringValue", "PrivateIdentifier", "the"), "unexpected spelling argument")
        return name

    def read(self, node):
        ref, expr = self.bind()
        require(not syntax(checked(expr), "Evaluation", node), "unexpected evaluation argument")
        value, expr = self.bind()
        name, (arg,) = operation(checked(expr))
        require(name == "GetValue" and reference(arg) == ref, "expected a read of the preceding reference")
        return value

    def guard(self, kind):
        branch = unwrap(self.take(), "IfStep")
        require(branch["elseStep"] is None, "unexpected alternative")
        return unwrap(branch["cond"], kind), branch["thenStep"]

    def result(self):
        return unwrap(self.take(), "ReturnStep")["expr"]


def member(reader, lhs, suffix):
    base = reader.read(lhs)
    name = lhs.removesuffix("Expression").lower()
    if suffix == "PrivateIdentifier":
        field = reader.spelling()
        op, args = operation(reader.result())
        require(op == "MakePrivateReference" and list(map(reference, args)) == [base, field],
                "unexpected private reference")
        return f"""theorem {name}_private_json<X>(
    id: PrivateIdentifier<PrivateHeap<X>>, vm: Calls<PrivateHeap<X>>, base: Operand<PrivateHeap<X>>, s: PrivateHeap<X>,
):
    id.{name}_private(vm, base).run(s) =
    base.read().bind(λ v => Eval::mk(λ t => (Ok(id.make(vm, v, t)), t))).run(s)
{{
    base.bind_read(λ v => Eval::mk(λ t => (Ok(id.make(vm, v, t)), t)), s)
}}"""
    strict, expr = reader.bind()
    op, (current,) = operation(expr)
    desc = unwrap(current, "ThisParseNodeLiteral")["desc"]
    require(op == "IsStrict" and unwrap(desc, "NonterminalLiteral") ==
            {"ordinal": None, "name": lhs, "flags": [], "hasArticle": False}, "unexpected strictness source")
    result = reader.result()
    computed = suffix == "Expression"
    op, (obj, node, mode) = operation(checked(result) if computed else result)
    require((reference(obj), reference(mode)) == (base, strict), "unexpected base or strictness")
    require(unwrap(node, "NonterminalLiteral") ==
            {"ordinal": None, "name": suffix, "flags": [], "hasArticle": False}, "unexpected key source")
    if computed:
        require(op == "EvaluatePropertyAccessWithExpressionKey", "expected computed access")
        return f"""theorem {name}_computed_json<S>(
    base, index: Operand<S>, code: Strict::Code, convert: Value → Eval<S, PropertyKey>, s: S,
):
    RefRecord::{name}_computed(base, index, code, convert).run(s) =
    base.read().bind(λ v => RefRecord::computed(v, index, Strict::is_strict(code), convert)).run(s)
{{
    base.bind_read(λ v => RefRecord::computed(v, index, Strict::is_strict(code), convert), s)
}}"""
    require(op == "EvaluatePropertyAccessWithIdentifierKey", "expected named access")
    return f"""theorem {name}_named_json<S>(base: Operand<S>, key: JSString, code: Strict::Code, s: S):
    RefRecord::{name}_named(base, key, code).run(s) =
    base.read().map(λ v => RefRecord::named(v, key, Strict::is_strict(code))).run(s)
{{
    base.bind_read(λ v => Eval::pure(RefRecord::named<S>(v, key, Strict::is_strict(code))), s)
}}"""


def membership(reader, left):
    private = left == "PrivateIdentifier"
    key = reader.spelling() if private else reader.read(left)
    obj = reader.read("ShiftExpression")
    test, refusal = reader.guard("TypeCheckCondition")
    require(test["ty"] == ["an Object"] and test["negation"] is True and reference(test["expr"]) == obj,
            "expected a non-object test of the right operand")
    require(unwrap(refusal, "ThrowStep") == {"name": "TypeError"}, "expected TypeError")
    if not private:
        op, (target, expr) = operation(checked(reader.result()))
        inner, (arg,) = operation(checked(expr))
        require(op == "HasProperty" and reference(target) == obj
                and inner == "ToPropertyKey" and reference(arg) == key, "unexpected public membership arguments")
        return """theorem public_in_json<S>(
    vm: Calls<S>, symbol: ℕ, digits: DecimalFormat, left, right: Operand<S>, s: S,
):
    vm.contains(symbol, digits, left, right).run(s) = {
        let (a, t) := left.read().run(s);
        match a {
            Err(e) => (Err(e), t),
            Ok(name) => {
                let (b, u) := right.read().run(t);
                match b {
                    Err(e) => (Err(e), u),
                    Ok(value) => (match value {
                        Object(obj) => vm.to_property_key(symbol, digits, name).bind(vm.ops.has_property(obj)),
                        _ => vm.ops.error(TypeError),
                    }).run(u),
                }
            },
        }
    }
{
    let next := λ (name, value: Value) => match value {
        Object(obj) => vm.to_property_key(symbol, digits, name).bind(vm.ops.has_property(obj)),
        _ => vm.ops.error(TypeError),
    };
    left.both_step(right, next, s)
}"""
    env, expr = reader.bind()
    require(access(unwrap(expr, "ReferenceExpression")["ref"]) == "the running execution context's PrivateEnvironment",
            "expected the current private environment")
    test = unwrap(unwrap(reader.take(), "AssertStep")["cond"], "IsAreCondition")
    local, = test["left"]
    require(reference(local) == env and test["negation"] is True and test["right"] == [{"NullLiteral": {}}],
            "expected the non-null private environment assertion")
    name, expr = reader.bind()
    op, args = operation(expr)
    require(op == "ResolvePrivateIdentifier" and list(map(reference, args)) == [env, key], "unexpected resolution")
    test, missing = reader.guard("IsAreCondition")
    call, = test["left"]
    op, args = operation(call)
    require(op == "PrivateElementFind" and list(map(reference, args)) == [obj, name]
            and test["negation"] is False and test["right"] == [{"EnumLiteral": {"name": "empty"}}],
            "expected absence of the resolved private element")
    require(unwrap(missing, "ReturnStep")["expr"] == {"FalseLiteral": {}} and reader.result() == {"TrueLiteral": {}},
            "unexpected private membership result")
    return """theorem private_in_json<X>(
    id: PrivateIdentifier<PrivateHeap<X>>, ops: PropertyOps<PrivateHeap<X>>, right: Operand<PrivateHeap<X>>, s: PrivateHeap<X>,
):
    id.has(ops, right).run(s) = right.read().bind(λ value => match value {
        Object(obj) => Eval::mk(λ t =>
            (Ok(PrivateElement::find(t.extra.elements(obj), id.resolve(t)).is_some()), t)),
        _ => ops.error(TypeError),
    }).run(s)
{
    right.bind_read(λ value => match value {
        Object(obj) => Eval::mk(λ t =>
            (Ok(PrivateElement::find(t.extra.elements(obj), id.resolve(t)).is_some()), t)),
        _ => ops.error(TypeError),
    }, s)
}"""


def property_witness(algorithm, parsed, grammar):
    production = evaluation_production(parsed["head"], grammar)
    reader = Steps(parsed["body"])
    lhs, rhs = production.split(" : ")
    if lhs == "RelationalExpression":
        require(rhs.startswith("[+In] "), "missing In grammar guard")
        production = production.replace(" : [+In] ", " : ")
        proof = membership(reader, rhs.split()[1])
    else:
        require(lhs in ("MemberExpression", "CallExpression"), "unexpected property expression")
        proof = member(reader, lhs, rhs.split()[2])
    require(production == algorithm.production, f"unexpected production {production}")
    require(not reader.steps, "unconsumed property steps")
    return f"// {production}\n{proof}"
