"""Read both SuperProperty Evaluation trees from structured ESMeta calls."""
from assignment_tree import let, syntax
from object_tree import access
from structured import block, checked, evaluation_production, operation, reference, require, unwrap


def super_witness(algorithm, parsed, grammar):
    production = evaluation_production(parsed["head"], grammar)
    require(production == algorithm.production, f"unexpected production {production}")
    computed = algorithm.name == "super[]"
    steps = block(parsed["body"])
    if computed:
        env, this, index, read, mode, note, result = steps
    else:
        env, this, index, mode, result = steps

    names = set()

    def bind(step):
        name, expr = let(step, names)
        names.add(name)
        return name, expr

    owner, lookup = bind(env)
    require(operation(lookup) == ("GetThisEnvironment", []), "expected this lookup")
    receiver, load = bind(this)
    call = unwrap(checked(load), "InvokeMethodExpression")
    require(not call["args"] and call["tag"] == {"None": {}}
            and access(call["access"]) == f"_{owner}_.GetThisBinding", "unexpected receiver read")
    local, expr = bind(index)
    if computed:
        require(not syntax(checked(expr), "Evaluation", "Expression"), "unexpected index arguments")
        key, get = bind(read)
        op, (arg,) = operation(checked(get))
        require(op == "GetValue" and reference(arg) == local, "expected read of computed index")
    else:
        require(not syntax(expr, "StringValue", "IdentifierName", "the"), "expected identifier string")
        key = local

    strict, check = bind(mode)
    op, (arg,) = operation(check)
    current = unwrap(arg, "ThisParseNodeLiteral")["desc"]
    require(op == "IsStrict" and unwrap(current, "NonterminalLiteral") ==
            {"ordinal": None, "name": "SuperProperty", "flags": [], "hasArticle": False},
            "unexpected strictness source")
    if computed:
        require(unwrap(note, "NoteStep")["note"] ==
                f"In most cases, ToPropertyKey will be performed on _{key}_ immediately after this step. "
                "However, in the case of `super[b] = c`, it will not be performed until after evaluation of `c`.",
                "unexpected note on key conversion")
    op, args = operation(unwrap(result, "ReturnStep")["expr"])
    require(op == "MakeSuperPropertyReference" and list(map(reference, args)) == [receiver, key, strict],
            "unexpected super reference construction")
    if not computed:
        return f"""// {production}
theorem super_named_json<S>(ctx: SuperContext<S>, ops: PropertyOps<S>, name: JSString, code: Strict::Code):
    ctx.named(ops, name, code) = ctx.this_value(ops).bind(
        λ receiver => Eval::mk(λ s => (Ok(ctx.make(receiver, Key(StringKey(name)), Strict::is_strict(code), s)), s))
    )
{{
    Refl()
}}"""
    return f"""// {production}
theorem super_computed_json<S>(
    ctx: SuperContext<S>, ops: PropertyOps<S>, index: Operand<S>, code: Strict::Code,
    convert: Value → Eval<S, PropertyKey>, s: S,
):
    ctx.computed(ops, index, code, convert).run(s) = {{
        let receiver <- ctx.this_value(ops);
        let value <- index.read();
        Eval::mk(λ t => (Ok(ctx.make(receiver, PropertyName::of_value(value, convert), Strict::is_strict(code), t)), t))
    }}.run(s)
{{
    let make := λ (receiver, value: Value) => Eval::mk<S, Property<PropertyName<S>>>(
        λ t => (Ok(ctx.make(receiver, PropertyName::of_value(value, convert), Strict::is_strict(code), t)), t)
    );
    apply Eval::then_eq(
        ctx.this_value(ops),
        λ obj => index.bind(λ ref => ref.get_value().bind(make(obj))),
        λ obj => index.read().bind(make(obj)),
        s,
    );
    λ obj t => index.bind_read(make(obj), t)
}}"""
