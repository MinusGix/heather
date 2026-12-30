"""Check DataView step trees before projecting the observable branches."""
from creation_tree import steps
from source import VIEW_BUFFER, VIEW_LENGTH, VIEW_OFFSET, VIEW_OUT, VIEW_RECORD, VIEW_SIZE
from structured import block, operation, require, unwrap
from view_emit import ORDERS, signature


def check(rule, body, prose):
    require(not prose, f"{rule.name}: unexpected unparsed fragment")
    for i, (actual, expected) in enumerate(zip(steps(body, prose), rule.steps, strict=True), 1):
        if rule.clause == VIEW_OUT and i == 6:
            require(actual == "1. Assert: _bufferByteLength_ is a math value." and
                    expected == "1. Assert: _bufferByteLength_ is a non-negative integer.",
                    "unexpected cached length assertion")
            print("IsViewOutOfBounds: ESMeta also widens the cached length assertion to a math value.")
        else:
            require(actual == expected, f"{rule.name} step {i}: got {actual!r}, expected {expected!r}")


def projection(key, body):
    nodes = block(body)
    if key == VIEW_RECORD:
        return """if buffer.is_detached() { Some((ViewWitness::mk(view, buffer, None), events)) } else {
        let observed <- buffer.byte_length(order, agent, events, pick);
        Some((ViewWitness::mk(view, buffer, Some(observed.fst)), observed.snd))
    }"""
    if key == VIEW_OUT:
        tests = unwrap(unwrap(nodes[-2], "IfStep")["cond"], "CompoundCondition")
        require(tests["op"] == {"Or": {}} and
                all(unwrap(tests[side], "BinaryCondition")["op"] == {"GreaterThan": {}} for side in ("left", "right")),
                "unexpected bounds tests")
        return """if w.buffer.is_detached() {
        if w.cached.is_none() { Some(true) } else { None }
    } else {
        let n <- w.cached;
        Some(n < w.view.offset || n < (match w.view.length { None => n, Some(m) => w.view.offset + m }))
    }"""
    if key == VIEW_LENGTH:
        sub = unwrap(unwrap(nodes[-1], "ReturnStep")["expr"], "BinaryExpression")
        require(sub["op"] == {"Sub": {}}, "expected length minus offset")
        return """{
        let bad <- w.out_of_bounds();
        if bad { None } else {
            match w.view.length {
                Some(n) => Some(n),
                None => if w.buffer.is_fixed() { None } else { w.cached.map(λ n => n - w.view.offset) },
            }
        }
    }"""
    if key == VIEW_BUFFER:
        return "m.branded(receiver, λ obj => Eval::pure(Some(Object(obj.buffer))))"
    if key in (VIEW_SIZE, VIEW_OFFSET):
        name, args = operation(unwrap(nodes[3], "LetStep")["expr"])
        require(name == "MakeDataViewWithBufferWitnessRecord" and len(args) == 2, "expected a witness call")
        order = ORDERS["~" + unwrap(args[1], "EnumLiteral")["name"] + "~"]
        error = unwrap(unwrap(nodes[4], "IfStep")["thenStep"], "ThrowStep")["name"]
        result = ("r.byte_length().map(Views::size)" if key == VIEW_SIZE else "Some(Views::size(v.offset))")
        return f"""m.branded(receiver, λ v => m.observe(v, {order}, λ r => match r.out_of_bounds() {{
        None => Eval::pure(None), Some(true) => m.vm.ops.error({error}), Some(false) => Eval::pure({result}),
    }}))"""
    raise ValueError(f"unknown view clause {key}")


def witness(rule, body, prose):
    check(rule, body, prose)
    owner, name, generic, params, _, args = signature(rule.clause)
    value = projection(rule.clause, body)
    return f"""theorem ESMeta::{owner}_{name}_agrees{generic}({params}):
    {owner}::{name}({args}) = {value}
{{
    Refl()
}}"""
