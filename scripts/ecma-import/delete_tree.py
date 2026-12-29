"""Lower delete directly from ESMeta's Evaluation tree, including both error paths."""
from assignment_tree import let, syntax
from object_tree import access, condition, expression
from structured import block, checked, evaluation_production, reference, require, unwrap


def branch(node, expected):
    data = unwrap(node, "IfStep")
    require(data["elseStep"] is None and condition(data["cond"]) == expected, f"expected {expected}")
    return data["thenStep"]


def assertion(node, expected):
    require(condition(unwrap(node, "AssertStep")["cond"]) == expected, f"expected assertion of {expected}")


def boolean(node):
    literal = unwrap(node, "ReturnStep")["expr"]
    require(literal in ({"TrueLiteral": {}}, {"FalseLiteral": {}}), "expected Boolean return")
    return "true" if "TrueLiteral" in literal else "false"


def error(node):
    name = unwrap(node, "ThrowStep")["name"]
    require(name in ("TypeError", "ReferenceError"), "unrecognized error")
    return "ops.error(" + name + ")"


def method(expr, owner, operation, key):
    call = unwrap(checked(expr), "InvokeMethodExpression")
    arg, = call["args"]
    require(call["tag"] == {"AfterCall": {"c": "effects"}} and access(call["access"]) == f"_{owner}_.{operation}"
            and expression(arg) == key, f"expected {operation} on {owner} with {key}")


def delete_witness(algorithm, parsed, grammar):
    production = evaluation_production(parsed["head"], grammar)
    require(production == algorithm.production, f"unexpected production {production}")
    first, direct, unbound, prop, base, environment, last = block(parsed["body"])
    target, expr = let(first, ())
    require(not syntax(checked(expr), "Evaluation", "UnaryExpression"), "unexpected delete arguments")
    ref = f"_{target}_"
    name, strict = ref + ".[[ReferencedName]]", ref + ".[[Strict]]"
    value = boolean(branch(direct, f"{ref} is not a Reference Record"))
    sloppy, returned = block(branch(unbound, f"IsUnresolvableReference({ref}) is *true*"))
    assertion(sloppy, f"{strict} is *false*")
    missing = boolean(returned)

    member = branch(prop, f"IsPropertyReference({ref}) is *true*")
    public, special, obj, resolve, remove, refuse, done = block(member, anchors=True)
    entries = unwrap(unwrap(member, "BlockStep")["block"], "StepBlock")["steps"]
    require([unwrap(s, "SubStep")["directive"] for s in entries] ==
            [None, None, {"Directive": {"name": "id", "values": ["step-delete-operator-toobject"]}}, None,
             None, None, None], "unexpected delete directive")
    assertion(public, f"IsPrivateReference({ref}) is *false*")
    super_error = error(branch(special, f"IsSuperReference({ref}) is *true*"))
    owner, read = let(obj, (target,))
    require(expression(read) == f"? ToObject({ref}.[[Base]])", "unexpected base")
    edit, = block(branch(resolve, f"{name} is not a property key"))
    field = unwrap(edit, "SetStep")
    require(access(field["ref"]) == name and expression(field["expr"]) == f"? ToPropertyKey({name})",
            "expected conversion of the referenced name")
    status, call = let(remove, (target, owner))
    method(call, owner, "[[Delete]]", name)
    failure = error(branch(refuse, f"_{status}_ is *false* and {strict} is *true*"))
    require(reference(unwrap(done, "ReturnStep")["expr"]) == status, "expected deletion status")

    env, env_read = let(base, (target, owner, status))
    require(expression(env_read) == f"{ref}.[[Base]]", "unexpected environment")
    assertion(environment, f"_{env}_ is an Environment Record")
    method(unwrap(last, "ReturnStep")["expr"], env, "DeleteBinding", name)
    return f"""// {production}
theorem delete_json<S>(ops: PropertyOps<S>, remove: Deletion<S>, input: Eval<S, DeleteTarget<S>>):
    ops.delete(remove, input) = {{
        let target <- input;
        match target {{
            NonReference(_) => Eval::pure({value}),
            MissingName(_) => Eval::pure({missing}),
            ScopedName(env, name) => env.delete_binding(name),
            Member(ref) => {{
                if let Some(_) := ref.this_value {{
                    return {super_error};
                }}
                let obj <- ops.to_object(ref.base);
                let key <- match ref.name {{
                    Key(k) => Eval::pure(k),
                    Pending(convert) => convert,
                }};
                let status <- remove(obj, key);
                if ! status && ref.strict {{ {failure} }} else {{ Eval::pure(status) }}
            }},
        }}
    }}
{{
    Refl()
}}"""
