"""Read ResolveBinding and InitializeReferencedBinding from ESMeta JSON."""
import tree_patterns as t
from structured import require
from tree_patterns import node, read

STRICT = "Let _strict_ be IsStrict(the syntactic production that is being evaluated)."


def environment(local):
    return node("AssertStep", cond=node("TypeCheckCondition", expr=read(local), negation=False,
                                        ty=["an Environment Record"]))


def witness(rule, body, prose):
    if rule.name == "ResolveBinding":
        require(prose == [STRICT], "expected the current production's strictness test")
        missing = t.predicate(read("env"), "Present", negative=True)
        undefined = t.pair(read("env"), node("UndefinedLiteral"))
        lexical = node("Access", base=node("RunningExecutionContext"), name="LexicalEnvironment",
                       kind=node("Component", hasPostfix=False), form=node("Apo", desc=None))
        t.project(body, t.steps(
            t.guard(t.compound(missing, "Or", undefined),
                    t.steps(t.assign("env", node("ReferenceExpression", ref=lexical)))),
            environment("env"),
            node("YetStep", expr=node("YetExpression", str=STRICT, block=None)),
            t.returns(t.op("? GetIdentifierReference", read("env"), read("name"), read("strict"))),
        ))
        return """theorem ESMeta::resolve<S>(
    current: Binding::Chain<S>, name: JSString, start: Binding::Start<S>, node: Strict::Code, global: S → ℕ,
):
    let chosen := match start {
        Omitted => current,
        ExplicitUndefined => current,
        From(env) => env,
    };
    Binding::resolve(current, name, start, node, global) =
        RefRecord::identifier([chosen.head, ..chosen.outer], name, Strict::is_strict(node), global)
{
    match start { _ => Refl() }
}"""
    if rule.name == "InitializeBinding":
        require(not prose, "unexpected prose in object initialization")
        method = node("Access", base=t.variable("envRec"), name="SetMutableBinding",
                      kind=node("Component", hasPostfix=False), form=node("Dot"))
        call = node("InvokeMethodExpression", access=method, args=[read("N"), read("V"), t.FALSE],
                    tag=node("AfterCall", c="effects"))
        t.project(body, t.steps(
            node("PerformStep", expr=t.abrupt("?", call)),
            t.returns(node("EnumLiteral", name="unused")),
        ))
        return """theorem ESMeta::object_initialize<S>(
    env: ObjectEnvironment, ops: PropertyOps<S>, name: JSString, value: Value, s: S,
): env.initialize_binding(ops, name, value).run(s) = env.set_mutable_binding(ops, name, value, false).run(s) {
    rw(ObjectEnvironment::initialize_binding, Eval::bind);
    match env.set_mutable_binding(ops, name, value, false).run(s) {
        (Ok(()), _) => Refl(),
        (Err(_), _) => Refl(),
    }
}"""
    require(rule.name == "InitializeReferencedBinding" and not prose, "unexpected binding initialization")
    method = node("Access", base=t.variable("base"), name="InitializeBinding",
                  kind=node("Component", hasPostfix=False), form=node("Dot"))
    call = node("InvokeMethodExpression", access=method, args=[read("V", "ReferencedName"), read("W")],
                tag=node("None"))
    t.project(body, t.steps(
        node("AssertStep", cond=t.pair(t.op("IsUnresolvableReference", read("V")), t.FALSE)),
        t.let("base", read("V", "Base")),
        environment("base"),
        t.returns(t.abrupt("?", call)),
    ))
    return """theorem ESMeta::initialize_reference<S, N>(
    base: EnvironmentMethods<S>, name: JSString, strict: Bool, value: Value,
):
    let ref: RefRecord<S, N> := Binding(base, name, strict);
    ref.initialize(value, Refl(), Refl()) = base.initialize_binding(name, value)
{
    Refl()
}"""
