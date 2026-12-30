"""Follow bound/proxy function chains and look up a constructor prototype."""
import re

from references import Reader
from source import PARAMETER
from structured import require


def intrinsic_name(name):
    return (f"Assert: {name} is this specification's name of an intrinsic object. The corresponding object must "
            "be an intrinsic that is intended to be used as the [[Prototype]] value of an object.")


def realm(r):
    obj = r.names["_obj_"]
    r.expect(f"If {obj} has a [[Realm]] internal slot, then")
    r.expect(f"Return {obj}.[[Realm]].", 1)
    r.expect(f"If {obj} is a bound function exotic object, then")
    bound = r.bind(obj + ".[[BoundTargetFunction]]", 1)
    r.expect(f"Return ? GetFunctionRealm({bound}).", 1)
    r.expect(f"If {obj} is a Proxy exotic object, then")
    r.expect(f"Perform ? ValidateNonRevokedProxy({obj}).", 1)
    proxy = r.bind(obj + ".[[ProxyTarget]]", 1)
    r.expect(f"Assert: {proxy} is a function object.", 1)
    r.expect(f"Return ? GetFunctionRealm({proxy}).", 1)
    r.expect('[id="step-getfunctionrealm-default-return"] Return the current Realm Record.')
    # The recursive hypothesis for each wrapper already has type
    # Eval<S, Realm>. A proxy must validate before that action can run.
    return """fn FunctionPath::get_function_realm<S>(path: FunctionPath, ops: PropertyOps<S>, current: Realm) → Eval<S, Realm> {
    match path {
        InRealm(home) => Eval::pure(home),
        BoundFunction(_) with (target) => target,
        ProxyFunction(status, _) with (target) => status.validate_non_revoked(ops).bind(λ _ => target),
        OtherFunction => Eval::pure(current),
    }
}"""


def prototype(r):
    ctor, default = r.names["_constructor_"], r.names["_intrinsicDefaultProto_"]
    r.expect(intrinsic_name(default))
    proto, key = r.match(rf'Let ({PARAMETER.pattern}) be \? Get\({ctor}, \*"([a-zA-Z]+)"\*\)\.')
    require(proto not in r.bound, "shadowed constructor input")
    r.bound.add(proto)
    test = r.take()
    if test == f"If {proto} is not an Object, then":
        home = r.bind(f"? GetFunctionRealm({ctor})", 1)
        r.expect(f"Set {proto} to {home}'s intrinsic object named {default}.", 1)
        r.expect(f"Return {proto}.")
    else:
        # The draft returns early on the successful Object path.
        require(test == f"If {proto} is an Object, return {proto}.", "expected an Object prototype check")
        r.expect(f"NOTE: A fallback value obtained from {ctor}'s realm is independent of the running execution context.")
        home = r.bind(f"? GetFunctionRealm({ctor})")
        r.expect(f"Return the value in {home}.[[Intrinsics]] for the field identified by {default}.")
    return f"""fn Realms::get_prototype_from_constructor<S>(
    realms: Realms<S>,
    ops: PropertyOps<S>,
    ctor: ℕ,
    default: IntrinsicProto,
) → Eval<S, ℕ> {{
    let proto <- ops.get_object(ctor, StringKey(JSString::ascii("{key}")));
    match proto {{
        Object(id) => Eval::pure(id),
        _ => {{
            apply Eval::mk;
            λ s => realms.function(s, ctor).get_function_realm(ops, realms.current(s)).map(λ r => r.intrinsic(default)).run(s)
        }},
    }}
}}"""


def operation(rule):
    r = Reader(rule)
    result = {"GetFunctionRealm": realm, "GetPrototypeFromConstructor": prototype}[rule.name](r)
    r.finish()
    return result
