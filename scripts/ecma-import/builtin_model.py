"""Translate built-in creation and the two closures used by parameter maps.

B identifies the actual behaviour. No invocation or choice of construct
method is inferred from the length property. The accessors below carry
the identities they capture and execute the declarative record methods.
"""
from dataclasses import dataclass
import re

import builtin_schema as schema
from declarative import boolean
from references import Reader, bit
from source import PARAMETER

RESULTS = {"NormalCompletion": "NormalCompletion", "CreateBuiltinFunction": "BuiltinFunction",
           "SetFunctionLength": "Unused", "SetFunctionName": "Unused",
           "SetMutableBinding": "Unused", "GetBindingValue": "Value"}


@dataclass(frozen=True)
class Plan:
    code: str
    after: dict


def normal(r):
    v = r.names["_value_"]
    r.expect(f"Return Completion Record {{ [[Type]]: ~normal~, [[Value]]: {v}, [[Target]]: ~empty~ }}.")
    # In the call fragment, the normal branch of Result carries the
    # value and the target is always empty. E represents abrupt exits.
    return Plan("fn Completion::normal<A, E>(value: A) → Result<A, E> { Ok(value) }", {})


def create(r, earlier, draft):
    n = r.names
    realm, proto, prefix = n["_realm_"], n["_prototype_"], n["_prefix_"]
    extra, behaviour = n["_additionalInternalSlotsList_"], n["_behaviour_"]
    r.expect(f"If {realm} is not present, set {realm} to the current Realm Record.")
    r.expect(f"If {proto} is not present, set {proto} to {realm}.[[Intrinsics]].[[%Function.prototype%]].")
    flag = "None"
    if not earlier:
        param = n["_async_"]
        default = boolean(r, f"If {param} is not present, set {param} to ")
        flag = f"""Some(match q.options.is_async {{
            None => {default},
            Some(b) => b,
        }})"""
    slots = r.bind("a List containing the names of all the internal slots that "
                   '<emu-xref href="#sec-built-in-function-objects"></emu-xref> requires for the built-in function '
                   "object that is about to be created")
    after = {r.index: {slots: "List<SlotName>"}}
    if draft:
        r.expect(f"Append the elements of {extra} to {slots}.")
    else:
        r.expect(f"Append to {slots} the elements of {extra}.")
    obj = r.bind(f"a new built-in function object that, when called, performs the action described by {behaviour} "
                 f"using the provided arguments as the values of the corresponding parameters specified by {behaviour}. "
                 f"The new function object has internal slots whose names are the elements of {slots}, "
                 "and an [[InitialName]] internal slot")
    after[r.index] = {obj: "BuiltinFunction"}
    if not earlier:
        r.expect(f"Set {obj}.[[Async]] to {param}.")
    r.expect(f"Set {obj}.[[Prototype]] to {proto}.")
    extensible = boolean(r, f"Set {obj}.[[Extensible]] to ")
    r.expect(f"Set {obj}.[[Realm]] to {realm}.")
    r.expect(f"Set {obj}.[[InitialName]] to *null*.")
    r.expect(f"Perform SetFunctionLength({obj}, {n['_length_']}).")
    r.expect(f"If {prefix} is not present, then")
    r.expect(f"Perform SetFunctionName({obj}, {n['_name_']}).", 1)
    r.expect("Else,")
    r.expect(f"Perform SetFunctionName({obj}, {n['_name_']}, {prefix}).", 1)
    r.expect(f"Return {obj}.")
    return Plan(f"""namespace Builtin {{
    fn create<B>(rt: Runtime, q: Request<B>) → Option<Product<B>> {{
        let realm := match q.options.realm {{
            None => rt.current,
            Some(r) => r,
        }};
        let proto := match q.options.proto {{
            None => Some(rt.function_proto(realm)),
            Some(p) => p,
        }};
        let flag: Option<Bool> := {flag};
        let ctor: Option<Closure::Construct> := if q.behaviour.constructor {{ Some(BuiltinConstruct) }} else {{ None }};
        let length :=
            Closure::Property::mk(FunctionInfo::length_key, FunctionInfo::cell(Number(FunctionInfo::as_number(q.length))));
        let label <- FunctionInfo::label(rt.descriptions, q.name, initial, q.options.prefix, rt.overwrite);
        let name := Closure::Property::mk(FunctionInfo::name_key, FunctionInfo::cell(Str(label.name)));
        Some(Product::mk(q.behaviour.code, BuiltinCall, ctor, q.additional, realm, proto, {extensible}, [],
            label.update(None), flag, [length, name]))
    }}
}}""", after)


def access(r, setter, earlier):
    name, env = r.names["_name_"], r.names["_env_"]
    kind = "Setter" if setter else "Getter"
    param = r"(" + PARAMETER.pattern + ")"
    args = r"parameters \(" + param + r"\)" if setter else "no parameters"
    bound = r.match("Let " + param + " be a new Abstract Closure with " + args +
                    f" that captures {name} and {env} and performs the following steps when called:")
    if len(set(bound)) != len(bound) or r.bound.intersection(bound):
        raise ValueError("duplicate accessor binding")
    r.bound.add(bound[0])
    after = {1: {bound[0]: "BuiltinBehaviour"}}
    if setter:
        after[1][bound[1]] = "Value"
    args = f"SetMutableBinding({name}, {bound[1]}, " if setter else f"GetBindingValue({name}, "
    wrap = ("! " if setter else "") if earlier else "NormalCompletion(! "
    strict = boolean(r, f"Return {wrap}{env}.{args}", ")." if earlier else ")).", depth=1)
    obj, length = r.match("Let " + param + r" be CreateBuiltinFunction\(" + bound[0] + r', (0|1), \*""\*, « »\)\.')
    if obj in r.bound:
        raise ValueError("duplicate accessor function")
    after[r.index] = {obj: "BuiltinFunction"}
    r.expect(f"NOTE: {obj} is never directly accessible to ECMAScript code.")
    r.expect(f"Return {obj}.")
    if setter:
        result = "Unit" if earlier else "Result<Unit, Allocation>"
        value = "()" if earlier else "Completion::normal(())"
        invoke = f"""fn put(f: Setter, s: Store, v: Value) → Option<{result} × Store> {{
        match s(f.environment).set_mutable_binding(f.name, v, {strict}) {{
            Err(_) => None,
            Ok(env) => Some(({value}, save(s, f.environment, env))),
        }}
    }}"""
    else:
        expr = f"s(f.environment).inspect(f.name, {strict})"
        if not earlier:
            expr = f"""match {expr} {{
            Some(Ok(v)) => Some(Completion::normal(v)),
            _ => None,
        }}"""
        invoke = f"""fn get(f: Getter, s: Store) → Option<Result<Value, Allocation>> {{
        {expr}
    }}"""
    return Plan(f"""namespace Arg {{
    fn {kind.lower()}(rt: Builtin::Runtime, name: JSString, env: ℕ) → Option<Builtin::Product<{kind}>> {{
        let code := Builtin::Behaviour::mk({kind}::mk(name, env), false);
        let request :=
            Builtin::Request::mk(code, Arity({length}), PublicName(StringKey(JSString::units([]))), [], Builtin::defaults);
        Builtin::create(rt, request)
    }}

    {invoke}
}}""", after)


def read(rule, *, earlier=False, draft=False):
    r = Reader(rule)
    if rule.clause == schema.NORMAL:
        plan = normal(r)
    elif rule.clause == schema.CREATE:
        plan = create(r, earlier, draft)
    elif rule.clause in (schema.GET, schema.SET):
        plan = access(r, rule.clause == schema.SET, earlier)
    else:
        raise ValueError("unexpected built-in operation")
    r.finish()
    return plan


def compare(rule, *, earlier):
    plan = read(rule, earlier=earlier, draft=any(s.startswith("1. Append the elements of ") for s in rule.steps))
    if rule.clause == schema.NORMAL:
        return plan.code.replace("::normal", "::candidate_normal") + """

theorem normal_agrees<A, E>(v: A): Completion::candidate_normal<A, E>(v) = Completion::normal<A, E>(v) {
    Refl()
}"""
    if rule.clause == schema.CREATE:
        lhs = "Builtin::candidate_create(rt, q)"
        rhs = "Builtin::create(rt, q)"
        proof = "Refl()"
        if earlier:
            rhs += ".map(Builtin::erased)"
            proof = """rw(Builtin::candidate_create, Builtin::create);
    match FunctionInfo::label(rt.descriptions, q.name, Builtin::initial, q.options.prefix, rt.overwrite) {
        _ => Refl(),
    }"""
        return plan.code.replace("fn create<", "fn candidate_create<") + f"""

theorem builtin_creation_agrees<B>(rt: Builtin::Runtime, q: Builtin::Request<B>):
    {lhs} = {rhs}
{{
    {proof}
}}"""
    # At this layer the called CreateBuiltinFunction is fixed. Compare
    # its arguments and the behaviour of the captured function separately.
    code = re.sub(r"\bfn (get|put|getter|setter)\(", r"fn candidate_\1(", plan.code)
    kind = "getter" if rule.clause == schema.GET else "setter"
    construction = f"""

theorem {kind}_agrees(rt: Builtin::Runtime, name: JSString, env: ℕ):
    Arg::candidate_{kind}(rt, name, env) = Arg::{kind}(rt, name, env)
{{
    Refl()
}}"""
    if not earlier:
        invoke = """
theorem get_agrees(f: Arg::Getter, s: Arg::Store): Arg::candidate_get(f, s) = Arg::get(f, s) {
    Refl()
}""" if kind == "getter" else """
theorem put_agrees(f: Arg::Setter, s: Arg::Store, v: Value): Arg::candidate_put(f, s, v) = Arg::put(f, s, v) {
    Refl()
}"""
    elif kind == "getter":
        invoke = """
theorem get_agrees(f: Arg::Getter, s: Arg::Store, mode: BindingMode, v: Value,
    hit: s(f.environment).entries(f.name) = Some(LocalBinding::mk(mode, Some(v))),
): Arg::candidate_get(f, s) = Arg::get(f, s) {
    rw(Arg::candidate_get, Arg::get, s(f.environment).read(f.name, mode, false, v, hit));
    Refl()
}"""
    else:
        invoke = """
theorem put_agrees(f: Arg::Setter, s: Arg::Store, v: Value):
    Arg::candidate_put(f, s, v).map(λ out => (Completion::normal(out.fst), out.snd)) = Arg::put(f, s, v)
{
    rw(Arg::candidate_put, Arg::put);
    match s(f.environment).set_mutable_binding(f.name, v, false) {
        _ => Refl(),
    }
}"""
    return code + construction + "\n" + invoke
