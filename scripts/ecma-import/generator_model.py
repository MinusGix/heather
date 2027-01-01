"""Bind the list closure and its captured environment at their source steps.

The body produces a suspension instruction. The interpreter allocates
its result object before handing control back to the caller.
"""
import re

import generator_schema as schema
import generator_resume
import generator_yield
import generator_start
import generator_body
import string_iteration
from iterator_model import Plan
from references import Reader, bit


RESULTS = {
    "FunctionDeclarationInstantiation": "Unused", "OrdinaryCreateFromConstructor": "Object",
    "ReturnCompletion": "ReturnCompletion",
    **generator_resume.RESULTS,
    **string_iteration.RESULTS,
    "GetGeneratorKind": "GeneratorKind", "GeneratorYield": "Value|Empty", "CreateIteratorResultObject": "IteratorResult",
    "NormalCompletion": "NormalCompletion", "CreateIteratorFromClosure": "Generator",
    "OrdinaryObjectCreate": "Object", "GeneratorStart": "Unused", "RequireInternalSlot": "Unused",
}


def create(r):
    body, brand, proto, extra = (r.names[v] for v in
                                 ("_closure_", "_generatorBrand_", "_generatorPrototype_", "_extraSlots_"))
    r.expect(f"NOTE: {body} can contain uses of the Yield operation to yield an IteratorResult object.")
    r.expect(f"If {extra} is not present, set {extra} to a new empty List.")
    names = r.bind(f"the list-concatenation of {extra} and « [[GeneratorState]], [[GeneratorContext]], [[GeneratorBrand]] »")
    obj = r.bind(f"OrdinaryObjectCreate({proto}, {names})")
    r.expect(f"Set {obj}.[[GeneratorBrand]] to {brand}.")
    r.expect(f"Set {obj}.[[GeneratorState]] to ~suspended-start~.")
    caller = r.bind("the running execution context")
    callee = r.bind("a new execution context")
    r.expect(f"Set the Function of {callee} to *null*.")
    r.expect(f"Set the Realm of {callee} to the current Realm Record.")
    r.expect(f"Set the ScriptOrModule of {callee} to {caller}'s ScriptOrModule.")
    r.expect(f"If {caller} is not already suspended, suspend {caller}.")
    r.expect(f"Push {callee} onto the execution context stack; {callee} is now the running execution context.")
    r.expect(f"Perform GeneratorStart({obj}, {body}).")
    r.expect(f"Remove {callee} from the execution context stack and restore {caller} as the running execution context.")
    r.expect(f"Return {obj}.")
    return Plan("""namespace Generator {
    fn create<Q, X>(
        body: Code<Q>,
        brand: Option<JSString>,
        proto: ℕ,
        extra: Option<List<SlotName>>,
    ) → Eval<Heap<Q, X>, ℕ> {
        let prefix := match extra {
            None => [],
            Some(names) => names,
        };
        let names := prefix ++ [GeneratorStateName, GeneratorContextName, GeneratorBrandName];
        let id <- Dictionary::allocate(Some(proto), Some(names));
        apply Eval::mk;
        λ s => {
            let w := world(s);
            let init := Initial::mk<Q>(id, brand, SuspendedStart, Refl());
            let caller := w.stack;
            let callee := Context::mk(None, caller.top.realm, caller.top.source, None);
            let active := caller.pause().push(callee, Stack::paused(caller));
            let (_, saved) := start(init, active.top, Nullary(body));
            (Ok(id), update(s, w.save(id, saved, active.restore())))
        }
    }
}""", {3: {names: "List<SlotName>"}, 6: {obj: "Generator"}})


def list_record(r):
    items = r.names["_list_"]
    closure = r.bind_between("Let ", f" be a new Abstract Closure with no parameters that captures {items} "
                             "and performs the following steps when called:")
    item = r.bind_between("For each element ", f" of {items}, do", 1)
    flag, = r.match(re.escape(f"Perform ? GeneratorYield(CreateIteratorResultObject({item}, ")
                    + r"(\*(?:true|false)\*)\)\)\.", 2)
    r.expect("Return NormalCompletion(*undefined*).", 1)
    obj = r.bind(f"CreateIteratorFromClosure({closure}, ~empty~, %Iterator.prototype%)")
    done, = r.match(re.escape(f"Return the Iterator Record {{ [[Iterator]]: {obj}, "
                              "[[NextMethod]]: %GeneratorPrototype.next%, [[Done]]: ")
                    + r"(\*(?:true|false)\*) \}\.")
    return Plan("""namespace Generator {
    fn list_body(items: List<Value>) → Code<List<Value>> {
        apply Code::mk(items);
        λ rest => match rest {
            [] => End(Completion::normal(EndValue(Undefined))),
            [v, ..tail] => YieldValue(v, @flag, λ reply => match reply {
                Err(exit) => Err(exit),
                Ok(_) => Ok(tail),
            }),
        }
    }

    fn list_record<X>(rt: Intrinsics, items: List<Value>) → Eval<Heap<List<Value>, X>, Iteration::Record> {
        let closure := list_body(items);
        let id <- create<List<Value>, X>(closure, None, rt.iterator_proto, None);
        Eval::pure(Iteration::Record::mk(id, Object(rt.next_method), @done))
    }
}""".replace("@flag", bit(flag)).replace("@done", bit(done)),
                {1: {closure: "Closure0"}, 2: {item: "Value"}})


def validate(r):
    obj, brand = r.names["_generator_"], r.names["_generatorBrand_"]
    r.expect(f"Perform ? RequireInternalSlot({obj}, [[GeneratorState]]).")
    r.expect(f"Perform ? RequireInternalSlot({obj}, [[GeneratorBrand]]).")
    r.expect(f"If {obj}.[[GeneratorBrand]] is not {brand}, throw a *TypeError* exception.")
    # ES2025 adds "also" to the assertion.
    r.match(re.escape(f"Assert: {obj} ") + r"(?:also )?has a \[\[GeneratorContext\]\] internal slot\.")
    state = r.bind(f"{obj}.[[GeneratorState]]")
    r.expect(f"If {state} is ~executing~, throw a *TypeError* exception.")
    r.expect(f"Return {state}.")
    return Plan("""namespace Generator {
    fn validate<S, Q>(
        ops: PropertyOps<S>,
        view: Fields<Q>,
        obj: Value,
        brand: Option<JSString>,
    ) → Eval<S, Checked<Q>> {
        let _ <- ops.require_internal_slot(obj, view.state, λ i has => has(i));
        let found <- inspect(ops, obj, view.brand);
        let (id, g) := found;
        if g.brand == brand {
            match g.phase {
                Executing => ops.error(TypeError),
                _ => Eval::pure(Checked::mk(id, g)),
            }
        } else {
            ops.error(TypeError)
        }
    }
}""", {})


def kind(r):
    ctx = r.bind("the running execution context")
    r.expect(f"If {ctx} does not have a Generator component, return ~non-generator~.")
    obj = r.bind(f"the Generator component of {ctx}")
    r.expect(f"If {obj} has an [[AsyncGeneratorState]] internal slot, return ~async~.")
    # ES2025 spells out the else after the early return.
    r.match(r"(?:Else, return|Return) ~sync~\.")
    return Plan("""namespace Generator {
    fn kind(ctx: Context, has_async_state: ℕ → Bool) → Kind {
        match ctx.generator {
            None => NotGenerator,
            Some(i) => if has_async_state(i) { Asynchronous } else { Synchronous },
        }
    }
}""", {})


def read(rule):
    if rule.clause == schema.BODY:
        return generator_body.read(rule)
    if rule.clause == schema.START:
        return generator_start.read(rule)
    if rule.clause == schema.STRING:
        return string_iteration.read(rule)
    if rule.clause == schema.YIELD:
        return generator_yield.read(rule)
    if rule.clause in schema.METHODS:
        return generator_resume.read(rule)
    r = Reader(rule)
    plan = {schema.LIST: list_record, schema.CREATE: create, schema.VALIDATE: validate, schema.KIND: kind}[rule.clause](r)
    r.finish()
    return plan


def compare(rule, text=None):
    if rule.clause == schema.BODY:
        return generator_body.compare(rule)
    if rule.clause == schema.START:
        return generator_start.compare(rule)
    if rule.clause == schema.STRING:
        return string_iteration.compare(rule)
    if rule.clause == schema.YIELD:
        return generator_yield.compare(rule, text)
    if rule.clause in schema.METHODS:
        return generator_resume.compare(rule, text)
    code = read(rule).code
    if rule.clause == schema.CREATE:
        name, params, args = ("create", "<Q, X>(body: Generator::Code<Q>, b: Option<JSString>, p: ℕ, slots: Option<List<SlotName>>)",
                              "<Q, X>(body, b, p, slots)")
        local = "create"
    elif rule.clause == schema.VALIDATE:
        name = local = "validate"
        params = "<S, Q>(ops: PropertyOps<S>, f: Generator::Fields<Q>, obj: Value, brand: Option<JSString>)"
        args = "(ops, f, obj, brand)"
    elif rule.clause == schema.KIND:
        name = local = "kind"
        params, args = "(ctx: Generator::Context, has: ℕ → Bool)", "(ctx, has)"
    else:
        name, params, args = ("list_record", "<X>(rt: Generator::Intrinsics, xs: List<Value>)", "<X>(rt, xs)")
        local = "list_body|list_record"
    candidate = re.sub(r"\b(" + local + r")(?=[(<])", r"candidate_\1", code)
    return candidate + f"""

theorem generator_{name}_agrees{params}:
    Generator::candidate_{name}{args} = Generator::{name}{args}
{{
    Refl()
}}"""
