"""Bind the list closure and its captured environment at their source steps.

The body produces a suspension instruction. The interpreter allocates
its result object before handing control back to the caller.
"""
import re

import generator_schema as schema
from iterator_model import Plan
from references import Reader, bit
from source import PARAMETER


RESULTS = {
    "GeneratorYield": "Value", "CreateIteratorResultObject": "IteratorResult",
    "NormalCompletion": "NormalCompletion", "CreateIteratorFromClosure": "Generator",
    "OrdinaryObjectCreate": "Object", "GeneratorStart": "Unused",
}


def fresh(r, before, after, depth=0):
    var, = r.match(re.escape(before) + "(" + PARAMETER.pattern + ")" + re.escape(after), depth)
    if var in r.bound:
        raise ValueError(f"step {r.index}: duplicate binding {var}")
    r.bound.add(var)
    return var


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
            let caller := w.stack;
            let callee := Context::mk(None, caller.top.realm, caller.top.source, None);
            let active := caller.pause().push(callee, Stack::paused(caller));
            let saved := start(id, brand, active.top, body);
            (Ok(id), update(s, w.save(id, saved, active.restore())))
        }
    }
}""", {3: {names: "List<SlotName>"}, 6: {obj: "Generator"}})


def list_record(r):
    items = r.names["_list_"]
    closure = fresh(r, "Let ", f" be a new Abstract Closure with no parameters that captures {items} "
                    "and performs the following steps when called:")
    item = fresh(r, "For each element ", f" of {items}, do", 1)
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
            [] => End(Completion::normal(Undefined)),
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


def read(rule):
    r = Reader(rule)
    plan = {schema.LIST: list_record, schema.CREATE: create}[rule.clause](r)
    r.finish()
    return plan


def compare(rule):
    code = read(rule).code
    if rule.clause == schema.CREATE:
        name, params, args = ("create", "<Q, X>(body: Generator::Code<Q>, b: Option<JSString>, p: ℕ, slots: Option<List<SlotName>>)",
                              "<Q, X>(body, b, p, slots)")
        local = "create"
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
