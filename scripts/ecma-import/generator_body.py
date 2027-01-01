"""The runtime SDO on GeneratorBody : FunctionBody."""
import re

import generator_schema as schema
from iterator_model import Plan
from references import Reader


def read(rule):
    if rule.key != (schema.BODY, schema.PRODUCTION):
        raise ValueError("expected the GeneratorBody wrapper around FunctionBody")
    r = Reader(rule)
    func = r.names["_functionObject_"]
    args = r.names["_argumentsList_"]
    r.expect(f"Perform ? FunctionDeclarationInstantiation({func}, {args}).")
    prefix = f'? OrdinaryCreateFromConstructor({func}, *"%GeneratorPrototype%"*, « '
    obj = r.bind_between("Let ", " be " + prefix + "[[GeneratorState]], [[GeneratorContext]], [[GeneratorBrand]] »).")
    r.expect(f"Set {obj}.[[GeneratorBrand]] to ~empty~.")
    r.expect(f"Set {obj}.[[GeneratorState]] to ~suspended-start~.")
    # Only after the brand and state writes can the fresh object be
    # supplied as a generator to GeneratorStart.
    after = {r.index: {obj: "Generator"}}
    r.expect(f"Perform GeneratorStart({obj}, |FunctionBody|).")
    r.expect(f"Return ReturnCompletion({obj}).")
    r.finish()
    return Plan(BODY, after)


def compare(rule):
    code = read(rule).code
    candidate = re.sub(r"\b(install|construct|evaluate_generator_body)(?=[(<])", r"candidate_\1", code)
    return candidate + """

namespace Generator {
    theorem construct_agrees<Q, X>:
        Entry::candidate_construct<Q, X> = Entry::construct<Q, X>
    {
        Refl()
    }

    theorem generator_body_agrees<Q, X>(
        entry: Entry<Q, X>, node: FunctionNode, f: ℕ, args: List<Value>, s: Heap<Q, X>,
    ): entry.candidate_evaluate_generator_body(node, f, args, s) = entry.evaluate_generator_body(node, f, args, s) {
        rw(Entry::candidate_evaluate_generator_body, Entry::evaluate_generator_body, construct_agrees<Q, X>);
        Refl()
    }
}"""


BODY = """namespace Generator {
    fn Entry::install<Q, X>(entry: Entry<Q, X>, node: FunctionNode, id: ℕ, s: Heap<Q, X>) → (Exit × Heap<Q, X>) {
        let w := world(s);
        let init := Initial::mk<Q>(id, None, SuspendedStart, Refl());
        let (_, saved) := start(init, w.stack.top, FromSyntax(node, entry.program(w.extra)));
        let active := w.stack with { top = saved.context };
        (returned(Object(id)), update(s, w.save(id, saved, active)))
    }

    fn Entry::construct<Q, X>(entry: Entry<Q, X>, node: FunctionNode, func: ℕ, s: Heap<Q, X>) → (Exit × Heap<Q, X>) {
        let names := [GeneratorStateName, GeneratorContextName, GeneratorBrandName];
        let make :=
            entry.realms.ordinary_create_with(entry.ops, func, generator_proto, Some(names), Dictionary::allocate);
        match make.run(s) {
            (Err(e), t) => (Raised(e), t),
            (Ok(id), t) => entry.install(node, id, t),
        }
    }

    fn Entry::evaluate_generator_body<Q, X>(
        entry: Entry<Q, X>,
        node: FunctionNode,
        func: ℕ,
        args: List<Value>,
        s: Heap<Q, X>,
    ) → (Exit × Heap<Q, X>) {
        match entry.instantiate(func, args).run(s) {
            (Err(e), t) => (Raised(e), t),
            (Ok(_), t) => entry.construct(node, func, t),
        }
    }
}"""
