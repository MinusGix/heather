"""Read the internal methods installed by CreateMappedArgumentsObject.

The hidden table is a separate ordinary object. Its tests and writes
must name the same table and property key. Keep the copied request for
the ordinary definition separate from the caller's descriptor.
"""
from dataclasses import dataclass
import re

import arguments_schema as schema
from references import Reader, bit

WRITABLE = ("Assert: The following Set will succeed, since formal parameters mapped by arguments objects "
            "are always writable.")
FLAG = r"(\*(?:true|false)\*)"
RESULTS = {
    "OrdinaryGetOwnProperty": "Descriptor|Undefined", "OrdinaryDefineOwnProperty": "Boolean",
    "OrdinaryGet": "Value", "OrdinarySet": "Boolean", "OrdinaryDelete": "Boolean",
    "HasOwnProperty": "Boolean", "Get": "Value", "Set": "Unused", "[[Delete]]": "Boolean",
    "IsAccessorDescriptor": "Boolean", "IsDataDescriptor": "Boolean", "SameValue": "Boolean",
}
NORMAL = {
    "HasOwnProperty": "arguments_map.hthr / Arguments::membership on ordinary slots",
    "Get": "arguments_map.hthr / Arguments::read_map on a live getter",
    "Set": "arguments_map.hthr / Arguments::write_map on a live setter",
    "[[Delete]]": "arguments_map.hthr / Arguments::discard on a configurable private pair",
    "OrdinaryDefineOwnProperty": "arguments_define.hthr / Arguments::normal on a live or absent mapping",
}


@dataclass(frozen=True)
class Method:
    code: str
    after: dict


def read(rule, *, earlier=False):
    r = Reader(rule)
    op, obj, k = rule.clause, rule.receiver, r.names["_P_"]
    if op not in schema.INTERNAL or not obj:
        raise ValueError("expected an arguments exotic object method")
    after = {}

    def flag(prefix, suffix, depth):
        answer, = r.match(re.escape(prefix) + FLAG + re.escape(suffix), depth)
        return bit(answer)

    def mapping(depth=0):
        table = r.bind(f"{obj}.[[ParameterMap]]", depth)
        after[r.index] = {table: "Object"}
        hit = r.bind(f"! HasOwnProperty({table}, {k})", depth)
        return table, hit

    def write(value, depth):
        r.expect(WRITABLE, depth)
        return flag(f"Perform ! Set({table}, {k}, {value}, ", ").", depth)

    if op == schema.OWN:
        current = r.bind(f"OrdinaryGetOwnProperty({obj}, {k})")
        r.expect(f"If {current} is *undefined*, return *undefined*.")
        table, hit = mapping()
        r.expect(f"If {hit} is *true*, then")
        r.expect(f"Set {current}.[[Value]] to ! Get({table}, {k}).", 1)
        r.expect(f"Return {current}.")
        code = LOOKUP
    elif op == schema.DEFINE:
        d = r.names["_Desc_"]
        table, hit = mapping()
        request = r.bind(d)
        after[r.index] = {request: "Descriptor"}
        r.expect(f"If {hit} is *true* and IsDataDescriptor({d}) is *true*, then")
        save = flag(f"If {d} does not have a [[Value]] field, {d} has a [[Writable]] field, "
                    f"and {d}.[[Writable]] is ", ", then", 1)
        r.expect(f"Set {request} to a copy of {d}.", 2)
        r.expect(f"Set {request}.[[Value]] to ! Get({table}, {k}).", 2)
        allowed = r.bind(f"! OrdinaryDefineOwnProperty({obj}, {k}, {request})")
        refused = flag(f"If {allowed} is *false*, return ", ".", 0)
        r.expect(f"If {hit} is *true*, then")
        r.expect(f"If IsAccessorDescriptor({d}) is *true*, then", 1)
        remove = f"Perform ! {table}.[[Delete]]({k})."
        r.expect(remove, 2)
        r.expect("Else,", 1)
        r.expect(f"If {d} has a [[Value]] field, then", 2)
        strict = write(d + ".[[Value]]", 3)
        cut = flag(f"If {d} has a [[Writable]] field and {d}.[[Writable]] is ", ", then", 2)
        r.expect(remove, 3)
        done = flag("Return ", ".", 0)
        code = define(save, refused, strict, cut, done)
    elif op == schema.READ:
        receiver = r.names["_Receiver_"]
        table, hit = mapping()
        ordinary = f"OrdinaryGet({obj}, {k}, {receiver})"
        if earlier:
            r.expect(f"If {hit} is *false*, then")
            r.expect(f"Return ? {ordinary}.", 1)
            r.expect("Else,")
        else:
            r.expect(f"If {hit} is *false*, return ? {ordinary}.")
        depth = 1 if earlier else 0
        r.expect(f"Assert: {table} contains a formal parameter mapping for {k}.", depth)
        r.expect(f"Return ! Get({table}, {k}).", depth)
        code = GET
    elif op == schema.WRITE:
        receiver, value = r.names["_Receiver_"], r.names["_V_"]
        r.expect(f"If SameValue({obj}, {receiver}) is *false*, then")
        # Both Let steps must bind the same name in disjoint branches.
        miss = r.bind("*false*", 1)
        r.expect("Else,")
        table = r.bind(f"{obj}.[[ParameterMap]]", 1)
        after[r.index] = {table: "Object"}
        r.expect(f"Let {miss} be ! HasOwnProperty({table}, {k}).", 1)
        r.expect(f"If {miss} is *true*, then")
        strict = write(value, 1)
        r.expect(f"Return ? OrdinarySet({obj}, {k}, {value}, {receiver}).")
        code = setter(strict)
    else:
        table, hit = mapping()
        result = r.bind(f"? OrdinaryDelete({obj}, {k})")
        r.expect(f"If {result} is *true* and {hit} is *true*, then")
        r.expect(f"Perform ! {table}.[[Delete]]({k}).", 1)
        r.expect(f"Return {result}.")
        code = DELETE
    r.finish()
    return Method(code, after)


LOOKUP = """fn Arguments::Runtime::own<S>(rt: Arguments::Runtime<S>, k: PropertyKey) → Eval<S, Option<OwnProperty>> {
    let current <- rt.store.ops().own(rt.id, k);
    match current {
        None => Eval::pure(None),
        Some(p) => {
            let hit <- rt.linked(k);
            if hit {
                let v <- rt.access().get_object(rt.table, k);
                Eval::pure(Some(ValueOnly(v).describe().amend(p)))
            } else {
                Eval::pure(Some(p))
            }
        },
    }
}"""


def define(save, refused, strict, cut, done):
    return f"""namespace Arguments {{
    fn Runtime::request<S>(
        rt: Runtime<S>,
        k: PropertyKey,
        d: PropertyDescriptor,
        hit: Bool,
    ) → Eval<S, PropertyDescriptor> {{
        if hit && d.is_data() && ! d.value().is_some() && d.writable() == Some({save}) {{
            let v <- rt.access().get_object(rt.table, k);
            Eval::pure(d with {{ fields = ValueField(v, d.writable()) }})
        }} else {{
            Eval::pure(d)
        }}
    }}

    fn Runtime::after<S>(rt: Runtime<S>, k: PropertyKey, d: PropertyDescriptor) → Eval<S, Unit> {{
        if d.is_accessor() {{
            <- rt.unlink(k);
            Eval::pure(())
        }} else {{
            <- match d.value() {{
                None => Eval::pure(()),
                Some(v) => rt.access().set_object(rt.table, k, v, {strict}),
            }};
            if d.writable() == Some({cut}) {{
                <- rt.unlink(k);
                Eval::pure(())
            }} else {{
                Eval::pure(())
            }}
        }}
    }}

    fn Runtime::define<S>(rt: Runtime<S>, k: PropertyKey, d: PropertyDescriptor) → Eval<S, Bool> {{
        let hit <- rt.linked(k);
        let request <- rt.request(k, d, hit);
        let allowed <- rt.check(rt.own).define_own(rt.id, k, request);
        if ! allowed {{
            Eval::pure({refused})
        }} else {{
            <- if hit {{ rt.after(k, d) }} else {{ Eval::pure(()) }};
            Eval::pure({done})
        }}
    }}
}}"""


GET = """fn Arguments::Runtime::get<S>(rt: Arguments::Runtime<S>, k: PropertyKey, receiver: Value) → Eval<S, Value> {
    let hit <- rt.linked(k);
    if ! hit {
        let vm := rt.dispatch(rt.own, rt.define);
        vm.get(rt.id, k, receiver, rt.parent(vm))
    } else {
        rt.access().get_object(rt.table, k)
    }
}"""


def setter(strict):
    return f"""fn Arguments::Runtime::set<S>(rt: Arguments::Runtime<S>, k: PropertyKey, v, receiver: Value) → Eval<S, Bool> {{
    let hit <- if ! Object(rt.id).same_value(receiver) {{ Eval::pure(false) }} else {{ rt.linked(k) }};
    <- if hit {{ rt.access().set_object(rt.table, k, v, {strict}) }} else {{ Eval::pure(()) }};
    let vm := rt.dispatch(rt.own, rt.define);
    vm.set(rt.id, k, v, receiver, rt.parent(vm))
}}"""


DELETE = """fn Arguments::Runtime::delete<S>(rt: Arguments::Runtime<S>, k: PropertyKey) → Eval<S, Bool> {
    let hit <- rt.linked(k);
    let ok <- rt.dispatch(rt.own, rt.define).delete(rt.id, k, rt.store.slots.remove);
    <- if ok && hit { rt.unlink(k).map(λ _ => ()) } else { Eval::pure(()) };
    Eval::pure(ok)
}"""


def compare(rule, *, earlier=False):
    code = read(rule, earlier=earlier).code
    # Keep candidate dispatch self-contained, including the own lookup
    # inside OrdinaryDefineOwnProperty and the define hook on OrdinarySet.
    methods = r"(Runtime::|rt\.)(own|request|after|define|get|set|delete)\b"
    candidate = re.sub(methods, r"\1edition_\2", code)
    if rule.clause in (schema.OWN, schema.DEFINE):
        # Compare the two dispatch targets once as functions. Rechecking
        # definition through every use of OrdinarySet is expensive.
        name = "own" if rule.clause == schema.OWN else "define"
        return candidate + f"""

theorem arguments_{name}_agrees<S>(rt: Arguments::Runtime<S>):
    rt.edition_{name} = rt.{name}
{{
    Refl()
}}"""
    name, extra, args = {
        schema.READ: ("get", ", receiver: Value", ", receiver"),
        schema.WRITE: ("set", ", v, receiver: Value", ", v, receiver"),
        schema.DELETE: ("delete", "", ""),
    }[rule.clause]
    return candidate + f"""

theorem arguments_{name}_agrees<S>(rt: Arguments::Runtime<S>, k: PropertyKey{extra}):
    rt.edition_{name}(k{args}) = rt.{name}(k{args})
{{
    rw(Arguments::Runtime::edition_{name}, Arguments::Runtime::{name},
        arguments_own_agrees(rt), arguments_define_agrees(rt));
    Refl()
}}"""
