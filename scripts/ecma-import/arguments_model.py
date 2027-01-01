"""Read both Arguments creation algorithms.

Track the same object, length, list and index through the ascending
loop. The mapped path has a second loop in the opposite direction.
It remembers a name even if no argument was supplied at its index.
"""
from dataclasses import dataclass
import re

import arguments_schema as schema
from references import Reader, bit

FLAG = r"(\*(?:true|false)\*)"


@dataclass(frozen=True)
class Plan:
    length: tuple[str, ...]
    iterator: tuple[str, ...]
    callee: tuple[str, ...]
    link: tuple[str, ...]
    after: dict


def attributes(reader, prefix, *, data, depth=0):
    fields = (["Writable"] if data else []) + ["Enumerable", "Configurable"]
    pattern = re.escape(prefix) + "".join(r", \[\[" + k + r"\]\]: " + FLAG for k in fields)
    return tuple(map(bit, reader.match(pattern + r" \}\)\.", depth)))


def read(rule):
    if rule.attributes is None or rule.clause not in schema.HEADERS:
        raise ValueError("expected argument creation with the property descriptor fields")
    get, put = rule.attributes.getter, rule.attributes.setter
    mapped = rule.clause == schema.MAPPED
    r = Reader(rule)
    params = r.names
    after = {}

    def bind(expr, ty, depth=0):
        local = r.bind(expr, depth)
        after[r.index] = {local: ty}
        return local

    if mapped:
        formals = params["_formals_"]
        r.expect(f"Assert: {formals} does not contain a rest parameter, any binding patterns, or any initializers. "
                 "It may contain duplicate identifiers.")
    args = params["_argumentsList_"]
    length = bind(f"the number of elements in {args}", "Index")
    if mapped:
        obj = bind("MakeBasicObject(« [[Prototype]], [[Extensible]], [[ParameterMap]] »)", "Object")
        for key, suffix in schema.METHODS.items():
            r.expect(f'Set {obj}.[[{key}]] as specified in <emu-xref href="#sec-arguments-exotic-objects-{suffix}"></emu-xref>.')
        after[r.index] = {obj: "Arguments"}
        r.expect(f"Set {obj}.[[Prototype]] to %Object.prototype%.")
        table = bind("OrdinaryObjectCreate(*null*)", "Object")
        r.expect(f"Set {obj}.[[ParameterMap]] to {table}.")
        names = bind(f"the BoundNames of {formals}", "List<String>")
        count = bind(f"the number of elements in {names}", "Index")
    else:
        obj = bind("OrdinaryObjectCreate(%Object.prototype%, « [[ParameterMap]] »)", "Object")
        r.expect(f"Set {obj}.[[ParameterMap]] to *undefined*.")

    def property_start(key):
        return f"Perform ! DefinePropertyOrThrow({obj}, {key}, PropertyDescriptor {{ "

    def public(key, value):
        return attributes(r, property_start(key) + f"[[Value]]: {value}", data=True)

    if not mapped:
        size = public('*"length"*', f"𝔽({length})")
    index = bind("0", "Index")
    r.expect(f"Repeat, while {index} &lt; {length},")
    value = bind(f"{args}[{index}]", "Value", 1)
    key = f"! ToString(𝔽({index}))"
    r.expect(f"Perform ! CreateDataPropertyOrThrow({obj}, {key}, {value}).", 1)
    r.expect(f"Set {index} to {index} + 1.", 1)

    link = ()
    if mapped:
        size = public('*"length"*', f"𝔽({length})")
        seen = bind("a new empty List", "List<String>")
        r.expect(f"Set {index} to {count} - 1.")
        after[r.index] = {index: "MathInteger"}
        r.expect(f"Repeat, while {index} ≥ 0,")
        after[r.index] = {index: "Index"}
        name = bind(f"{names}[{index}]", "String", 1)
        r.expect(f"If {seen} does not contain {name}, then", 1)
        r.expect(f"Append {name} to {seen}.", 2)
        r.expect(f"If {index} &lt; {length}, then", 2)
        env = params["_env_"]
        getter = bind(f"MakeArgGetter({name}, {env})", "Function", 3)
        setter = bind(f"MakeArgSetter({name}, {env})", "Function", 3)
        prefix = (f"Perform ! {table}.[[DefineOwnProperty]]({key}, PropertyDescriptor {{ "
                  f"[[{put}]]: {setter}, [[{get}]]: {getter}")
        link = attributes(r, prefix, data=False, depth=3)
        r.expect(f"Set {index} to {index} - 1.", 1)
    iterator = public("%Symbol.iterator%", "%Array.prototype.values%")
    if mapped:
        callee = public('*"callee"*', params["_func_"])
    else:
        poison = f"[[{get}]]: %ThrowTypeError%, [[{put}]]: %ThrowTypeError%"
        callee = attributes(r, property_start('*"callee"*') + poison, data=False)
    r.expect(f"Return {obj}.")
    r.finish()
    return Plan(size, iterator, callee, link, after)


RESULTS = {"BoundNames": "List<String>", "MakeBasicObject": "Object", "OrdinaryObjectCreate": "Object",
           "MakeArgGetter": "Function", "MakeArgSetter": "Function", "ToString": "String",
           "DefinePropertyOrThrow": "Unused", "CreateDataPropertyOrThrow": "Unused", "[[DefineOwnProperty]]": "Boolean"}

# Both source loops are checked by read. Emit this shared recurrence once.
ELEMENTS = """    fn elements(d: DecimalFormat, xs: List<Value>) → ℕ → List<Closure::Property> {
        match xs {
            [] => λ _ => [],
            [v, .._] with (rest) => λ i => {
                let p := Closure::Property::mk(JSArray::key_at(d, i), DataProperty(v, true, true, true));
                [p, ..rest(Succ(i))]
            },
        }
    }"""


def lower(plan):
    length = ", ".join(plan.length)
    iterator = ", ".join(plan.iterator)
    callee = ", ".join(plan.callee)
    public = f"""        let size :=
            Closure::Property::mk(JSArray::length, DataProperty(Number(JSArray::num(xs.len())), {length}));
        let entries := elements(c.digits, xs, 0);
        let iter := Closure::Property::mk(SymbolKey(c.iterator), DataProperty(Object(c.values), {iterator}));"""
    if not plan.link:
        return f"""namespace Arguments {{
{ELEMENTS}

    fn unmapped(c: Intrinsics, fresh: ℕ, xs: List<Value>) → Product {{
        let obj := CreationHeap::ready(Some(c.parent), [parameter_slot]).set(parameter_slot, Data(Undefined));
{public}
        let poison := AccessorProperty(Some(c.throw_type_error), Some(c.throw_type_error), {callee});
        let last := Closure::Property::mk(callee, poison);
        Product::mk(fresh, obj, None, [size, ..entries] ++ [iter, last], Succ(fresh))
    }}
}}"""
    return f"""namespace Arguments {{
    fn pair(c: Intrinsics, env, id, i: ℕ, name: JSString) → Link {{
        let getter := Arg::anonymous(c.functions, Arg::Getter::mk(name, env), 0);
        let setter := Arg::anonymous(c.functions, Arg::Setter::mk(name, env), 1);
        Link::mk(i, JSArray::key_at(c.digits, i), id, getter, setter, {", ".join(plan.link)})
    }}

    fn visit(c: Intrinsics, env, len, i: ℕ, name: JSString, later: Scan) → Scan {{
        if Lexical::includes(later.seen, name) {{
            later
        }} else {{
            let seen := later.seen ++ [name];
            if i < len {{
                let link := pair(c, env, later.next, i, name);
                Scan::mk(seen, [link, ..later.links], later.next + 2)
            }} else {{
                later with {{ seen = seen }}
            }}
        }}
    }}

    fn scan(c: Intrinsics, env, len, first: ℕ, names: List<JSString>) → ℕ → Scan {{
        match names {{
            [] => λ _ => Scan::mk([], [], first),
            [name, .._] with (rest) => λ i => visit(c, env, len, i, name, rest(Succ(i))),
        }}
    }}

    fn mapped(
        c: Intrinsics,
        fresh, func, env: ℕ,
        ps: Names::FormalParameters,
        xs: List<Value>,
        simple: Simple(ps),
    ) → Product {{
        let layout := OrdinaryLayout::mk([PrototypeName, ExtensibleName, parameter_slot], by decide, by decide);
        let obj := layout.make_basic_object().set(PrototypeName, Data(Object(c.parent)));
        let id := Succ(fresh);
        let table := CreationHeap::ready(None, []);
        let start := obj.set(parameter_slot, Data(Object(id)));
        let names := Names::formals(ps);
{public}
        let rows := scan(c, env, xs.len(), Succ(id), names, 0);
        let mapping := ParameterMap::mk(id, table, rows.links);
        let last := Closure::Property::mk(callee, DataProperty(Object(func), {callee}));
        Product::mk(fresh, start, Some(mapping), entries ++ [size, iter, last], rows.next)
    }}
}}"""


def compare(rule):
    # The two recurrences share the candidate's element loop. A more
    # specific type for func only narrows the shared domain at the caller.
    code = re.sub(r"\b(elements|unmapped|pair|visit|scan|mapped)\(", r"candidate_\1(", lower(read(rule)))
    if rule.clause == schema.PLAIN:
        return code + """

theorem plain_arguments_agree(c: Arguments::Intrinsics, fresh: ℕ, xs: List<Value>):
    Arguments::candidate_unmapped(c, fresh, xs) = Arguments::unmapped(c, fresh, xs)
{
    Refl()
}"""
    return code + """

theorem mapped_arguments_agree(
    c: Arguments::Intrinsics, fresh, func, env: ℕ, ps: Names::FormalParameters, xs: List<Value>,
    simple: Arguments::Simple(ps),
):
    Arguments::candidate_mapped(c, fresh, func, env, ps, xs, simple)
        = Arguments::mapped(c, fresh, func, env, ps, xs, simple)
{
    Refl()
}"""
