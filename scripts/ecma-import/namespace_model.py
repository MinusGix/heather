"""Read the lazy namespace cache and creation of the exotic object."""
from references import Reader
import namespace_schema as schema


def xref(clause):
    return f'<emu-xref href="#{clause}"></emu-xref>'


def read(rule):
    r = Reader(rule)
    m = r.names["_module_"]
    before = {}
    if rule.clause == schema.CREATE:
        if rule.namespace is None:
            raise ValueError("missing namespace layout")
        exports = r.names["_exports_"]
        r.expect(f"Assert: {m}.[[Namespace]] is ~empty~.")
        slots = r.bind("the internal slots listed in " + xref(schema.TABLE))
        obj = r.bind(f"MakeBasicObject({slots})")
        before[r.index] = {slots: "List<SlotName>"}
        r.expect(f"Set {obj}'s essential internal methods to the definitions specified in {xref(schema.EXOTIC)}.")
        r.expect(f"Set {obj}.[[Module]] to {m}.")
        ordered = r.bind(f"a List whose elements are the elements of {exports}, "
                         "sorted according to lexicographic code unit order")
        r.expect(f"Set {obj}.[[Exports]] to {ordered}.")
        r.expect(f"Create own properties of {obj} corresponding to the definitions in {xref(schema.OBJECTS)}.")
        r.expect(f"Set {m}.[[Namespace]] to {obj}.")
        r.expect(f"Return {obj}.")
    elif rule.clause == schema.GET:
        r.expect(f"Assert: If {m} is a Cyclic Module Record, then {m}.[[Status]] is not ~new~ or ~unlinked~.")
        ns = r.bind(f"{m}.[[Namespace]]")
        r.expect(f"If {ns} is ~empty~, then")
        names = r.bind(f"{m}.GetExportedNames()", 1)
        kept = r.bind("a new empty List", 1)
        key = r.bind_between("For each element ", f" of {names}, do", 1)
        part = r.bind(f"{m}.ResolveExport({key})", 2)
        before[r.index] = {key: "String"}
        r.expect(f"If {part} is a ResolvedBinding Record, append {key} to {kept}.", 2)
        r.expect(f"Set {ns} to ModuleNamespaceCreate({m}, {kept}).", 1)
        before[r.index] = {kept: "List<String>"}
        r.expect(f"Return {ns}.")
    else:
        raise ValueError(f"unexpected namespace operation {rule.label}")
    r.finish()
    return before


def create(layout):
    return f"""fn Module::namespace_object(id: ℕ, exports: List<JSString>) → Module::NamespaceObject {{
    let slots := [{", ".join(layout.slots)}];
    let basic := BasicLayout::allocate(NamespaceSlots(slots));
    let sorted := exports.sort_by(JSString::sort_key);
    let tag := DataProperty(Str(JSString::ascii("{layout.tag}")), {", ".join(layout.flags)});
    Module::NamespaceObject::mk(basic, id, sorted, tag)
}}

fn Module::module_namespace_create(id: ℕ, exports: List<JSString>, heap: Module::NamespaceHeap) → Module::NamespaceRun {{
    match heap.cache(id) {{
        Some(_) => Err(ExistingNamespace),
        None => {{
            let obj := Module::namespace_object(id, exports);
            let after := heap with {{
                next = Succ(heap.next),
                cache = λ m => if m == id {{ Some(heap.next) }} else {{ heap.cache(m) }},
                objects = λ i => if i == heap.next {{ Some(obj) }} else {{ heap.objects(i) }},
            }};
            Ok((heap.next, after))
        }},
    }}
}}"""


def emit(rule):
    read(rule)
    if rule.clause == schema.CREATE:
        return create(rule.namespace)
    return """fn Module::namespace_allowed(record: Module::Record, status: Module::Status) → Bool {
    match record {
        SyntheticModule(_) => true,
        TextModule(_) => match status {
            New => false,
            Unlinked => false,
            _ => true,
        },
    }
}

fn Module::unambiguous(resolve: JSString → Module::Search, names: List<JSString>) → Module::Candidates {
    match names {
        [] => Ok([]),
        [key, .._] with (more) => match resolve(key) {
            InvalidGraph => Err(AbsentModule),
            NoDepth => Err(ResolutionLimit),
            ResolvedExport(Success(_), _) => more.map(λ rest => [key, ..rest]),
            ResolvedExport(_, _) => more,
        },
    }
}

fn Module::namespace_names(net: Module::Network, id: ℕ) → Module::Candidates {
    match Module::exported_names(net.graph, net.ids, id) {
        MissingModule => Err(AbsentModule),
        NamesLimit => Err(EnumerationLimit),
        Enumerated(xs, _) => Module::unambiguous(
            λ key => Module::resolve_loaded(net.graph, net.ids, Module::Query::mk(id, key)), xs,
        ),
    }
}

fn Module::namespace_lookup(net: Module::Network, id: ℕ, heap: Module::NamespaceHeap) → Module::NamespaceRun {
    match heap.cache(id) {
        Some(obj) => Ok((obj, heap)),
        None => match Module::namespace_names(net, id) {
            Err(e) => Err(e),
            Ok(xs) => Module::module_namespace_create(id, xs, heap),
        },
    }
}

fn Module::get_module_namespace(net: Module::Network, id: ℕ, heap: Module::NamespaceHeap) → Module::NamespaceRun {
    match net.graph(id) {
        None => Err(AbsentModule),
        Some(record) => if Module::namespace_allowed(record, net.status(id)) {
            Module::namespace_lookup(net, id, heap)
        } else {
            Err(EarlyStatus)
        },
    }
}"""
