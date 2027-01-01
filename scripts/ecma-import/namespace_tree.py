"""Independent ESMeta projection for namespace creation and lookup."""
import namespace_schema as schema
import tree_patterns as t
from structured import require


PROSE = [
    'Set _M_\'s essential internal methods to the definitions specified in '
    '<emu-xref href="#sec-module-namespace-exotic-objects"></emu-xref>.',
    "Let _sortedExports_ be a List whose elements are the elements of _exports_, "
    "sorted according to lexicographic code unit order.",
    'Create own properties of _M_ corresponding to the definitions in '
    '<emu-xref href="#sec-module-namespace-objects"></emu-xref>.',
]


def empty():
    return t.node("EnumLiteral", name="empty")


def create():
    slots = t.node("XRefExpression", kind=t.node("InternalSlots"), id=schema.TABLE)
    return t.steps(t.assertion(t.pair(t.read("module", "Namespace"), empty())),
                   t.let("internalSlotsList", slots), t.let("M", t.op("MakeBasicObject", t.read("internalSlotsList"))),
                   t.prose(PROSE[0]), t.assign("M", t.read("module"), "Module"), t.prose(PROSE[1]),
                   t.assign("M", t.read("sortedExports"), "Exports"), t.prose(PROSE[2]),
                   t.assign("module", t.read("M"), "Namespace"), t.returns(t.read("M")))


def get():
    cyclic = t.node("TypeCheckCondition", expr=t.read("module"), negation=False, ty=["a Cyclic Module Record"])
    allowed = t.node("IsAreCondition", left=[t.read("module", "Status")], negation=True,
                     right=[t.node("EnumLiteral", name=name) for name in ("new", "unlinked")])
    initial = t.assertion(t.compound(cyclic, "Imply", allowed))
    keys = t.let("exportedNames", t.component_call("module", "GetExportedNames"))
    names = t.let("unambiguousNames", t.node("ListExpression", form=t.node("EmptyList", isNewUsed=True, typeDesc=None)))
    resolve = t.let("resolution", t.component_call("module", "ResolveExport", t.read("name")))
    success = t.node("TypeCheckCondition", expr=t.read("resolution"), negation=False, ty=["a Resolved Binding Record"])
    append = t.node("AppendStep", elem=t.read("name"), ref=t.variable("unambiguousNames"))
    loop = t.for_each(None, "name", t.read("exportedNames"), resolve, t.guard(success, append))
    install = t.assign("namespace", t.op("ModuleNamespaceCreate", t.read("module"), t.read("unambiguousNames")))
    return t.steps(initial, t.let("namespace", t.read("module", "Namespace")),
                   t.guard(t.pair(t.read("namespace"), empty()), t.steps(keys, names, loop, install)),
                   t.returns(t.read("namespace")))


def witness(rule, body, prose):
    if rule.clause == schema.CREATE:
        require(prose == PROSE, "unexpected namespace initialization prose")
        t.project(body, create())
        return """theorem namespace_creation_shape(id: ℕ, xs: List<JSString>):
    Module::namespace_object(id, xs) = Module::NamespaceObject::mk(
        BasicLayout::allocate(NamespaceSlots([ModuleRecordName, ExportsName])),
        id, xs.sort_by(JSString::sort_key), DataProperty(Str(JSString::ascii("Module")), false, false, false))
{ Refl() }

theorem namespace_installation(id: ℕ, xs: List<JSString>, h: Module::NamespaceHeap, empty: h.cache(id) = None):
    Module::module_namespace_create(id, xs, h) =
        Ok((h.next, Module::NamespaceHeap::mk(Succ(h.next),
            λ m => if m == id { Some(h.next) } else { h.cache(m) },
            λ i => if i == h.next { Some(Module::namespace_object(id, xs)) } else { h.objects(i) })))
{ rw(Module::module_namespace_create, empty); Refl() }"""
    require(rule.clause == schema.GET and not prose, "unexpected namespace lookup prose")
    t.project(body, get())
    return """theorem namespace_candidate(f: JSString → Module::Search, key: JSString, xs: List<JSString>):
    Module::unambiguous(f, [key, ..xs]) = match f(key) {
        ResolvedExport(Success(_), _) => Module::unambiguous(f, xs).map(λ rest => [key, ..rest]),
        ResolvedExport(_, _) => Module::unambiguous(f, xs),
        InvalidGraph => Err(AbsentModule),
        NoDepth => Err(ResolutionLimit),
    }
{ Refl() }

theorem namespace_from_exports(net: Module::Network, id: ℕ, h: Module::NamespaceHeap,
    names: List<JSString>, visited: List<ℕ>, empty: h.cache(id) = None,
    listed: Module::exported_names(net.graph, net.ids, id) = Enumerated(names, visited)):
    Module::namespace_lookup(net, id, h) =
        match Module::unambiguous(λ k => Module::resolve_loaded(net.graph, net.ids, Module::Query::mk(id, k)), names) {
            Ok(xs) => Module::module_namespace_create(id, xs, h),
            Err(e) => Err(e),
        }
{ rw(Module::namespace_lookup, empty, Module::namespace_names, listed); Refl() }

theorem namespace_cache_hit(net: Module::Network, id, obj: ℕ, h: Module::NamespaceHeap, hit: h.cache(id) = Some(obj)):
    Module::namespace_lookup(net, id, h) = Ok((obj, h))
{ rw(Module::namespace_lookup, hit); Refl() }"""
