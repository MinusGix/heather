"""Generate small, checked declaration steps and one heap theorem per model."""

from k1 import require
from record_layout import name
from record_text import vec

PREFIX = "C::Source::Records::Comparison::"
MODELS = {"lp64": ("linux",), "llp64": ("mingw", "windows")}


def symbol(s):
    return f'b"{name(s)}"'


def value_type(ty):
    kind, arg = ty
    if kind == "unsigned":
        return f"Type::unsigned(Typedef::Kind::{arg})"
    if kind in ("opaque", "callback"):
        return f"Type::{kind}"
    return f"Type::{kind}({symbol(arg)})"


def leaf_type(ty, model):
    kind, arg = ty
    if kind == "unsigned":
        width = dict(uchar=1, ushort=2, uint=4, ulong=8 if model == "lp64" else 4, ullong=8)[arg]
        return f"Init::Kind::unsigned({width})"
    if kind == "enumeration":
        return f"Init::Kind::tag({symbol(arg)})"
    if kind == "opaque":
        return 'Init::Kind::pointer(b"void")'
    if kind == "callback":
        return 'Init::Kind::pointer(b"void(void)")'
    require(kind == "pointer", "expected a scalar parameter or leaf")
    return f"Init::Kind::pointer({symbol(arg)})"


def fields(records, tag, path=(), base=0):
    for field in records[tag]["fields"]:
        route = (*path, symbol(field["name"]))
        at = base + field["at"]
        kind, arg = field["type"]
        if kind == "record":
            yield from fields(records, arg, route, at)
        else:
            yield route, at, field["type"]


def leaves(records, tag, model):
    for route, at, ty in fields(records, tag):
        yield f"Init::Member::mk({vec(route)}, {at}, {leaf_type(ty, model)})"


def slot(ty, records, model):
    kind, tag = ty
    if kind == "record":
        shape = records[tag]
        size = f"Record::Shape::mk({shape['size']}, {shape['align']})"
        return f"Slot::mk(Record::Kind::embedded({symbol(tag)}, {size}), {vec(leaves(records, tag, model))})"
    leaf = leaf_type(ty, model)
    return f"Slot::scalar(physical({leaf}), {leaf})"


def parameters(info, model):
    records = info["records"]
    for key, ty in info["params"]:
        roots = []
        if ty[0] == "pointer":
            tag = ty[1]
            require(tag in records, f"expected a complete definition of struct {tag}")
            fields = vec(leaves(records, tag, model))
            roots.append(f"Init::Root::mk({symbol(key)}, {symbol(key)}, {records[tag]['size']}, {fields})")
        yield f"Parameter::mk({symbol(key)}, {value_type(ty)}, {leaf_type(ty, model)}, {vec(roots)})"


def observed(tag, rec):
    offsets = vec(f"({symbol(f['name'])}, {f['at']})" for f in rec["fields"])
    return f"Observation::mk({rec['size']}, {rec['align']}, {offsets})"


def catalog(header, model, info):
    """Propose values for the catalog checkpoints. Every step uses advance."""
    tags, constants, parts = set(), [], []
    records = info["records"]
    require(records and header.items, "expected at least one struct definition")
    for i, item in enumerate(header.items):
        key = symbol(item.name)
        changes = []

        def forward(tag):
            if tag not in tags:
                changes.append(f"tags = [{symbol(tag)}, ..c.tags]")
                tags.add(tag)

        if item.kind in ("alias", "callback"):
            ty = info["aliases"][item.name]
            if ty[0] in ("record", "pointer"):
                forward(ty[1])
            changes.append(f"aliases = [({key}, {value_type(ty)}), ..c.aliases]")
        elif item.kind == "enumeration":
            entries = [f"({symbol(k)}, ({key}, {v}))" for k, v in info["enums"][item.name]]
            changes += [f"enums = [{key}, ..c.enums]", f"constants = {vec(entries)} ++ c.constants"]
            constants = entries + constants
        else:
            forward(item.name)
            if item.kind == "structure":
                schema = vec(f"({symbol(f['name'])}, {slot(f['type'], records, model)})"
                             for f in records[item.name]["fields"])
                changes.append(f"records = [({key}, Schema::mk({schema})), ..c.records]")
        last = f"table{i-1}" if i else "empty"
        body = "c with { " + ", ".join(changes) + " }" if changes else "c"
        earlier = f"advance(stage{i-1}, Shared::d{i}).trans(Refl())" if i else "Refl()"
        prefix = f"prefix{i-1} ++ [Shared::d{i}]" if i else "[Shared::d0]"
        parts.append(f"""    fn prefix{i} → List<Item> {{ {prefix} }}

    fn table{i} → Catalog {{
        let c := {last};
        {body}
    }}

    theorem stage{i}: collect(model, prefix{i}) = Some(table{i}) {{ {earlier} }}""")
    last = len(header.items) - 1
    parts.append(f"""    theorem closed: collect(model, decls.items) = Some(table{last}) {{ stage{last} }}

    fn interface → Interface {{
        Interface::mk({symbol(header.name)}, {vec(parameters(info, model))}, {vec(constants)})
    }}

    theorem declared: decls.resolve(model) = Some(interface) {{
        rw(Header::resolve, closed);
        Refl()
    }}""")
    return "\n\n".join(parts)


def target(header, model, info):
    checks, roots = [], []
    for i, (tag, rec) in enumerate(info["records"].items()):
        roots.append(f"layout{i}")
        checks.append(f"""    theorem layout{i}: decls.observe(model, {symbol(tag)}) = Some({observed(tag, rec)}) {{
        rw(Header::observe, closed);
        Refl()
    }}""")
    checks = "\n\n".join(checks)
    return f"""namespace {model.upper()} {{
    fn model → DataModel {{ DataModel::{model} }}

{catalog(header, model, info)}

{checks}

    fn old → Program(Old::Expanded::file, decls, interface) {{
        prepare(interface, Old::statements, Old::parsed, λ w => by c_record_body(w))
    }}

    fn new → Program(New::Expanded::file, decls, interface) {{
        prepare(interface, New::statements, New::parsed, λ w => by c_record_body(w))
    }}

    theorem same(a: Args): Store::Writes::Equivalent(old.actions(a), new.actions(a)) {{
        by c_reorder
    }}

    fn revision → Revision(model, Old::Expanded::file, New::Expanded::file) {{
        Revision::mk(decls, interface, declared, old, new, same)
    }}

    theorem loads(a: Args):
        load(model, Old::Expanded::file, a) = Some(old.actions(a)) ∧
        load(model, New::Expanded::file, a) = Some(new.actions(a))
    {{
        revision.loads(a)
    }}

    theorem result(a: Args, before, after: Actions, s: Store::Space, m: Store::Pointers::Heap):
        Store::Writes::SameOutcome(run(model, Old::Expanded::file, a, before, after, s, m),
            run(model, New::Expanded::file, a, before, after, s, m))
    {{
        revision.result(a, before, after, s, m)
    }}
}}""", [PREFIX + model.upper() + "::" + k for k in [*roots, "loads", "result"]]


def client(before, after, models):
    require(before.header == after.header, "expected the same declarations, parameters and function name")
    parts = ["""import examples::c::record::observe;
import examples::c::tactic::record;
import examples::c::tactic::revision;
import std::core::option;
import std::core::result;
import std::data::list::list;

namespace C::Source::Records::Comparison {""",
             before.header.proof(), before.proof("Old"), after.proof("New")]
    roots = ["C::Source::Records::Schema::ordered", "C::Source::Records::Schema::standard",
             "C::Source::Records::Schema::exact", "C::Source::Records::Schema::same_length",
             "C::Source::Init::Location::matches", "C::Source::Typedef::Kind::bits_eq"]
    for model, info in models.items():
        section, names = target(before.header, model, info)
        parts.append(section)
        roots.extend(names)
    require(models, "expected a data model")
    parts.append("}\n")
    return "\n\n".join(parts), roots
