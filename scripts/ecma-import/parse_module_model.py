"""ParseModule turns a successful Module parse into a new module record.

Keep the exported spelling even when changing the request and imported
name. Read the destination of the namespace case and the list of initial
fields separately, since both changed between ES2025 and ES2026.
"""
from dataclasses import dataclass
import re

from references import Reader


NOTE = (
    "NOTE: When exporting a binding or namespace object which was originally imported from another module, the "
    "ExportEntry Record is rewritten to match the form it would have if the binding or namespace object had been "
    "re-exported directly from the original module rather than imported then exported. This allows conflicts which "
    "arise from exporting the same binding or namespace twice under the same name through `export * from` to be "
    'ignored rather than being treated as ambiguous in step <emu-xref href="#step-resolveexport-conflict"></emu-xref> '
    'of <emu-xref href="#sec-resolveexport">the ResolveExport concrete method of Source Text Module Records</emu-xref>.'
)


@dataclass(frozen=True)
class Plan:
    before: dict
    namespace: str
    initial: tuple


def rewrite(r, imports, entry, local, indirect, edition):
    if edition != "earlier":
        r.expect(NOTE, 3)
    ie = r.bind(f"the element of {imports} whose [[LocalName]] is {entry}.[[LocalName]]", 3)

    def append(name, depth):
        fields = (f"[[ModuleRequest]]: {ie}.[[ModuleRequest]], [[ImportName]]: {name}, "
                  f"[[LocalName]]: *null*, [[ExportName]]: {entry}.[[ExportName]]")
        r.expect(f"Append the ExportEntry Record {{ {fields} }} to {indirect}.", depth)

    if edition == "draft":
        append(f"{ie}.[[ImportName]]", 3)
        return "shared"
    r.expect(f"If {ie}.[[ImportName]] is ~namespace-object~, then", 3)
    r.expect("NOTE: This is a re-export of an imported module namespace object.", 4)
    if r.index < len(r.lines) and r.lines[r.index] == f"        1. Append {entry} to {local}.":
        r.expect(f"Append {entry} to {local}.", 4)
        ns = "local"
    else:
        append("~all~", 4)
        ns = "indirect"
    r.expect("Else,", 3)
    r.expect("NOTE: This is a re-export of a single name.", 4)
    append(f"{ie}.[[ImportName]]", 4)
    return ns


INITIAL = {
    "Realm": "realm", "Environment": "~empty~", "Namespace": "~empty~", "CycleRoot": "~empty~",
    "HasTLA": "async", "AsyncEvaluationOrder": "~unset~", "TopLevelCapability": "~empty~",
    "AsyncParentModules": "« »", "PendingAsyncDependencies": "~empty~", "Status": "~new~",
    "EvaluationError": "~empty~", "HostDefined": "host", "ECMAScriptCode": "body",
    "Context": "~empty~", "ImportMeta": "~empty~", "RequestedModules": "requests", "LoadedModules": "« »",
    "ImportEntries": "imports", "LocalExportEntries": "local", "IndirectExportEntries": "indirect",
    "StarExportEntries": "stars", "DFSIndex": "~empty~", "DFSAncestorIndex": "~empty~",
}


def record(r, env, earlier):
    raw, = r.match(r"Return Source Text Module Record \{ (.+) \}\.")
    fields = []
    for chunk in raw.split(", "):
        part = re.fullmatch(r"\[\[([A-Za-z]+)\]\]: (.+)", chunk)
        if not part:
            raise ValueError(f"malformed initial module field {chunk}")
        fields.append(part.groups())
    expected = [(k, env.get(v, v)) for k, v in INITIAL.items() if earlier or k != "DFSIndex"]
    if fields != expected:
        raise ValueError("unexpected initial Source Text Module Record")
    return tuple(k for k, _ in fields)


def read(rule):
    r = Reader(rule)
    edition = rule.module_edition
    body = r.bind(f"ParseText({r.names['_sourceText_']}, |Module|)")
    r.expect(f"If {body} is a List of errors, return {body}.")
    requests = r.bind(f"the ModuleRequests of {body}")
    before = {r.index: {body: "ModuleNode"}}
    imports = r.bind(f"the ImportEntries of {body}")
    names = r.bind(f"ImportedLocalNames({imports})")
    before[r.index] = {imports: "List<ImportEntry>"}
    indirect, local, stars = (r.bind("a new empty List") for _ in range(3))
    exports = r.bind(f"the ExportEntries of {body}")
    entry = r.bind_between("For each ExportEntry Record ", f" of {exports}, do")
    r.expect(f"If {entry}.[[ModuleRequest]] is *null*, then", 1)
    r.expect(f"If {names} does not contain {entry}.[[LocalName]], then", 2)
    r.expect(f"Append {entry} to {local}.", 3)
    r.expect("Else,", 2)
    namespace = rewrite(r, imports, entry, local, indirect, edition)
    r.expect(f"Else if {entry}.[[ImportName]] is ~all-but-default~, then", 1)
    r.expect(f"Assert: {entry}.[[ExportName]] is *null*.", 2)
    r.expect(f"Append {entry} to {stars}.", 2)
    r.expect("Else,", 1)
    r.expect(f"Append {entry} to {indirect}.", 2)
    tla = r.bind(f"{body} Contains `await`")
    fields = record(r, {
        "realm": r.names["_realm_"], "host": r.names["_hostDefined_"], "body": body, "async": tla,
        "requests": requests, "imports": imports, "local": local, "indirect": indirect, "stars": stars,
    }, edition == "earlier")
    r.finish()
    return Plan(before, namespace, fields)


def through(namespace):
    def indirect(name):
        return f"IndirectEntry(Module::ReExport::mk(e.external, i.request, {name}))"

    if namespace == "shared":
        return indirect("i.import_name")
    branch = "LocalEntry(e)" if namespace == "local" else indirect("NamespaceImport")
    return f"""match i.import_name {{
        NamespaceImport => {branch},
        NamedImport(key) => {indirect("NamedImport(key)")},
    }}"""


def initial(fields):
    expressions = {"~empty~": "EmptyField", "~unset~": "UnsetField", "~new~": "NewStatus", "« »": "[]",
                   "async": "tla", "local": "exports"}
    args = []
    for k, value in INITIAL.items():
        if k == "DFSIndex":
            args.append("Some(EmptyField)" if k in fields else "None")
        elif value not in ("indirect", "stars"):
            args.append(expressions.get(value, value))
    return "\n        " + ",\n        ".join(args) + ",\n    "


def emit(rule):
    p = read(rule)
    return f"""fn Module::re_export(e: Module::LocalExport, i: Module::ImportEntry) → Module::ExportEntry {{
    {through(p.namespace)}
}}

fn Module::prepare_entry(
    through: Module::Rewrite,
    imports: List<Module::ImportEntry>,
    entry: Module::ExportEntry,
) → Module::ExportEntry {{
    match entry {{
        LocalEntry(e) => match hit: Module::imported(imports, e.local_name) {{
            false => LocalEntry(e),
            true => through(e, Module::lookup_import(imports, e.local_name, hit)),
        }},
        IndirectEntry(e) => IndirectEntry(e),
        StarEntry(request) => StarEntry(request),
    }}
}}

fn Module::partition_using(
    through: Module::Rewrite,
    imports: List<Module::ImportEntry>,
    entries: List<Module::ExportEntry>,
) → Module::Exports {{
    match entries {{
        [] => Module::Exports::mk([], [], []),
        [e, ..more] with (tail) => match Module::prepare_entry(through, imports, e) {{
            LocalEntry(x) => tail with {{ locals = [x, ..tail.locals] }},
            IndirectEntry(x) => tail with {{ indirect = [x, ..tail.indirect] }},
            StarEntry(r) => tail with {{ stars = [r, ..tail.stars] }},
        }},
    }}
}}

fn Module::partition(imports: List<Module::ImportEntry>, entries: List<Module::ExportEntry>) → Module::Exports {{
    Module::partition_using(Module::re_export, imports, entries)
}}

fn Module::new_record<B, R, H>(
    realm: R,
    host: H,
    body: B,
    requests: List<Module::Request>,
    imports: List<Module::ImportEntry>,
    exports: Module::Exports,
    tla: Bool,
) → Module::NewModule<B, R, H> {{
    Module::NewModule::mk({initial(p.initial)})
}}

fn Module::parse_module<B, E, R, H>(
    grammar: Module::Grammar<B, E>,
    text: List<JSCodePoint>,
    realm: R,
    host: H,
) → Result<Module::NewModule<B, R, H>, Module::Errors<E>> {{
    match grammar.parse_text(text) {{
        Err(errors) => Err(errors),
        Ok(body) => {{
            let requests := grammar.requests(body);
            let imports := grammar.imports(body);
            let exports := Module::partition(imports, grammar.exports(body));
            Ok(Module::new_record(realm, host, body, requests, imports, exports, grammar.contains_await(body)))
        }},
    }}
}}"""
