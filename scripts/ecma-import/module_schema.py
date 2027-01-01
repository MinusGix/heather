"""The shared request fields and the two forms of an ImportEntry name."""
from dataclasses import dataclass

LOCAL_NAMES = "sec-importedlocalnames"
EQUAL = "sec-ModuleRequestsEqual"
IMPORTED = "sec-GetImportedModule"
OPERAND = "a ModuleRequest Record or a LoadedModuleRequest Record"
REQUESTS = {
    LOCAL_NAMES: "Static Semantics: ImportedLocalNames ( _importEntries_: a List of ImportEntry Records, ): a List of Strings",
    EQUAL: f"ModuleRequestsEqual ( _left_: {OPERAND}, _right_: {OPERAND}, ): a Boolean",
    IMPORTED: "GetImportedModule ( _referrer_: a Cyclic Module Record, _request_: a ModuleRequest Record, ): a Module Record",
}

# Order matters for the generated constructors. The two input variants
# of ModuleRequestsEqual have the same first two fields.
FIELDS = (("Specifier", "a String"), ("Attributes", "a List of ImportAttribute Records"))
TABLES = {
    "table-importattribute-fields": ("Attribute", (("Key", "a String"), ("Value", "a String"))),
    "table-modulerequest-fields": ("Request", FIELDS),
    "table-loadedmodulerequest-fields": ("Loaded", FIELDS + (("Module", "a Module Record"),)),
    "table-importentry-record-fields": ("ImportEntry", (
        ("ModuleRequest", "a ModuleRequest Record"), ("ImportName", "a String or ~namespace-object~"),
        ("LocalName", "a String"))),
}
TYPES = {
    "a String": "JSString", "a List of ImportAttribute Records": "List<Attribute>",
    "a Module Record": "ℕ", "a ModuleRequest Record": "Request",
    "a String or ~namespace-object~": "ImportName", "a String or ~namespace~": "ImportName",
}
NAMES = {"Module": "module_id", "ModuleRequest": "request", "ImportName": "import_name", "LocalName": "local_name"}


@dataclass(frozen=True)
class Record:
    table: str
    name: str
    fields: tuple[tuple[str, str], ...]

    def block(self):
        fields = "\n".join(f"        {key}: {ty}," for key, ty in self.fields)
        return f"    // ECMA-262 #{self.table}\n    struct {self.name} {{\n{fields}\n    }}"


def layout(rows, *, draft):
    result = []
    for table, (name, fields) in TABLES.items():
        expected = [(f"[[{k}]]", ty.replace("~namespace-object~", "~namespace~") if draft else ty) for k, ty in fields]
        actual = [tuple(row) for row in rows(table)]
        if actual != expected:
            raise ValueError(f"{table}: expected fields {expected}")
        result.append(Record(table, name, tuple((NAMES.get(k[2:-2], k[2:-2].lower()), TYPES[t]) for k, t in actual)))
    return tuple(result)


def records(layout):
    if not layout:
        raise ValueError("missing module request fields")
    blocks = ["""    inductive ImportName {
        NamedImport(name: JSString),
        NamespaceImport,
    }"""]
    blocks.extend(record.block() for record in layout)
    blocks.append("""    fn Loaded::request(row: Loaded) → Request { Request::mk(row.specifier, row.attributes) }""")
    return "namespace Module {\n" + "\n\n".join(blocks) + "\n}"

# Method calls use the abstract Module Record interface. Concrete
# definitions retain their receiver, even when two signatures agree.
RESOLVE = "sec-resolveexport"
SYNTHETIC = "sec-smr-resolveexport"
VISITED = "a List of Records with fields [[Module]] (a Module Record) and [[ExportName]] (a String)"
RESOLUTION = "a ResolvedBinding Record, *null*, or ~ambiguous~"
RESOLVE_HEADER = f"ResolveExport ( _exportName_: a String, optional _resolveSet_: {VISITED}, ): {RESOLUTION}"
OLD_SYNTHETIC = "ResolveExport ( _exportName_: a String, ): a ResolvedBinding Record or *null*"
RESOLVERS = {RESOLVE: RESOLVE_HEADER, SYNTHETIC: RESOLVE_HEADER}
TEXT_NAMES = "sec-getexportednames"
SYNTHETIC_NAMES = "sec-smr-getexportednames"
MODULE_LIST = "a List of Source Text Module Records"
NAMES_HEADER = f"GetExportedNames ( optional _exportStarSet_: {MODULE_LIST}, ): a List of Strings"
OLD_NAMES = "GetExportedNames ( ): a List of Strings"
ENUMERATORS = {TEXT_NAMES: NAMES_HEADER, SYNTHETIC_NAMES: NAMES_HEADER}
METHODS = {**RESOLVERS, **ENUMERATORS}
TEXT = (RESOLVE, TEXT_NAMES)
RECEIVERS = {k: "a Source Text Module Record" if k in TEXT else "a Synthetic Module Record" for k in METHODS}
RECORDS = {k: "SourceTextModule" if k in TEXT else "SyntheticModule" for k in METHODS}
EXPORTS = "table-exportentry-records"
PARSE = "sec-parsemodule"
PARSE_HEADER = ("ParseModule ( _sourceText_: ECMAScript source text, _realm_: a Realm Record, _hostDefined_: anything, "
                "): a Source Text Module Record or a non-empty List of *SyntaxError* objects")

DRAFT_PARSE_HEADER = PARSE_HEADER.replace("ECMAScript source text", "a String or a sequence of Unicode code points")


def exports(rows, *, draft):
    namespace = "~namespace~" if draft else "~all~"
    expected = [
        ["[[ExportName]]", "a String or *null*"],
        ["[[ModuleRequest]]", "a ModuleRequest Record or *null*"],
        ["[[ImportName]]", f"a String, *null*, {namespace}, or ~all-but-default~"],
        ["[[LocalName]]", "a String or *null*"],
    ]
    if rows != expected:
        raise ValueError(f"{EXPORTS}: unexpected fields for ExportEntry")
