"""Tables and normative prose used by ModuleNamespaceCreate."""
from dataclasses import dataclass
import re

GET = "sec-getmodulenamespace"
CREATE = "sec-modulenamespacecreate"
HEADERS = {
    CREATE: ("ModuleNamespaceCreate ( _module_: a Module Record, _exports_: a List of Strings, "
             "): a module namespace exotic object"),
    GET: "GetModuleNamespace ( _module_: an instance of a concrete subclass of Module Record, ): a Module Namespace Object",
}
TABLE = "table-internal-slots-of-module-namespace-exotic-objects"
EXOTIC = "sec-module-namespace-exotic-objects"
OBJECTS = "sec-module-namespace-objects"
SLOTS = {
    "[[Module]]": ("a Module Record", "ModuleRecordName"),
    "[[Exports]]": ("a List of Strings", "ExportsName"),
}
METHODS = ("GetPrototypeOf", "SetPrototypeOf", "IsExtensible", "PreventExtensions", "GetOwnProperty",
           "DefineOwnProperty", "HasProperty", "Get", "Set", "Delete", "OwnPropertyKeys")


@dataclass(frozen=True)
class Layout:
    slots: tuple[str, ...]
    tag: str
    flags: tuple[str, str, str]


def excerpts(text):
    methods = re.findall(r'^ *<p>[^<]*<dfn id="module-namespace-exotic-object".*?</p>', text, re.M | re.S)
    tag = re.findall(rf'^ *<emu-clause id="{OBJECTS}">.*?</emu-clause>\s*</emu-clause>', text, re.M | re.S)
    if len(methods) != 1 or len(tag) != 1:
        raise ValueError("expected one module namespace definition and tag")
    return methods[0], tag[0]


def read(text, rows):
    if len(rows) != len(SLOTS) or {n: ty for n, ty in rows} != {n: ty for n, (ty, _) in SLOTS.items()}:
        raise ValueError(f"{TABLE}: unexpected namespace slots")
    methods, properties = (" ".join(x.split()) for x in excerpts(text))
    names = [f"[[{name}]]" for name in METHODS]
    required = (f'<p>An object is a <dfn id="module-namespace-exotic-object" variants="module namespace exotic objects">'
                f'module namespace exotic object</dfn> if its {", ".join(names[:-1])}, and {names[-1]} internal methods '
                'use the definitions in this section, and its other essential internal methods use the definitions '
                'found in <emu-xref href="#sec-ordinary-object-internal-methods-and-internal-slots"></emu-xref>. '
                'These methods are installed by ModuleNamespaceCreate.</p>')
    if methods != required:
        raise ValueError("unexpected namespace method overrides")
    start = (f'<emu-clause id="{OBJECTS}"> <h1>Module Namespace Objects</h1> '
             '<p>A Module Namespace Object is a module namespace exotic object that provides runtime property-based '
             "access to a module's exported bindings. There is no constructor function for Module Namespace Objects. "
             'Instead, such an object is created for each module that is imported by an |ImportDeclaration| '
             'that contains a |NameSpaceImport|.</p> '
             f'<p>In addition to the properties specified in <emu-xref href="#{EXOTIC}"></emu-xref> each Module '
             'Namespace Object has the following own property:</p> '
             '<emu-clause oldids="sec-@@tostringtag" id="sec-%symbol.tostringtag%"> <h1>%Symbol.toStringTag%</h1> '
             '<p>The initial value of the %Symbol.toStringTag% property is the String value ')
    attributes = r"\*(true|false)\*"
    pattern = (re.escape(start) + r'\*"([A-Za-z]+)"\*\.</p> <p>This property has the attributes \{ '
               + ", ".join(re.escape(f"[[{k}]]: ") + attributes for k in ("Writable", "Enumerable", "Configurable"))
               + r" \}\.</p> </emu-clause> </emu-clause>")
    match = re.fullmatch(pattern, properties)
    if not match:
        raise ValueError("unexpected module namespace properties")
    return Layout(tuple(SLOTS[n][1] for n, _ in rows), match[1], match.groups()[1:])
