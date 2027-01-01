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

# Four constant methods omit the receiver's variable altogether.
# Other internal methods must still give the receiver a fresh name.
PREFIX = "sec-module-namespace-exotic-objects-"
GET_PROTO = PREFIX + "getprototypeof"
SET_PROTO = PREFIX + "setprototypeof-v"
EXTENSIBLE = PREFIX + "isextensible"
PREVENT = PREFIX + "preventextensions"
OWN = PREFIX + "getownproperty-p"
DEFINE = PREFIX + "defineownproperty-p-desc"
HAS = PREFIX + "hasproperty-p"
READ = PREFIX + "get-p-receiver"
WRITE = PREFIX + "set-p-v-receiver"
DELETE = PREFIX + "delete-p"
KEYS = PREFIX + "ownpropertykeys"
UNNAMED = {GET_PROTO, EXTENSIBLE, PREVENT, WRITE}
IMMUTABLE = "sec-set-immutable-prototype"
SET_IMMUTABLE = "sec-immutable-prototype-exotic-objects-setprototypeof-v"
PROTOTYPE = "SetImmutablePrototype ( _O_: an Object, _V_: an Object or *null*, ): " \
            "either a normal completion containing a Boolean or a throw completion"
KEY = "_P_: a property key, "
VALUE = "an ECMAScript language value"
RECEIVER = f"_Receiver_: {VALUE}, "
NORMAL = "a normal completion containing "
BOOL = NORMAL + "a Boolean"
MAY_THROW = f"either {BOOL} or a throw completion"
DESCRIPTOR = f"either {NORMAL}either a Property Descriptor or *undefined*, or a throw completion"
GET_VALUE = f"either {NORMAL}{VALUE} or a throw completion"
SET_PARENT = "[[SetPrototypeOf]] ( _V_: an Object or *null*, ): "
NAMESPACE = "a module namespace exotic object"
FIXED = "an immutable prototype exotic object"
INTERNAL = {
    SET_IMMUTABLE: SET_PARENT + MAY_THROW,
    GET_PROTO: "[[GetPrototypeOf]] ( ): " + NORMAL + "*null*",
    SET_PROTO: SET_PARENT + BOOL,
    EXTENSIBLE: "[[IsExtensible]] ( ): " + NORMAL + "*false*",
    PREVENT: "[[PreventExtensions]] ( ): " + NORMAL + "*true*",
    WRITE: f"[[Set]] ( {KEY}_V_: {VALUE}, {RECEIVER}): {NORMAL}*false*",
    HAS: f"[[HasProperty]] ( {KEY}): {BOOL}",
    DELETE: f"[[Delete]] ( {KEY}): {BOOL}",
    KEYS: "[[OwnPropertyKeys]] ( ): " + NORMAL + "a List of property keys",
    READ: f"[[Get]] ( {KEY}{RECEIVER}): {GET_VALUE}",
    OWN: f"[[GetOwnProperty]] ( {KEY}): {DESCRIPTOR}",
    DEFINE: f"[[DefineOwnProperty]] ( {KEY}_Desc_: a Property Descriptor, ): {MAY_THROW}",
}
RECEIVERS = {key: FIXED if key == SET_IMMUTABLE else NAMESPACE for key in INTERNAL}
ACCESS = {IMMUTABLE: PROTOTYPE, **INTERNAL}
