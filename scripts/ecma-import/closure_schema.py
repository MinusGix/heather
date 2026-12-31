"""Runtime slots used by OrdinaryFunctionCreate.

Preserve the field order of the source table and track the HomeObject
change independently of the body. Several slots have a sentinel during
construction even when the listed type describes a later use.
"""
from dataclasses import dataclass

ACTIVE = "sec-getactivescriptormodule"
CREATE = "sec-ordinaryfunctioncreate"
HEADERS = {
    ACTIVE: "GetActiveScriptOrModule ( ): a Script Record, a Module Record, or *null*",
    CREATE: ("OrdinaryFunctionCreate ( _functionPrototype_: an Object, "
             "_sourceText_: a sequence of Unicode code points, _ParameterList_: a Parse Node, _Body_: a Parse Node, "
             "_thisMode_: ~lexical-this~ or ~non-lexical-this~, _env_: an Environment Record, "
             "_privateEnv_: a PrivateEnvironment Record or *null*, ): an ECMAScript function object"),
}

FIELDS = {
    "Environment": "an Environment Record",
    "PrivateEnvironment": "a PrivateEnvironment Record or *null*",
    "FormalParameters": "a Parse Node",
    "ECMAScriptCode": "a Parse Node",
    "ConstructorKind": "~base~ or ~derived~",
    "Realm": "a Realm Record",
    "ScriptOrModule": "a Script Record or a Module Record",
    "ThisMode": "~lexical~, ~strict~, or ~global~",
    "Strict": "a Boolean",
    "HomeObject": "an Object",
    "SourceText": "a sequence of Unicode code points",
    "Fields": "a List of ClassFieldDefinition Records",
    "PrivateMethods": "a List of PrivateElements",
    "ClassFieldInitializerName": "a String, a Symbol, a Private Name, or ~empty~",
    "IsClassConstructor": "a Boolean",
}


@dataclass(frozen=True)
class Layout:
    names: tuple[str, ...]
    optional_home: bool


def layout(rows):
    actual = {name: ty for name, ty in rows}
    expected = {f"[[{name}]]": ty for name, ty in FIELDS.items()}
    wider = actual.get("[[HomeObject]]") == "an Object or *undefined*"
    if wider:
        expected["[[HomeObject]]"] = "an Object or *undefined*"
    if len(actual) != len(rows) or actual != expected:
        raise ValueError("unexpected ECMAScript function slot table")
    return Layout(tuple(name[2:-2] for name in actual), wider)
