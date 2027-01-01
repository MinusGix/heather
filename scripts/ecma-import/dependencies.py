"""Audit the selected calls and estimate the work to add a named operation.

Plans follow named calls and checked table targets. Keep dynamic calls,
unparsed prose and assertions of normal completion visible at their callers.
"""
from collections import Counter, deque
from dataclasses import dataclass, field

import syntax_families
import arguments_schema
import namespace_schema as ns
import generator_schema
import statement_schema
import iterator_schema
import builtin_schema
import instantiation_grammar
import prop_grammar
import strict_schema
from references import COMPUTED, NAMED
from source import REFLECT_GET, REFLECT_SET, REFLECT_METHODS
from source import FROM_DESCRIPTOR, LOOKUP_REFLECT, LOOKUP_OBJECT
from source import HAS_OWN, OBJECT_HAS_OWN, PROTO_HAS_OWN, IS_ENUMERABLE, OWN_TESTS
from source import ARRAY_CREATE, ARRAY_SET_LENGTH, ARRAY_DEFINE
from source import ENUMERABLE, ENUMERABLE_OPS, FUNCTION_LABELS, SET_LENGTH
from source import PROXY_KEYS, PROXY_GET, LIST_FROM_ARRAY, ARRAY_FROM_LIST, GET_KEYS, OWN_NAMES, OWN_SYMBOLS, REFLECT_KEYS
from source import COLLECT_DESCRIPTORS, DEFINE_PROPERTIES, GET_DESCRIPTORS, OBJECT_CREATE
from source import DEFINE_ORDINARY, DEFINE_RULES, DEFINE_REFLECT, DEFINE_OBJECT, DEFINE_THROW, NON_ENUMERABLE, TO_DESCRIPTOR
from source import CANONICAL, INDEX_GET, INDEX_HAS, INDEX_SET, INDEX_DELETE, INDEX_DEFINE, INDEX_OWN
from source import TYPED_ACCESSORS, TYPED_GET, TYPED_INIT, TYPED_SET, TYPED_VALIDATE
from source import (ASSIGNMENT, BINDING_HEADERS, COLLECTION_BUILTINS, VIEW_ACCESSORS, VIEW_METHODS, VIEW_VALUES, VIEW_WRITE, DATE, DELETE, MAKE_SUPER, MEMBER, OBJECT_HEADERS, ORDER_OPERATORS, RELATIONAL,
                    INDEX_BUILTINS, INTEGER_RANGE, NUMBER_WIDTH_HEADERS, ROUNDING_HEADERS, POINT_HEADERS, STRING_BUILTINS, TO_INTEGER, SUPER, THIS_HEADERS, UTF16_HEADERS,
                    ARRAY_AT, ARRAY_LENGTH, SIZE_NUMBER, DIGIT_HEADERS, TO_INDEX, TO_LENGTH, UNBOX_BUILTINS)
from structured import require, unwrap, variable


@dataclass(frozen=True)
class Call:
    name: str
    argc: int
    marker: str


@dataclass
class Calls:
    named: list[Call] = field(default_factory=list)
    other: Counter = field(default_factory=Counter)
    prose: list[str] = field(default_factory=list)
    assertions: int = 0
    methods: Counter = field(default_factory=Counter)


def scan(body, *, sites=None):
    calls = Calls()

    def visit(node, marker=""):
        if isinstance(node, list):
            for item in node:
                visit(item)
        elif isinstance(node, dict):
            for key, data in node.items():
                if key == "ReturnIfAbruptExpression":
                    require(type(data["check"]) is bool, "expected a ? or ! marker")
                    if not data["check"]:
                        calls.assertions += 1
                    visit(data["expr"], "?" if data["check"] else "!")
                    continue
                if key in ("InvokeAbstractOperationExpression", "InvokeNumericMethodExpression"):
                    base = data["base"] + "::" if key == "InvokeNumericMethodExpression" else ""
                    calls.named.append(Call(base + data["name"], len(data["args"]), marker))
                    if sites is not None:
                        sites.append(("numeric" if base else "operation", base + data["name"], marker, len(data["args"])))
                elif key == "InvokeSyntaxDirectedOperationExpression":
                    calls.other[marker + data["name"]] += 1
                    if sites is not None:
                        sites.append(("syntax", data["name"], marker, len(data["args"])))
                elif key == "InvokeAbstractClosureExpression":
                    # Keep the local name separate from global operations.
                    calls.other[key] += 1
                    if sites is not None:
                        name = variable(data["ref"])
                        sites.append(("closure", f"_{name}_", marker, len(data["args"])))
                elif key.startswith("Invoke"):
                    calls.other[key] += 1
                    if key == "InvokeMethodExpression" and (sites is not None or "access" in data):
                        access = unwrap(data["access"], "Access")
                        name = access["name"]
                        if access["kind"] == {"Field": {}}:
                            name = f"[[{name}]]"
                        else:
                            require(access["kind"] == {"Component": {"hasPostfix": False}}, "unknown method kind")
                        calls.methods[marker + name] += 1
                        if sites is not None:
                            sites.append(("method", name, marker, len(data["args"])))
                    elif sites is not None:
                        raise ValueError(f"unexpected invocation {key}")
                elif key == "YetExpression":
                    calls.prose.append(data["str"])
                elif key == "YetStep":
                    unwrap(data["expr"], "YetExpression")
                elif key.startswith("Yet"):
                    calls.other[key] += 1
                # A marker guards only the immediate expression, never its arguments.
                # An unparsed outer condition can still contain parsed substeps.
                visit(data)

    visit(body)
    return calls


def operation_name(head):
    if "AbstractOperationHead" in head:
        return unwrap(head, "AbstractOperationHead")["name"]
    if "NumericMethodHead" in head:
        method = unwrap(head, "NumericMethodHead")
        return method["baseTy"].removeprefix("a ") + "::" + method["name"]
    if "ConcreteMethodHead" in head:
        method = unwrap(head, "ConcreteMethodHead")
        receiver = unwrap(method["receiver"], "Param")["ty"]
        record = receiver.removeprefix("a ").removeprefix("an ").replace(" ", "")
        return record + "." + method["concMethodName"]
    return None


def builtin_path(path):
    if "Base" in path:
        return unwrap(path, "Base")["name"]
    if "SymbolAccess" in path:
        access = unwrap(path, "SymbolAccess")
        return f"{builtin_path(access['base'])} [ %Symbol.{access['symbol']}% ]"
    access = unwrap(path, "NormalAccess")
    return builtin_path(access["base"]) + "." + access["name"]


def intrinsic(name):
    base, sep, method = name.partition(".")
    if sep and base in {"GeneratorPrototype", *(f"{k}IteratorPrototype" for k in generator_schema.BRANDED.values())}:
        return f"%{base}%.{method}"
    return name


def entry_names(head):
    """Extra roots for the planner. A built-in is never an abstract call target."""
    if head.get("SyntaxDirectedOperationHead", {}).get("methodName") == generator_schema.METHOD:
        return (generator_schema.METHOD,)
    if "InternalMethodHead" in head:
        method = unwrap(head, "InternalMethodHead")
        receiver = unwrap(method["receiver"], "Param")["ty"]
        base = receiver.removeprefix("a ").removeprefix("an ").replace(" ", "")
        return (f"{base}.[[{method['methodName']}]]",)
    if "BuiltinHead" not in head:
        return ()
    path = unwrap(head, "BuiltinHead")["path"]
    prefix = ""
    for kind, label in (("Getter", "get "), ("Setter", "set ")):
        if kind in path:
            prefix = label
            path = unwrap(path, kind)["base"]
            break
    name = builtin_path(path).replace(" [ %Symbol.", "[Symbol.").replace("% ]", "]")
    name = intrinsic(name)
    if name.startswith("TypedArray.prototype."):
        name = "%TypedArray%." + name.removeprefix("TypedArray.")
    # Keep the abstract operation Set and the constructor INTRINSICS.Set
    # distinct, even if the constructor itself invokes the abstract operation.
    return prefix + name, "INTRINSICS." + prefix + name


def signature(head, receiver="", receiver_type="an Object Environment Record"):
    """Rebuild a selected algorithm's header from its formal parameters."""
    kind, = head
    op = head[kind]
    params = [unwrap(p, "Param") for p in op["params"]]
    # Preserve the tree's optional suffix in the reconstructed header.
    # The source signature decides which parameters may actually be
    # omitted. A second per-operation arity table would duplicate it.
    optional = None
    if kind == "BuiltinHead" and "Getter" not in op["path"] and builtin_path(op["path"]) in (
            "Set.prototype.forEach", "Map.prototype.forEach"):
        require(len(params) == 2, "expected callback and optional receiver")
        optional = 1
    if kind == "BuiltinHead" and "Getter" not in op["path"] and builtin_path(op["path"]) == "BigInt.prototype.toString":
        require(len(params) == 1, "expected optional radix")
        optional = 0
    if kind == "BuiltinHead" and "Getter" not in op["path"]:
        path = builtin_path(op["path"])
        key = "sec-" + path.lower()
        if key in (REFLECT_GET, REFLECT_SET):
            optional = 3 if key == REFLECT_SET else 2
            require(len(params) == optional + 1, "expected optional receiver")
        if key in VIEW_METHODS and "_littleEndian_" in VIEW_METHODS[key]:
            optional = 2 if path.startswith("DataView.prototype.set") else 1
            require(len(params) == optional + 1, "expected optional byte order")
    for i, p in enumerate(params):
        if kind in ("AbstractOperationHead", "ConcreteMethodHead") and optional is None and p["kind"] == {"Optional": {}}:
            optional = i
        expected = "Optional" if optional is not None and i >= optional else "Normal"
        require(p["kind"] == {expected: {}}, "unexpected parameter kind")
    if kind == "BuiltinHead":
        require(op["retTy"] == "unknown" and all(p["ty"] == "unknown" for p in params),
                "unexpected explicit type in built-in")
        if "Getter" in op["path"]:
            require(not params, "unexpected getter parameters")
            base = builtin_path(unwrap(op["path"], "Getter")["base"])
            if base.startswith("TypedArray.prototype."):
                base = "%TypedArray%." + base.removeprefix("TypedArray.")
            return "get " + base
        name = builtin_path(op["path"])
        name = intrinsic(name)
        if not params:
            return name + " ( )"
        if optional == 0:
            return f"{name} ( [ _{params[0]['name']}_ ] )"
        if optional is not None:
            required = ", ".join(f"_{p['name']}_" for p in params[:optional])
            return f"{name} ( {required} [ , _{params[optional]['name']}_ ] )"
        return name + " ( " + ", ".join(f"_{p['name']}_" for p in params) + " )"
    if kind == "InternalMethodHead":
        spelling = {"a Proxy exotic object": "a Proxy Exotic Object", "an ordinary object": "an Ordinary Object",
                    "a TypedArray": "a Typed Array", "an Array exotic object": "an Array",
                    "an arguments exotic object": "an Arguments Exotic Object",
                    "a module namespace exotic object": "a Module Namespace Exotic Object",
                    "an immutable prototype exotic object": "an Immutable Prototype Exotic Object"}
        if (not receiver and receiver_type == "a module namespace exotic object"
                and op["methodName"] in ("GetPrototypeOf", "IsExtensible", "PreventExtensions", "Set")):
            receiver = "_this_"
        require(receiver and receiver_type in spelling, "unexpected internal method receiver or arguments")
        require(unwrap(op["receiver"], "Param") == {"name": receiver[1:-1], "kind": {"Normal": {}},
                                                    "ty": spelling[receiver_type]}, "unexpected internal receiver")
        name = f"[[{op['methodName']}]]"
    elif receiver or kind == "ConcreteMethodHead":
        require(kind == "ConcreteMethodHead", "expected a concrete method")
        require(bool(receiver), "missing receiver")
        require(unwrap(op["receiver"], "Param") == {"name": receiver[1:-1], "kind": {"Normal": {}},
                                                    "ty": receiver_type}, "unexpected receiver")
        name = op["concMethodName"]
    else:
        name = operation_name(head)
    require(name and not op.get("isHostDefined"), "expected a defined operation")
    def parameter_type(p):
        if name == "ImportedLocalNames" and p["ty"] == "a List of Import Entry Records":
            return "a List of ImportEntry Records"
        if name == "GetImportedModule" and p["ty"] == "a Module Request Record":
            return "a ModuleRequest Record"
        if (name == "ModuleRequestsEqual"
                and p["ty"] == "a Loaded Module Request Record or a Module Request Record"):
            return "a ModuleRequest Record or a LoadedModuleRequest Record"
        if (name == "GeneratorStart" and p["name"] == "generatorBody"
                and p["ty"] == "an Abstract Closure or a |FunctionBody| Parse Node"):
            return "a |FunctionBody| Parse Node or an Abstract Closure"
        if (name in ("GeneratorValidate", "CreateIteratorFromClosure", "GeneratorResume", "GeneratorResumeAbrupt")
                and p["name"] == "generatorBrand"
                and p["ty"] == "~empty~ or a String"):
            return "a String or ~empty~"
        if name in ("MakeDataViewWithBufferWitnessRecord", "IsViewOutOfBounds", "GetViewByteLength"):
            if p["ty"] in ("a Data View", "a Data View With Buffer Witness Record"):
                return p["ty"].replace("Data View", "DataView")
        if name in ("InitializeTypedArrayFromArrayBuffer", "TypedArrayElementType", "TypedArrayElementSize",
                    "IsValidIntegerIndex", "TypedArrayGetElement", "TypedArraySetElement",
                    "MakeTypedArrayWithBufferWitnessRecord",
                    "IsTypedArrayOutOfBounds", "TypedArrayLength", "TypedArrayByteLength"):
            if p["ty"] in ("a Typed Array", "a Typed Array With Buffer Witness Record"):
                return p["ty"].replace("Typed Array", "TypedArray")
        if name == "IsArrayBufferViewOutOfBounds" and p["ty"] == "a Data View or a Typed Array":
            return "a TypedArray or a DataView"
        if name in ("IsDetachedBuffer", "IsFixedLengthArrayBuffer", "IsSharedArrayBuffer",
                    "IsGrowableSharedArrayBuffer", "ArrayBufferByteLength", "GetValueFromBuffer",
                    "SetValueInBuffer", "InitializeTypedArrayFromArrayBuffer") and p["ty"] == "a Shared Array Buffer or an Array Buffer":
            if name in ("ArrayBufferByteLength", "GetValueFromBuffer", "SetValueInBuffer"):
                return "an ArrayBuffer or SharedArrayBuffer"
            return "an ArrayBuffer or a SharedArrayBuffer"
        if name in ("IsNoTearConfiguration", "SetValueInBuffer") and p["ty"] == "~init~, ~seq-cst~, or ~unordered~":
            return "~seq-cst~, ~unordered~, or ~init~"
        if name == "BigIntBitwiseOp" and p["ty"] == "`&`, `^`, or `|`":
            return "`&amp;`, `^`, or `|`"
        if name == "CodePointAt" and p["name"] == "position":
            require(p["ty"] == "a math value", "unexpected code unit index")
            return "a non-negative integer"
        if name == "RequireInternalSlot" and p["name"] == "internalSlot":
            require(p["ty"] == "a String", "unexpected slot name representation")
            return "an internal slot name"
        object_rule = (
            "sec-" + name.lower() in (OBJECT_HEADERS | DEFINE_RULES)
            or name in ("DefinePropertyOrThrow", "OrdinaryGetOwnProperty", "Get", "Set", "HasProperty", "HasOwnProperty",
                        "GetV", "GetMethod", "CreateDataPropertyOrThrow", "CreateNonEnumerableDataPropertyOrThrow")
            or kind == "InternalMethodHead"
        )
        if object_rule and p["ty"] == "a Symbol or a String":
            return "a property key"
        if name in ("GetValue", "PutValue") and p["ty"] == "an ECMAScript language value or a Reference Record":
            return "a Reference Record or an ECMAScript language value"
        if (name in ("SetFunctionName", "CreateBuiltinFunction") and p["name"] == "name"
                and p["ty"] == "a Private Name, a Symbol, or a String"):
            return "a property key or Private Name" if name == "SetFunctionName" else "a property key or a Private Name"
        if name == "EnumerableOwnProperties" and p["ty"] == "~key~, ~key+value~, or ~value~":
            return "~key~, ~value~, or ~key+value~"
        if name in ("ToPrimitive", "OrdinaryToPrimitive") and p["ty"] == "~number~ or ~string~":
            return "~string~ or ~number~"
        if name == "PrivateMethodOrAccessorAdd" and p["ty"] == "a Private Element":
            return "a PrivateElement"
        if name == "DefineField" and p["ty"] == "a Class Field Definition Record":
            return "a ClassFieldDefinition Record"
        if name == "ValidateNonRevokedProxy" and p["ty"] == "a Proxy Exotic Object":
            return "a Proxy exotic object"
        if (name in ("InitializeInstanceElements", "MakeConstructor")
                and p["ty"] == "a Builtin Function Object or an E C M A Script Function Object"):
            return "an ECMAScript function object or a built-in function object"
        if name == "OrdinaryFunctionCreate" and p["ty"] == "a Private Environment Record or *null*":
            return "a PrivateEnvironment Record or *null*"
        if name in ("Completion", "IteratorClose", "IteratorCloseAll", "UpdateEmpty") and p["ty"] == "completion record":
            return "a Completion Record"
        if name == "ResolvePrivateIdentifier" and p["ty"] == "a Private Environment Record":
            return "a PrivateEnvironment Record"
        return p["ty"]

    args = "".join(("optional " if optional is not None and i >= optional else "") + f"_{p['name']}_: {parameter_type(p)}, "
                   for i, p in enumerate(params))
    result = op["retTy"]
    if result == "a Module Namespace Exotic Object":
        if name == "GetModuleNamespace":
            result = "a Module Namespace Object"
        if name == "ModuleNamespaceCreate":
            result = "a module namespace exotic object"
    if name == "ResolveExport" and result == "a Resolved Binding Record, ~ambiguous~, or *null*":
        result = "a ResolvedBinding Record, *null*, or ~ambiguous~"
    if name == "GetGeneratorKind" and result == "~async~, ~non-generator~, or ~sync~":
        result = "~non-generator~, ~sync~, or ~async~"
    if name in ("Completion", "IteratorClose", "IteratorCloseAll", "UpdateEmpty") and result == "completion record":
        result = "a Completion Record"
    if name == "CreateUnmappedArgumentsObject" and result == "an Ordinary Object":
        result = "an ordinary object"
    if name == "CreateMappedArgumentsObject" and result == "an Arguments Exotic Object":
        result = "an arguments exotic object"
    if name == "CreateBuiltinFunction" and result == "a Builtin Function Object":
        result = "a built-in function object"
    if name == "OrdinaryFunctionCreate" and result == "an E C M A Script Function Object":
        result = "an ECMAScript function object"
    if name == "ArrayCreate" and result == "either a normal completion containing an Array or a throw completion":
        result = result.replace("an Array", "an Array exotic object")
    if name == "MakeDataViewWithBufferWitnessRecord" and result == "a Data View With Buffer Witness Record":
        result = "a DataView With Buffer Witness Record"
    if (name == "ValidateTypedArray" and result == "either a normal completion containing "
            "a Typed Array With Buffer Witness Record or a throw completion"):
        result = result.replace("Typed Array", "TypedArray")
    if name == "MakeTypedArrayWithBufferWitnessRecord" and result == "a Typed Array With Buffer Witness Record":
        result = "a TypedArray With Buffer Witness Record"
    if name in ("SetDataSize", "SetDataIndex"):
        suffix = " or ~not-found~" if name == "SetDataIndex" else ""
        require(result == "a math value" + suffix, "unexpected Set data result type")
        result = "a non-negative integer" + suffix
    if name == "PrivateElementFind" and result == "a Private Element or ~empty~":
        result = "a PrivateElement or ~empty~"
    if name in ("OrdinaryOwnPropertyKeys", "[[OwnPropertyKeys]]"):
        result = result.replace("a List of either Symbols or Strings", "a List of property keys")
    if name in ("[[OwnPropertyKeys]]", "GetOwnPropertyKeys"):
        result = result.replace("a List of property keys, or a throw", "a List of property keys or a throw")
        result = result.replace("a List of either Symbols or Strings, or a throw", "a List of property keys or a throw")
    if name == "ToPropertyKey":
        result = result.replace("either a Symbol or a String, or a throw", "a property key or a throw")
    if name == "GetSuperBase" and result == "an Object, *undefined*, or *null*":
        result = "an Object, *null*, or *undefined*"
    # AbstractOperationHead omits the Static Semantics prefix.
    static = name == "ImportedLocalNames" or any(h.startswith(f"Static Semantics: {name} (")
                                               for h in (*UTF16_HEADERS.values(), *POINT_HEADERS.values(),
                                                         strict_schema.IS_HEADER))
    return ("Static Semantics: " if static else "") + f"{name} ( {args}): {result}"


def check_header(algorithm, header, *, strict=False):
    """Keep even reviewed discrepancies out of the matched signature count."""
    if header == algorithm.header:
        return None
    if (not strict and algorithm.clause in (generator_schema.CREATE, generator_schema.START)
            and header == algorithm.header.replace("an Abstract Closure with no parameters", "an Abstract Closure")):
        return "ESMeta omits the number of parameters. Keeping a nullary closure and checking its empty parameter list."
    if (not strict and algorithm.name in ("ArrayCreate", "ArrayBufferByteLength", "GetRawBytesFromSharedBlock",
                                          "GetValueFromBuffer", "SetValueInBuffer", "GetViewByteLength",
                                          "TypedArrayLength", "TypedArrayByteLength")
            and header == algorithm.header.replace("a non-negative integer", "a math value")):
        return "ESMeta gives a math value for the length or index. Using a natural number."
    malformed = ("a normal completiona Recordeither an ECMAScript language value, an Abstract Closure, "
                 "a math value, a grammar symbol, a Parse Node, or an enum value")
    if (not strict and algorithm.clause == builtin_schema.NORMAL
            and header == algorithm.header.replace("a normal completion", malformed)):
        return "ESMeta concatenates descriptions of the result. Checking the three record fields."
    if (not strict and algorithm.clause in (SET_LENGTH, builtin_schema.CREATE)
            and header == algorithm.header.replace("a non-negative integer or +&infin;", "a math value")):
        return "ESMeta gives a math value. Retaining natural numbers and positive infinity."
    if (not strict and algorithm.name == "TypedArrayElementSize"
            and header == algorithm.header.replace("a non-negative integer", "a math value")):
        return "ESMeta gives a math value for the size. Checking the byte count in every row."
    if (not strict and algorithm.clause in DIGIT_HEADERS
            and header == algorithm.header.replace("0 or 1", "a math value")):
        return "ESMeta gives general math values. Requiring 0 or 1 for both parameters and the result."
    if (not strict and algorithm.name == "MakeBasicObject"
            and header == algorithm.header.replace("a List of internal slot names", "a List of Strings")):
        return "ESMeta gives a List of Strings. Requiring internal slot names as in ECMA-262."
    if (not strict and algorithm.clause == TO_INTEGER
            and header == algorithm.header.replace(INTEGER_RANGE + ",", "an integer")):
        return "ESMeta result type omits both infinities. Using the ECMA-262 header and checking both returns."
    if not strict and algorithm.clause in (ARRAY_LENGTH, TO_INDEX, TO_LENGTH):
        full, broad = (SIZE_NUMBER, "a Number") if algorithm.clause == TO_LENGTH else ("a non-negative integer", "a math value")
        if header == algorithm.header.replace("containing " + full, "containing " + broad):
            return f"ESMeta gives {broad} for {full}. Using the refined ECMA-262 result type."
    raise ValueError(f"signature mismatch in {header}")


def audit(algorithm, calls, arities):
    """No inferred effect handler or implicit dependency outside the selection."""
    extra = {}
    syntax = set()
    if algorithm.clause in strict_schema.METHOD:
        syntax.add(strict_schema.BODY)
    elif family := syntax_families.BY_CLAUSE.get(algorithm.clause):
        syntax.update(family.grammar.OPS)
        syntax.update(family.other_calls)
        if algorithm.clause == prop_grammar.CLAUSE and algorithm.production == "LiteralPropertyName : NumericLiteral":
            extra["ToString"] = ("!", 1)
    elif algorithm.clause == statement_schema.REFERENCE:
        syntax.add("StringValue")
        extra["ResolveBinding"] = ("?", 1)
    elif algorithm.clause == statement_schema.BOUND:
        syntax.add("InvokeMethodExpression")
        require(calls.methods == {"!InitializeBinding": 1}, "expected asserted initialization of a reserved name")
        extra.update({"ResolveBinding": ("?", 1), "PutValue": ("?", 2)})
    elif algorithm.clause == statement_schema.EXPORT:
        syntax.update({"?Evaluation", "?NamedEvaluation", "BoundNames", "?BindingClassDeclarationEvaluation"})
        extra.update({"InitializeBoundName": ("?", 3), "IsAnonymousFunctionDefinition": ("", 1), "GetValue": ("?", 1)})
    elif algorithm.clause == statement_schema.LEXICAL:
        syntax.update({"?Evaluation", "?NamedEvaluation", "StringValue", "?BindingInitialization"})
        extra.update({"ResolveBinding": ("!", 1), "InitializeReferencedBinding": ("!", 2),
                      "IsAnonymousFunctionDefinition": ("", 1), "GetValue": ("?", 1)})
    elif algorithm.clause in (statement_schema.BLOCK, statement_schema.EMPTY, statement_schema.MODULE):
        if algorithm.production == statement_schema.NONEMPTY:
            syntax.add("Evaluation")
            expected = [Call("NewDeclarativeEnvironment", 1, ""), Call("BlockDeclarationInstantiation", 2, ""),
                        Call("Completion", 1, "")]
            require(calls.other == {"Evaluation": 1} and calls.named == expected,
                    "expected a fresh environment, declaration instantiation and a captured evaluation")
        elif algorithm.name == "module_body":
            syntax.add("Evaluation")
            require(calls.other == {"Evaluation": 1} and calls.named == [Call("Completion", 1, "")],
                    "expected captured module items")
        elif algorithm.name in ("sequence", "module_sequence"):
            syntax.update({"Evaluation", "?Evaluation"})
            expected = [Call("Completion", 1, ""), Call("UpdateEmpty", 2, "?")]
            require(calls.other == {"?Evaluation": 1, "Evaluation": 1} and calls.named == expected,
                    "expected a checked prefix, a captured item and ? UpdateEmpty")
            extra["UpdateEmpty"] = ("?", 2)
        else:
            require(not calls.other and not calls.named, "unexpected call in empty statement or block")
    elif algorithm.clause == statement_schema.TRY:
        count = 1 + int(" Finally" in algorithm.production)
        expected = {"Evaluation": count}
        if " Catch" in algorithm.production:
            expected["CatchClauseEvaluation"] = 1
        syntax.update(expected)
        names = [Call("Completion", 1, "")] * sum(expected.values()) + [Call("UpdateEmpty", 2, "?")]
        require(calls.other == expected and calls.named == names, "expected captured statement calls and ? UpdateEmpty")
        extra["UpdateEmpty"] = ("?", 2)
    elif algorithm.production and algorithm.clause != generator_schema.BODY:
        extra["GetValue"] = ("?", 1)
        syntax.add("?Evaluation")
    if algorithm.name in ("==", "!="):
        extra["IsLooselyEqual"] = ("?", 2)
    # This audit sees the raw ESMeta tree. The 2026 source uses ! in
    # all eight recursive calls, including the two corrected later.
    if algorithm.name == "IsLooselyEqual":
        extra.update({"IsLooselyEqual": ("!", 2), "ToNumber": ("!", 1), "ToPrimitive": ("?", 1)})
    if algorithm.clause == ASSIGNMENT:
        extra.update({"PutValue": ("?", 2), "IsAnonymousFunctionDefinition": ("", 1)})
        syntax.update({"?NamedEvaluation", "IsIdentifierRef", "StringValue"})
        if algorithm.name == "=":
            syntax.update({"AssignmentTargetType", "?DestructuringAssignmentEvaluation"})
    if algorithm.clause == SUPER:
        extra["IsStrict"] = ("", 1)
        if algorithm.name == "super.":
            syntax.add("StringValue")
    if algorithm.clause == MEMBER:
        if algorithm.name.endswith(".#"):
            syntax.add("StringValue")
        else:
            extra["IsStrict"] = ("", 1)
            if algorithm.name.endswith("[]"):
                extra[COMPUTED] = ("?", 3)
    if algorithm.clause == RELATIONAL:
        if algorithm.name in ORDER_OPERATORS:
            extra["IsLessThan"] = ("?", 3)
        elif algorithm.name == "#in":
            syntax.add("StringValue")
        else:
            extra.update({"HasProperty": ("?", 2), "ToPropertyKey": ("?", 1)})
    if algorithm.clause in THIS_HEADERS or algorithm.clause in (SUPER, MAKE_SUPER):
        syntax.add("InvokeMethodExpression")
    if algorithm.name in ("Get", "Set", "GetValue", "PutValue", "HasProperty", "GetIdentifierReference",
                          "DeleteBinding", "GetV", "Call"):
        syntax.add("InvokeMethodExpression")
    if algorithm.name in ("PrivateFieldAdd", "PrivateMethodOrAccessorAdd"):
        extra["HostEnsureCanAddPrivateElement"] = ("?", 1)
    if algorithm.name in ("PrivateGet", "PrivateSet"):
        extra["Call"] = ("?", 2 if algorithm.name == "PrivateGet" else 3)
    if algorithm.clause == TO_INTEGER or algorithm.clause in (NUMBER_WIDTH_HEADERS | ROUNDING_HEADERS):
        extra["ToNumber"] = ("?", 1)
    if algorithm.clause in INDEX_BUILTINS or algorithm.clause in (TO_INDEX, TO_LENGTH, ARRAY_AT):
        extra["ToIntegerOrInfinity"] = ("?", 1)
    if algorithm.clause in (ARRAY_AT, ARRAY_LENGTH):
        extra["Get"] = ("?", 2)
    if algorithm.clause == ARRAY_LENGTH:
        extra["ToLength"] = ("?", 1)
    if algorithm.clause == ARRAY_AT:
        extra.update({"ToObject": ("?", 1), "LengthOfArrayLike": ("?", 1), "ToString": ("!", 1)})
    if algorithm.clause in STRING_BUILTINS or algorithm.clause in INDEX_BUILTINS:
        extra.update({"RequireObjectCoercible": ("?", 1), "ToString": ("?", 1)})
    if algorithm.clause in VIEW_METHODS:
        if "_value_" in VIEW_METHODS[algorithm.clause]:
            extra["SetViewValue"] = ("?", 5)
        else:
            extra["GetViewValue"] = ("?", 4)
    if algorithm.clause in REFLECT_METHODS:
        extra["ToPropertyKey"] = ("?", 1)
        syntax.add("InvokeMethodExpression")
        require(calls.other["InvokeMethodExpression"] == 1, "expected one internal dispatch")
    if algorithm.clause == CANONICAL:
        extra.update({"ToNumber": ("!", 1), "ToString": ("!", 1)})
    if algorithm.clause == COLLECT_DESCRIPTORS:
        extra.update({"ToObject": ("?", 1), "Get": ("?", 2), "ToPropertyDescriptor": ("?", 1),
                      "DefinePropertyOrThrow": ("?", 3)})
        syntax.add("InvokeMethodExpression")
        require(calls.other["InvokeMethodExpression"] == 2, "expected key and descriptor lookups")
    if algorithm.clause in (DEFINE_PROPERTIES, OBJECT_CREATE):
        extra["ObjectDefineProperties"] = ("?", 2)
        if algorithm.clause == OBJECT_CREATE:
            extra["OrdinaryObjectCreate"] = ("", 1)
    if algorithm.clause in FUNCTION_LABELS:
        extra["DefinePropertyOrThrow"] = ("!", 3)
    if algorithm.clause == ENUMERABLE:
        extra["Get"] = ("?", 2)
        syntax.add("InvokeMethodExpression")
        require(calls.other["InvokeMethodExpression"] == 2 and
                calls.methods == {"?[[OwnPropertyKeys]]": 1, "?[[GetOwnProperty]]": 1},
                "expected a key snapshot and descriptor inspection")
    elif algorithm.clause in ENUMERABLE_OPS:
        extra.update({"ToObject": ("?", 1), "EnumerableOwnProperties": ("?", 2)})
    if algorithm.clause == PROXY_GET:
        extra.update({"ValidateNonRevokedProxy": ("?", 1), "GetMethod": ("?", 2), "Call": ("?", 3),
                      "IsExtensible": ("?", 1), "ToPropertyDescriptor": ("?", 1),
                      "CompletePropertyDescriptor": ("", 1), "IsCompatiblePropertyDescriptor": ("", 3)})
        syntax.add("InvokeMethodExpression")
        require(calls.other["InvokeMethodExpression"] == 2 and calls.methods == {"?[[GetOwnProperty]]": 2},
                "expected both target descriptor lookups")
    if algorithm.clause == PROXY_KEYS:
        extra.update({"ValidateNonRevokedProxy": ("?", 1), "GetMethod": ("?", 2), "Call": ("?", 3),
                      "CreateListFromArrayLike": ("?", 2), "IsExtensible": ("?", 1)})
        syntax.add("InvokeMethodExpression")
        require(calls.other["InvokeMethodExpression"] == 3 and
                calls.methods == {"?[[OwnPropertyKeys]]": 2, "?[[GetOwnProperty]]": 1},
                "expected delegation, validation snapshot and descriptor lookup")
    if algorithm.clause == LIST_FROM_ARRAY:
        extra.update({"LengthOfArrayLike": ("?", 1), "ToString": ("!", 1), "Get": ("?", 2)})
    if algorithm.clause == ARRAY_FROM_LIST:
        extra.update({"ArrayCreate": ("!", 1), "CreateDataPropertyOrThrow": ("!", 3), "ToString": ("!", 1)})
    if algorithm.clause in (OWN_NAMES, OWN_SYMBOLS):
        extra["GetOwnPropertyKeys"] = ("?", 2)
    if algorithm.clause == GET_KEYS:
        extra["ToObject"] = ("?", 1)
    if algorithm.clause in (GET_KEYS, REFLECT_KEYS):
        syntax.add("InvokeMethodExpression")
        require(calls.other["InvokeMethodExpression"] == 1 and calls.methods == {"?[[OwnPropertyKeys]]": 1},
                "expected a single effectful key snapshot")
    if algorithm.clause == GET_DESCRIPTORS:
        extra.update({"ToObject": ("?", 1), "OrdinaryObjectCreate": ("", 1), "FromPropertyDescriptor": ("", 1),
                      "CreateDataPropertyOrThrow": ("!", 3)})
        syntax.add("InvokeMethodExpression")
        require(calls.other["InvokeMethodExpression"] == 2, "expected a key snapshot and per-key descriptor lookup")
    if algorithm.clause == FROM_DESCRIPTOR:
        extra.update({"OrdinaryObjectCreate": ("", 1), "CreateDataPropertyOrThrow": ("!", 3)})
    if algorithm.clause in OWN_TESTS:
        if algorithm.clause != HAS_OWN:
            extra.update({"ToPropertyKey": ("?", 1), "ToObject": ("?", 1)})
        if algorithm.clause in (OBJECT_HAS_OWN, PROTO_HAS_OWN):
            extra["HasOwnProperty"] = ("?", 2)
        else:
            require(algorithm.clause in (HAS_OWN, IS_ENUMERABLE), "unrecognized own property predicate")
            syntax.add("InvokeMethodExpression")
            require(calls.other["InvokeMethodExpression"] == 1 and calls.methods == {"?[[GetOwnProperty]]": 1},
                    "expected one throwing own-property lookup")
    if algorithm.clause in (LOOKUP_REFLECT, LOOKUP_OBJECT):
        extra["ToPropertyKey"] = ("?", 1)
        if algorithm.clause == LOOKUP_OBJECT:
            extra["ToObject"] = ("?", 1)
        syntax.add("InvokeMethodExpression")
        require(calls.other["InvokeMethodExpression"] == 1, "expected one descriptor lookup")
    if algorithm.clause == TO_DESCRIPTOR:
        extra.update({"Get": ("?", 2), "HasProperty": ("?", 2)})
    if algorithm.clause in (DEFINE_REFLECT, DEFINE_OBJECT):
        extra.update({"ToPropertyKey": ("?", 1), "ToPropertyDescriptor": ("?", 1)})
    if algorithm.clause == DEFINE_OBJECT:
        extra["DefinePropertyOrThrow"] = ("?", 3)
    if algorithm.clause == NON_ENUMERABLE:
        require(calls.named == [Call("DefinePropertyOrThrow", 3, "!")], "expected one asserted property definition")
        extra["DefinePropertyOrThrow"] = ("!", 3)
    if algorithm.clause in (DEFINE_REFLECT, DEFINE_THROW):
        syntax.add("InvokeMethodExpression")
        require(calls.other["InvokeMethodExpression"] == 1, "expected one internal definition")
    if algorithm.clause == DEFINE_ORDINARY:
        extra["IsExtensible"] = ("?", 1)
        syntax.add("InvokeMethodExpression")
        require(calls.other["InvokeMethodExpression"] == 1, "expected one descriptor lookup")
    if algorithm.clause == INDEX_OWN:
        extra["OrdinaryGetOwnProperty"] = ("", 2)
    if algorithm.clause == INDEX_DEFINE:
        extra.update({"IsAccessorDescriptor": ("", 1), "TypedArraySetElement": ("?", 3),
                      "OrdinaryDefineOwnProperty": ("!", 3)})
    if algorithm.clause == INDEX_DELETE:
        extra["OrdinaryDelete"] = ("!", 2)
    if algorithm.clause == INDEX_GET:
        extra["OrdinaryGet"] = ("?", 3)
    if algorithm.clause == INDEX_HAS:
        extra["OrdinaryHasProperty"] = ("?", 2)
    if algorithm.clause == INDEX_SET:
        extra.update({"TypedArraySetElement": ("?", 3), "OrdinarySet": ("?", 4)})
    if algorithm.clause == TYPED_INIT:
        extra["ToIndex"] = ("?", 1)
    if algorithm.clause == TYPED_VALIDATE:
        extra["RequireInternalSlot"] = ("?", 2)
    # Indexed operations omit the optional byte order. The two
    # DataView helpers pass a Boolean in that position.
    if algorithm.clause == TYPED_GET:
        extra["GetValueFromBuffer"] = ("", 5)
    if algorithm.clause == TYPED_SET:
        extra["SetValueInBuffer"] = ("", 6)
        extra.update({"ToBigInt": ("?", 1), "ToNumber": ("?", 1)})
    if algorithm.clause in VIEW_VALUES:
        extra.update({"RequireInternalSlot": ("?", 2), "ToIndex": ("?", 1)})
        if algorithm.clause == VIEW_WRITE:
            extra.update({"ToBigInt": ("?", 1), "ToNumber": ("?", 1)})
    if algorithm.clause in COLLECTION_BUILTINS | VIEW_ACCESSORS | TYPED_ACCESSORS:
        extra["RequireInternalSlot"] = ("?", 2)
        if algorithm.name in ("Map.prototype.getOrInsertComputed", "Map.prototype.forEach", "Set.prototype.forEach"):
            extra["Call"] = ("?", 3)
    if algorithm.name == "CreateDataPropertyOrThrow":
        extra["CreateDataProperty"] = ("?", 3)
    if algorithm.name == "DefineField":
        extra.update({"Call": ("?", 2), "PrivateFieldAdd": ("?", 3), "CreateDataPropertyOrThrow": ("?", 3)})
    if algorithm.name == "InitializeInstanceElements":
        extra.update({"PrivateMethodOrAccessorAdd": ("?", 2), "DefineField": ("?", 2)})
    if algorithm.name in ("IsExtensible", "Reflect.isExtensible"):
        syntax.add("InvokeMethodExpression")
    if algorithm.name in ("Object.isExtensible", "ProxyExoticObject.[[IsExtensible]]"):
        extra["IsExtensible"] = ("?", 1)
    if algorithm.name == "ProxyExoticObject.[[IsExtensible]]":
        extra.update({"Call": ("?", 3), "GetMethod": ("?", 2), "ValidateNonRevokedProxy": ("?", 1)})
    if algorithm.name == "GetV":
        extra["ToObject"] = ("?", 1)
    if algorithm.name == "GetMethod":
        extra["GetV"] = ("?", 2)
    if algorithm.name == "OrdinaryToPrimitive":
        extra.update({"Get": ("?", 2), "Call": ("?", 2)})
    if algorithm.name == "ToPrimitive":
        extra.update({"GetMethod": ("?", 2), "Call": ("?", 3), "OrdinaryToPrimitive": ("?", 2)})
    if algorithm.clause == DATE:
        extra["OrdinaryToPrimitive"] = ("?", 2)
    if algorithm.name in ("StringToNumber", "StringToBigInt"):
        extra["ParseText"] = ("", 2)
        syntax.add("StringNumericValue" if algorithm.name == "StringToNumber" else "MV")
    if algorithm.name == "IsLessThan":
        extra.update({"ToPrimitive": ("?", 2), "ToNumeric": ("?", 1)})
    if algorithm.name in ("ToNumber", "ToNumeric"):
        extra.update({"ToPrimitive": ("?", 2), "ToNumber": ("?", 1)})
    if algorithm.name == "BigInt.prototype.toString":
        extra.update({"ThisBigIntValue": ("?", 1), "ToIntegerOrInfinity": ("?", 1)})
    if algorithm.name in ("BigInt.prototype.toString", "BigInt::toString"):
        extra["BigInt::toString"] = ("", 2)
    if algorithm.name == "ToString":
        extra.update({"ToPrimitive": ("?", 2), "ToString": ("?", 1),
                      "Number::toString": ("", 2), "BigInt::toString": ("", 2)})
    if algorithm.name == "ToPropertyKey":
        extra.update({"ToPrimitive": ("?", 2), "ToString": ("!", 1)})
    if algorithm.clause in instantiation_grammar.METHOD:
        extra.update({"SetFunctionName": ("", 2), "MakeConstructor": ("", 1),
                      "OrdinaryObjectCreate": ("", 1), "DefinePropertyOrThrow": ("!", 3)})
    if algorithm.name == "MakeConstructor":
        extra.update({"IsConstructor": ("", 1), "OrdinaryObjectCreate": ("", 1), "DefinePropertyOrThrow": ("!", 3)})
    if algorithm.clause in arguments_schema.INTERNAL:
        extra.update({"HasOwnProperty": ("!", 2), "Get": ("!", 2), "Set": ("!", 4), "SameValue": ("", 2),
                      "IsDataDescriptor": ("", 1), "IsAccessorDescriptor": ("", 1),
                      "OrdinaryGetOwnProperty": ("", 2), "OrdinaryDefineOwnProperty": ("!", 3),
                      "OrdinaryGet": ("?", 3), "OrdinarySet": ("?", 4), "OrdinaryDelete": ("?", 2)})
        deletions = {arguments_schema.DEFINE: 2, arguments_schema.DELETE: 1}.get(algorithm.clause)
        if deletions:
            syntax.add("InvokeMethodExpression")
            require(calls.other == {"InvokeMethodExpression": deletions} and calls.methods == {"![[Delete]]": deletions},
                    "wrong number or marker of private deletions")
    if algorithm.clause in arguments_schema.HEADERS:
        mapped = algorithm.clause == arguments_schema.MAPPED
        extra.update({"OrdinaryObjectCreate": ("", 1 if mapped else 2), "DefinePropertyOrThrow": ("!", 3),
                      "CreateDataPropertyOrThrow": ("!", 3), "ToString": ("!", 1)})
        if mapped:
            syntax.update(("BoundNames", "InvokeMethodExpression"))
            require(calls.other == {"BoundNames": 1, "InvokeMethodExpression": 1}
                    and calls.methods == {"![[DefineOwnProperty]]": 1}, "wrong parameter map operations")
            extra.update({"MakeBasicObject": ("", 1), "MakeArgGetter": ("", 2), "MakeArgSetter": ("", 2)})
    if algorithm.clause in (builtin_schema.GET, builtin_schema.SET):
        method = "GetBindingValue" if algorithm.clause == builtin_schema.GET else "SetMutableBinding"
        syntax.add("InvokeMethodExpression")
        require(calls.other == {"InvokeMethodExpression": 1} and calls.methods == {"!" + method: 1}
                and calls.named == [Call("NormalCompletion", 1, ""), Call("CreateBuiltinFunction", 4, "")],
                "expected a captured parameter access and one built-in")
        extra.update({"NormalCompletion": ("", 1), "CreateBuiltinFunction": ("", 4)})
    if algorithm.name == "OrdinaryFunctionCreate":
        syntax.add("ExpectedArgumentCount")
        extra.update({"OrdinaryObjectCreate": ("", 2), "IsStrict": ("", 1), "GetActiveScriptOrModule": ("", 0),
                      "SetFunctionLength": ("", 2)})
        require(calls.other == {"ExpectedArgumentCount": 1}, "expected one parameter count")
    if algorithm.name == "BlockDeclarationInstantiation":
        syntax.update(("LexicallyScopedDeclarations", "BoundNames", "IsConstantDeclaration",
                       "InstantiateFunctionObject", "InvokeMethodExpression"))
        require(calls.other == {"LexicallyScopedDeclarations": 1, "BoundNames": 2, "IsConstantDeclaration": 1,
                                "InstantiateFunctionObject": 1, "InvokeMethodExpression": 7}
                and calls.methods == {"!CreateImmutableBinding": 1, "!CreateMutableBinding": 2, "!HasBinding": 1,
                                      "!InitializeBinding": 2, "!SetMutableBinding": 1},
                "unexpected calls in block declaration instantiation")
    if algorithm.name == "ParseModule":
        extra["ParseText"] = ("", 2)
        syntax.update(("ModuleRequests", "ImportEntries", "ExportEntries", "Contains"))
        require(calls.named == [Call("ParseText", 2, ""), Call("ImportedLocalNames", 1, "")]
                and calls.other == dict.fromkeys(syntax, 1) and not calls.methods,
                "expected Module parse, requests, imports, local names, exports and await test")
    if algorithm.clause in ns.ACCESS:
        named, methods = {
            ns.IMMUTABLE: ([Call("SameValue", 2, "")], ["?[[GetPrototypeOf]]"]),
            ns.SET_IMMUTABLE: ([Call("SetImmutablePrototype", 2, "?")], []),
            ns.SET_PROTO: ([Call("SetImmutablePrototype", 2, "!")], []),
            ns.HAS: ([Call("OrdinaryHasProperty", 2, "!")], []),
            ns.DELETE: ([Call("OrdinaryDelete", 2, "!")], []),
            ns.KEYS: ([Call("OrdinaryOwnPropertyKeys", 1, "")], []),
            ns.READ: ([Call("OrdinaryGet", 3, "!"), Call("GetModuleNamespace", 1, "")],
                      ["ResolveExport", "?GetBindingValue"]),
            ns.OWN: ([Call("OrdinaryGetOwnProperty", 2, "")], ["?[[Get]]"]),
            ns.DEFINE: ([Call("OrdinaryDefineOwnProperty", 3, "!"), Call("IsAccessorDescriptor", 1, ""),
                         Call("SameValue", 2, "")], ["?[[GetOwnProperty]]"]),
        }.get(algorithm.clause, ([], []))
        if methods:
            syntax.add("InvokeMethodExpression")
        require(calls.named == named and calls.methods == Counter(methods)
                and calls.other == Counter({"InvokeMethodExpression": len(methods)} if methods else {}),
                "unexpected namespace or immutable prototype call")
        extra.update({s.name: (s.marker, s.argc) for s in named if s.marker})
    if algorithm.name == "GetModuleNamespace":
        syntax.add("InvokeMethodExpression")
        require(calls.other == {"InvokeMethodExpression": 2} and calls.methods == {"GetExportedNames": 1, "ResolveExport": 1}
                and calls.named == [Call("ModuleNamespaceCreate", 2, "")],
                "expected one enumeration, resolution and namespace allocation")
    if algorithm.name == "ModuleNamespaceCreate":
        require(not calls.other and not calls.methods and calls.named == [Call("MakeBasicObject", 1, "")],
                "expected one basic allocation")
    if algorithm.name == "SourceTextModuleRecord.GetExportedNames":
        syntax.add("InvokeMethodExpression")
        require(calls.other == {"InvokeMethodExpression": 1} and calls.methods == {"GetExportedNames": 1}
                and calls.named == [Call("GetImportedModule", 2, "")],
                "expected one loaded lookup and one recursive enumeration")
    if algorithm.name == "SourceTextModuleRecord.ResolveExport":
        syntax.add("InvokeMethodExpression")
        require(calls.other == {"InvokeMethodExpression": 2} and calls.methods == {"ResolveExport": 2}
                and calls.named == [Call("GetImportedModule", 2, "")] * 2,
                "expected two loaded lookups and two recursive resolutions")
    if algorithm.name == "ModuleEnvironmentRecord.GetBindingValue":
        syntax.add("InvokeMethodExpression")
        require(calls.other["InvokeMethodExpression"] == 1 and calls.methods == {"?GetBindingValue": 1},
                "expected a checked read of the target binding")
    if algorithm.name == "DeclarativeEnvironmentRecord.SetMutableBinding":
        syntax.add("InvokeMethodExpression")
        require(calls.other["InvokeMethodExpression"] == 2
                and calls.methods == {"!CreateMutableBinding": 1, "!InitializeBinding": 1},
                "expected a new, initialized binding")
    if algorithm.name == "ResolveBinding":
        extra["GetIdentifierReference"] = ("?", 3)
    if algorithm.name == "InitializeBinding":
        syntax.add("InvokeMethodExpression")
        require(calls.methods == {"?SetMutableBinding": 1}, "expected a checked SetMutableBinding call")
    if algorithm.name == "InitializeReferencedBinding":
        syntax.add("InvokeMethodExpression")
        require(calls.methods == {"?InitializeBinding": 1}, "expected a checked InitializeBinding call")
    if algorithm.clause in BINDING_HEADERS:
        for name in ("Get", "Set", "HasProperty", "GetIdentifierReference"):
            extra[name] = ("?", arities[name])
    if algorithm.clause == DELETE:
        syntax.add("InvokeMethodExpression")
        extra.update({"ToObject": ("?", 1), "ToPropertyKey": ("?", 1)})
    if algorithm.name in ("GetValue", "PutValue"):
        extra.update({"ToObject": ("?", 1), "ToPropertyKey": ("?", 1)})
        if algorithm.name == "GetValue":
            extra["PrivateGet"] = ("?", 2)
        else:
            extra.update({"PrivateSet": ("?", 3), "Set": ("?", 4), "GetGlobalObject": ("", 0)})
    if algorithm.name in ("Number", "Boolean"):
        extra["OrdinaryCreateFromConstructor"] = ("?", 3)
        if algorithm.name == "Number":
            extra["ToNumeric"] = ("?", 1)
    if algorithm.name == "OrdinaryCreateFromConstructor":
        extra["GetPrototypeFromConstructor"] = ("?", 2)
    if algorithm.name in ("BigInt.asIntN", "BigInt.asUintN", "ToBigInt64", "ToBigUint64"):
        extra["ToBigInt"] = ("?", 1)
        if algorithm.name.startswith("BigInt."):
            extra["ToIndex"] = ("?", 1)
    if algorithm.name in ("ToBigInt", "BigInt"):
        extra["ToPrimitive"] = ("?", 2)
    if algorithm.name == "BigInt":
        extra.update({"ToBigInt": ("?", 1), "NumberToBigInt": ("?", 1)})
    if algorithm.name == "GetFunctionRealm":
        extra.update({"GetFunctionRealm": ("?", 1), "ValidateNonRevokedProxy": ("?", 1)})
    if algorithm.name == "GetPrototypeFromConstructor":
        extra.update({"Get": ("?", 2), "GetFunctionRealm": ("?", 1)})
    if algorithm.clause in UNBOX_BUILTINS:
        kind = algorithm.name.partition(".")[0]
        extra[f"This{kind}Value"] = ("?", 1)
    if algorithm.name == COMPUTED:
        syntax.add("?Evaluation")
        extra["GetValue"] = ("?", 1)
    if algorithm.name == NAMED:
        syntax.add("StringValue")
    if algorithm.clause in OBJECT_HEADERS:
        # The structured reader separately requires the effect tag and
        # checks each dynamic method's receiver, marker and arguments.
        syntax.add("InvokeMethodExpression")
        extra.update({"IsAccessorDescriptor": ("", 1), "IsDataDescriptor": ("", 1),
                      "Call": ("?", 2 if algorithm.name == "OrdinaryGet" else 3)})
        for op in ("CreateDataProperty", "OrdinarySetWithOwnDescriptor"):
            if op in arities:
                extra[op] = ("?", arities[op])
    if algorithm.clause in iterator_schema.HEADERS:
        # The inner operation is *captured* by Completion, so the
        # absence of ? here matters as much as the optional argument.
        capture = Call("Completion", 1, "")
        sites = {
            iterator_schema.COMPLETION: [],
            iterator_schema.DIRECT: [Call("Get", 2, "?")],
            iterator_schema.FROM: [Call("Call", 2, "?"), Call("GetIteratorDirect", 1, "?")],
            iterator_schema.NEXT: [capture, Call("Call", 2, ""), capture, Call("Call", 3, "")],
            iterator_schema.COMPLETE: [Call("ToBoolean", 1, ""), Call("Get", 2, "?")],
            iterator_schema.VALUE: [Call("Get", 2, "?")],
            iterator_schema.STEP: [Call("IteratorNext", 1, "?"), capture, Call("IteratorComplete", 1, "")],
            iterator_schema.STEP_VALUE: [Call("IteratorStep", 1, "?"), capture, Call("IteratorValue", 1, "")],
            iterator_schema.CLOSE: [capture, Call("GetMethod", 2, ""), capture, Call("Call", 2, "")],
            iterator_schema.RESULT: [Call("OrdinaryObjectCreate", 1, ""),
                                     Call("CreateDataPropertyOrThrow", 3, "!"),
                                     Call("CreateDataPropertyOrThrow", 3, "!")],
            iterator_schema.TO_LIST: [Call("IteratorStepValue", 1, "?")],
            iterator_schema.CLOSE_ALL: [capture, Call("IteratorClose", 2, "")],
        }[algorithm.clause]
        require(calls.named == sites, "unexpected iterator calls, arities or completion markers")
        checks = {site.name for site in sites}
    elif algorithm.clause in generator_schema.HEADERS:
        sites = {
            generator_schema.BODY: [Call("FunctionDeclarationInstantiation", 2, "?"),
                                    Call("OrdinaryCreateFromConstructor", 3, "?"), Call("GeneratorStart", 2, ""),
                                    Call("ReturnCompletion", 1, "")],
            generator_schema.START: [Call("Completion", 1, ""), Call("Completion", 1, ""),
                                     Call("NormalCompletion", 1, ""), Call("CreateIteratorResultObject", 2, "")],
            generator_schema.VALIDATE: [Call("RequireInternalSlot", 2, "?")] * 2,
            generator_schema.THROW_COMPLETION: [],
            generator_schema.RETURN_COMPLETION: [],
            generator_schema.RESUME: [Call("GeneratorValidate", 2, "?"), Call("CreateIteratorResultObject", 2, ""),
                                      Call("NormalCompletion", 1, "")],
            generator_schema.ABRUPT: [Call("GeneratorValidate", 2, "?"), Call("CreateIteratorResultObject", 2, "")],
            generator_schema.NEXT: [Call("GeneratorResume", 3, "?")],
            generator_schema.RETURN: [Call("ReturnCompletion", 1, ""), Call("GeneratorResumeAbrupt", 3, "?")],
            generator_schema.THROW: [Call("ThrowCompletion", 1, ""), Call("GeneratorResumeAbrupt", 3, "?")],
            generator_schema.KIND: [],
            generator_schema.STRING: [
                Call("RequireObjectCoercible", 1, "?"), Call("ToString", 1, "?"), Call("CodePointAt", 2, ""),
                Call("GeneratorYield", 1, "?"), Call("CreateIteratorResultObject", 2, ""),
                Call("NormalCompletion", 1, ""), Call("CreateIteratorFromClosure", 3, ""),
            ],
            generator_schema.YIELD: [Call("GetGeneratorKind", 0, ""), Call("NormalCompletion", 1, "")],
            **{key: [Call("GeneratorResume", 3, "?")] for key in generator_schema.BRANDED},
            generator_schema.CREATE: [Call("OrdinaryObjectCreate", 2, ""), Call("GeneratorStart", 2, "")],
            generator_schema.LIST: [Call("GeneratorYield", 1, "?"), Call("CreateIteratorResultObject", 2, ""),
                                    Call("NormalCompletion", 1, ""), Call("CreateIteratorFromClosure", 3, "")],
        }[algorithm.clause]
        if algorithm.clause == generator_schema.START:
            syntax.update(("Evaluation", "InvokeAbstractClosureExpression"))
            require(calls.other == {"Evaluation": 1, "InvokeAbstractClosureExpression": 1},
                    "expected Evaluation and one nullary closure call")
        require(calls.named == sites, "unexpected generator calls, arities or completion markers")
        checks = {site.name for site in sites}
    elif algorithm.clause == builtin_schema.CREATE:
        require(calls.named == [Call("SetFunctionLength", 2, ""), Call("SetFunctionName", 2, ""),
                                Call("SetFunctionName", 3, "")],
                "expected a length and a name with and without a prefix")
        checks = {"SetFunctionName", "SetFunctionLength"}
    elif algorithm.clause in (ARRAY_SET_LENGTH, ARRAY_DEFINE, ARRAY_CREATE):
        # ToUint32 is ? on the value, ! on an array index. Ordinary
        # definition has both markers as well. Check their occurrences
        # in order, even if the total number of ! sites is unchanged.
        checks = {
            ARRAY_SET_LENGTH: {"ToUint32": ("?!!", 1), "ToNumber": ("?", 1),
                               "OrdinaryDefineOwnProperty": ("!!!!!", 3)},
            ARRAY_DEFINE: {"ArraySetLength": ("?", 2), "ToUint32": ("!", 1),
                           "OrdinaryDefineOwnProperty": ("!!?", 3)},
            ARRAY_CREATE: {"OrdinaryDefineOwnProperty": ("!", 3)},
        }[algorithm.clause]
        for op, (markers, argc) in checks.items():
            sites = [(s.marker, s.argc) for s in calls.named if s.name == op]
            require(sites == [(m, argc) for m in markers], f"expected {markers} for {op} with {argc} arguments")
        if algorithm.clause == ARRAY_SET_LENGTH:
            syntax.add("InvokeMethodExpression")
            require(calls.other["InvokeMethodExpression"] == 1, "expected one array deletion")
    else:
        checks = {}
    for site in calls.named:
        if site.name in checks:
            continue
        if site.name in extra:
            marker, argc = extra[site.name]
            require((site.marker, site.argc) == (marker, argc),
                    f"expected {marker} {site.name} with {argc} argument(s)")
        else:
            require(site.name in arities, f"unmodeled dependency {site.name}")
            require(not site.marker and site.argc == arities[site.name],
                    f"unexpected arity or completion marker on {site.name}")
    if algorithm.name == "NumericToRawBytes":
        syntax.add("InvokeAbstractClosureExpression")
        require(calls.other["InvokeAbstractClosureExpression"] == 1, "expected one table-selected conversion")
    for name in calls.other:
        require(name in syntax, f"unexpected call or node {name}")
    expected = {"ToPropertyKey": 1, "GetSuperBase": 1, "IsLooselyEqual": 12, "Array.prototype.at": 1,
                "NumericToRawBytes": 1, "CanonicalNumericIndexString": 2, "TypedArray.[[Delete]]": 1,
                "TypedArray.[[DefineOwnProperty]]": 1, "FromPropertyDescriptor": 6,
                "Object.getOwnPropertyDescriptors": 1, "ArraySetLength": 8,
                "Array.[[DefineOwnProperty]]": 3, "ArrayCreate": 1, "CreateArrayFromList": 3, "CreateListFromArrayLike": 1,
                "SetFunctionLength": 1, "SetFunctionName": 1, "DeclarativeEnvironmentRecord.SetMutableBinding": 2,
                "BlockDeclarationInstantiation": 7, "MakeConstructor": 2, "MakeArgGetter": 1, "MakeArgSetter": 1,
                "CreateUnmappedArgumentsObject": 5, "CreateMappedArgumentsObject": 7,
                "IteratorNext": 1, "IteratorStep": 1, "CreateIteratorResultObject": 2,
                "bare_binding": 2, "value_binding": 2, "InitializeBoundName": 1,
                "CreateNonEnumerableDataPropertyOrThrow": 1}
    if algorithm.clause in (ns.SET_PROTO, ns.HAS, ns.READ, ns.DEFINE, ns.DELETE):
        expected[algorithm.name] = 1
    if algorithm.clause in arguments_schema.INTERNAL:
        expected[algorithm.name] = {arguments_schema.OWN: 2, arguments_schema.DEFINE: 6, arguments_schema.READ: 2,
                                    arguments_schema.WRITE: 2, arguments_schema.DELETE: 2}[algorithm.clause]
    if instantiation_grammar.METHOD.get(algorithm.clause) in (
            "InstantiateGeneratorFunctionObject", "InstantiateAsyncGeneratorFunctionObject"):
        expected[algorithm.name] = 1
    if algorithm.clause == prop_grammar.CLAUSE and algorithm.production == "LiteralPropertyName : NumericLiteral":
        expected[algorithm.name] = 1
    require(calls.assertions == expected.get(algorithm.name, 0),
            "unexpected ! assertion of normal completion")


def plan(root, operations, modeled, table_calls=None, *, entries=None):
    """Breadth first, one line per reachable name, including recursive callers once."""
    explicit = root not in operations and entries is not None and root in entries
    require(explicit or root in operations, f"no abstract operation, built-in or method named {root!r}")
    pending = deque([root])
    seen = set()
    reuse = set()
    lines = []
    while pending:
        name = pending.popleft()
        if name in seen:
            continue
        seen.add(name)
        if name == root and explicit:
            body = entries[name]
        elif name in operations:
            body = operations[name]
        else:
            lines.append(f"  {name}: no named body")
            continue
        calls = scan(body)
        nested = (table_calls or {}).get(name, ())
        named = set()
        for call in [*calls.named, *nested]:
            named.add(call.marker + call.name)
            if call.name in modeled and call.name != root:
                reuse.add(call.name)
            else:
                pending.append(call.name)
        notes = [f"{n} × {kind}" for kind, n in sorted(calls.other.items())]
        if calls.methods:
            notes.append("dispatch " + ", ".join(f"{n} × {method}" for method, n in sorted(calls.methods.items())))
        if nested:
            origin = "checked prose" if name == "ResolveBinding" else "ecmarkup table"
            notes.append(f"{len(nested)} from {origin}")
        if calls.prose:
            notes.append(f"{len(calls.prose)} unparsed")
        if calls.assertions:
            notes.append(f"{calls.assertions} × !")
        suffix = f" [{', '.join(notes)}]" if notes else ""
        lines.append(f"  {name} → {', '.join(sorted(named)) or '∅'}{suffix}")
    count = "1 name" if len(seen) == 1 else f"{len(seen)} names"
    return "\n".join([f"{root}: {count} including root, following named calls only",
                      *lines, f"  Already modeled: {', '.join(sorted(reuse)) or '∅'}"])
