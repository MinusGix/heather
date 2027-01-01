"""A conservative interface check for the selected ecmarkup.

Read the declarations before translating any bodies. Keep refinements a
branch must establish visible even when a lowering knows how to prove them.
This is not a soundness argument for a lowering or a JavaScript type system.
"""
from dataclasses import dataclass, field
import re

import size_steps as size
import partial_arithmetic as numeric
import bitwise_model
import number_width
import radix_model
import rounding_model
import raw_model
import buffer_model
import view_model
import typed_views
import typed_create
import typed_index
import descriptor_model
import define_model
import write_model
import display_model
import entries_model
import enumeration_model
import function_model
import bindings as binding_model
import declaration_model
import declarative
import module_model
import module_schema
import request_model
import resolve_model
import module_names_model
import namespace_schema
import namespace_model
import namespace_access
import parse_module_model
import block_model
import arguments_methods
import arguments_model
import arguments_schema
import generator_schema
import generator_model
import statement_model
import statement_schema
import iterator_schema
import iterator_model
import builtin_model
import builtin_schema
import closure_model
import closure_schema
import promotion_model
from source import PROMOTE
from source import ACCESS_HEADERS, BLOCK_INIT, DECLARATIVE_HEADERS, DECLARATIVE_METHODS, MODULE_HEADERS, MODULE_METHODS
import syntax_families
import prop_grammar
import entry_grammar
import instantiation_grammar
import instantiation_model
import identifier_model
import strict_schema
import sv_schema
import strict_model
import proxy_model
import proxy_get_model
import list_model
from source import LIST_FROM_ARRAY, PROXY_KEYS, PROXY_GET
from source import FUNCTION_LABELS
from source import ENUMERABLE_OPS, OBJECT_ENTRIES, OBJECT_KEYS, OBJECT_VALUES
from source import ARRAY_FROM_LIST, OWN_NAMES, OWN_SYMBOLS, PUBLIC_KEYS, REFLECT_KEYS
import array_model
import batch_model
import key_order_model
from source import ARRAY_METHODS, ARRAY_SET_LENGTH, KEY_HEADERS
from source import BATCH_ENTRY, DEFINE_PROPERTIES, GET_DESCRIPTORS, OBJECT_CREATE
from source import LOOKUP_ENTRY, LOOKUP_OBJECT, LOOKUP_REFLECT, FROM_DESCRIPTOR
from source import OBJECT_HAS_OWN, PROTO_HAS_OWN, IS_ENUMERABLE
import typed_key
import reflect_model
from source import DESCRIPTOR_RULES, DEFINE_RULES, DEFINE_REFLECT, DEFINE_OBJECT, NON_ENUMERABLE, WRITE_ENTRY
from source import REFLECT_METHODS
from source import CANONICAL, INDEX_METHODS, ORDINARY_OWN, TYPED_CONSTRUCTION, TYPED_ELEMENT_OPS, IS_VIEW, TYPED_ACCESSORS, TYPED_VIEWS
import element_table
from source import VIEW_METHODS
import predicate_model
import unicode_steps as utf
from call_sites import VAR, calls, local_marker
from contracts import Contract, TYPES, node_type
from source import (ARRAY_AT, BIGINT, BITWISE_LOOP, WIDTH_HEADERS, NUMBER_WIDTH_HEADERS, ROUNDING_HEADERS, RAW_HEADERS, BUFFER_HEADERS, VIEW_HEADERS, VIEW_ACCESSORS, MATH_BUILTINS, PREDICATE_HEADERS, UNBOX_BUILTINS, CONSTRUCTOR_HEADERS, PRIMITIVES, COLLECTION_BUILTINS, INDEX_BUILTINS, STRING_BUILTINS, FUNCTION_METHODS,
                    FORMAT, FORMAT_METHOD, INTERNAL_RECEIVERS, NEW_DECLARATIVE, BLOCK_INIT, numbered)

# Proxy and callable are overlapping classes. Keep their intersection
# when reasoning about the successful edge of either test.
OBJECTS = {"NamespaceObject", "ImmutableObject", "PlainObject", "IteratorResult", "Generator", "Arguments", "Array", "DataView", "TypedArray", "ArrayBuffer", "PlainFunction", "BuiltinFunction", "NonCallableProxy", "CallableProxy"}
LANGUAGE = {"Undefined", "Null", "Boolean", "String", "Symbol", "Number", "BigInt"} | OBJECTS
NODES = {node_type(n) for n in strict_schema.SHAPES}
NODES |= {node_type(n) for n in sv_schema.SHAPES.keys() | sv_schema.MV.keys()}
NODES |= {node_type(n) for f in syntax_families.FAMILIES for n in f.grammar.SHAPES}
NODES |= set(entry_grammar.SV) | {node_type(n) for n in identifier_model.LEAVES} | {
    "AssignmentExpression", "Initializer", "Expression", "BitwiseORExpression",
    "CoalesceExpressionHead", "EqualityExpression", "LeftHandSideExpression", "LogicalANDExpression",
    "LogicalORExpression", "RelationalExpression", "ShortCircuitExpression", "UnaryExpression",
    "SuperProperty", "AssignmentPattern", "NumericLiteral", "StringNumericLiteral", "StringIntegerLiteral",
    "ShiftExpression", "MemberExpression", "CallExpression", "ModuleNode",
}
MEMBERS = {
    "ReadOrder": {"SeqCst", "Unordered"},
    "MemoryOrder": {"SeqCst", "Unordered", "Init"},
    "Index": {"Radix", "OtherIndex"}, "FunctionLength": {"Radix", "OtherIndex", "PositiveInfinity"},
    "IntegerOrInfinity": {"Radix", "OtherIndex", "NegativeInteger", "PositiveInfinity", "NegativeInfinity"},
    "Object": OBJECTS, "Function": {"PlainFunction", "BuiltinFunction", "CallableProxy"}, "Proxy": {"NonCallableProxy", "CallableProxy"},
    # GeneratorResume also sends the internal empty sentinel. It is
    # distinct from undefined, which is an ordinary language value.
    "NonCompletion": LANGUAGE | {"Unused", "Empty"},
    "Value": LANGUAGE, "NonNumber": LANGUAGE - {"Number"},
    "Primitive": LANGUAGE - OBJECTS, "Stringable": LANGUAGE - OBJECTS - {"Symbol"},
    "List<Value>": {"List<Value>", "List<Key>", "List<String>"}, "List<Key>": {"List<Key>", "List<String>"},
    "EnumerationKind": {"KeyTag", "ValueTag", "EntryTag"},
    "ListDomain": {"AllTag", "PropertyKeyTag"},
    "Hint": {"StringTag", "NumberTag"}, "KeyKind": {"StringTag", "SymbolTag"},
    "Key": {"String", "Symbol"}, "Reference": {"Reference", "SuperReference"}, "Node": NODES,
    "Module": {"Module", "CyclicModule", "SourceTextModule", "SyntheticModule"},
    "CyclicModule": {"CyclicModule", "SourceTextModule"},
    "Environment": {"Environment", "FunctionEnvironment", "ObjectEnvironment", "DeclarativeEnvironment", "ModuleEnvironment"},
}
PRIMITIVE_DATA = {kind + "Data": kind for kind in PRIMITIVES}
DATA_SLOTS = {"MapData": "List<MapEntry>", "SetData": "List<SetCell>"}
SLOTS = {
    "ViewedArrayBuffer": ("DataView|TypedArray", "ArrayBuffer"),
    "LittleEndian": ("AgentRecord", "Boolean"),
    **{k: ("Object", v) for k, v in (DATA_SLOTS | PRIMITIVE_DATA).items()},
    "Base": ("Reference", "Value|Environment|Unresolvable"),
    "Prototype": ("Object", "Object|Null"), "Extensible": ("Object", "Boolean"),
    "BoundTargetFunction": ("Function", "Function"), "Realm": ("Function", "Realm"),
    "ThisValue": ("Reference", "Value|Empty"),
    "ReferencedName": ("Reference", "Value|PrivateName"),
    "Strict": ("Reference", "Boolean"),
    "Key": ("PrivateElement", "PrivateName"),
    "Name": ("ClassField", "Key|PrivateName"),
    "BindingName": ("StringBinding", "String"),
    "Initializer": ("ClassField", "Function|Empty"),
    "PrivateElements": ("Object", "List<PrivateElement>"),
    "PrivateMethods": ("Function", "List<PrivateElement>"),
    "Fields": ("Function", "List<ClassField>"),
    "CodePoint": ("PointInfo", "CodePoint"), "CodeUnitCount": ("PointInfo", "Width"),
    "IsUnpairedSurrogate": ("PointInfo", "Boolean"),
    "ProxyTarget": ("Proxy", "Object|Null"),
    "ProxyHandler": ("Proxy", "Object|Null"),
    "Names": ("PrivateEnvironment", "List<PrivateName>"),
    "OuterPrivateEnvironment": ("PrivateEnvironment", "PrivateEnvironment|Null"),
    "Description": ("PrivateName", "String"),
    "Value": ("Descriptor|PrivateElement", "Value"),
    "Get": ("Descriptor|PrivateElement", "Function|Undefined"),
    "Set": ("Descriptor|PrivateElement", "Function|Undefined"),
    "BindingObject": ("ObjectEnvironment", "Object"),
    "OuterEnv": ("Environment", "Environment|Null"),
    "FunctionObject": ("FunctionEnvironment", "Function"),
    "HomeObject": ("Function", "Object|Undefined"),
}
SLOT_NAMES = set(DATA_SLOTS) | set(PRIMITIVE_DATA) | {"PrivateElements", "Extensible", "Prototype", "ParameterMap", "DataView",
                                                                     "TypedArrayName", "ArrayBufferData",
                                                                     "GeneratorState", "GeneratorBrand", "GeneratorContext"}
CONSTANTS = {
    **{f"~{tag}~": "ArrayElement" for tag in element_table.TAGS},
    "~seq-cst~": "SeqCst", "~unordered~": "Unordered",
    **dict.fromkeys(bitwise_model.TOKENS, "BitwiseOperator"),
    **{"[[" + k + "]]": "SlotName" for k in SLOT_NAMES},
    "*+0*<sub>𝔽</sub>": "Number", "*-0*<sub>𝔽</sub>": "Number",
    "`await`": "GrammarSymbol",
    "the empty String": "String", "a new empty List": "List<CodePoint>",
    "0": "Index", "1": "Index", "~empty~": "Empty",
    "|StringNumericLiteral|": "GrammarGoal", "|StringIntegerLiteral|": "GrammarGoal",
    "*false*": "Boolean", "*true*": "Boolean", "*null*": "Null", "*undefined*": "Undefined",
    "~key~": "KeyTag", "~value~": "ValueTag", "~key+value~": "EntryTag",
    "~all~": "AllTag", "~property-key~": "PropertyKeyTag",
    "~string~": "StringTag", "~number~": "NumberTag", "~symbol~": "SymbolTag",
    "%Symbol.toPrimitive%": "Symbol", "%Symbol.unscopables%": "Symbol",
    "%Symbol.iterator%": "Symbol", "%Array.prototype.values%": "Function", "%ThrowTypeError%": "Function",
    "%Iterator.prototype%": "Object", "%StringIteratorPrototype%": "Object", "~unused~": "Unused",
    "%Object.prototype%": "Object", **dict.fromkeys(instantiation_model.INTRINSICS, "Object"),
    "~non-lexical-this~": "ThisKind",
    "*this* value": "Value", "the *this* value": "Value", "the running execution context's LexicalEnvironment": "Environment",
    "the running execution context's PrivateEnvironment": "PrivateEnvironment|Null",
    "the syntactic production that is being evaluated": "Node",
    "the |AssignmentPattern| that is covered by |LeftHandSideExpression|": "AssignmentPattern",
}
# Each ! needs an individual review even when the called operation can
# normally throw. Never treat it like ? or infer it from the result type.
NORMAL = {
    ("TypedArray.[[DefineOwnProperty]]", "OrdinaryDefineOwnProperty"):
        ("", ("_O_", "_P_", "_Desc_"), "property_store.hthr / PropertyStore::normal"),
    ("TypedArray.[[Delete]]", "OrdinaryDelete"): ("", ("_O_", "_P_"), "typed_own_laws.hthr / OrdinarySlots::normal_delete"),
    ("ToPropertyKey", "ToString"): ("", ("_key_",), "key_laws.hthr / Calls::normal_string on non-Symbol primitives"),
    ("GetSuperBase", "[[GetPrototypeOf]]"): (
        "_home_", (), "ordinary home object with pure parent, super_laws.hthr / MethodScope::base_cases",
    ),
}


def members(ty):
    return set().union(*(MEMBERS.get(t, {t}) for t in ty.split("|")))


def union(types):
    """Compact a union of declarations, e.g. Function and Value give Value."""
    parts = dict.fromkeys(part for ty in types for part in ty.split("|"))
    return "|".join(t for t in parts if not any(members(t) < members(u) for u in parts))


class ArgumentMismatch(ValueError):
    def __init__(self, value, inferred, expected):
        super().__init__(f"{value} has type {inferred}, expected {expected}")
        self.value, self.inferred, self.expected = value, inferred, expected


def argument(text, expected, variables, catalog):
    if expected == "GrammarGoal" and text == "|Module|":
        inferred = "GrammarGoal"
    else:
        inferred = expected if text == "« »" and expected.startswith("List<") else infer(text, variables, catalog)
    candidates, required = members(inferred), members(expected)
    if not candidates & required:
        # The enclosing call is visited before its operands. An unmarked
        # fallible child may supply the whole record to Completion, but
        # a value argument requires the child to unwrap it first.
        if inferred == "Completion" and (nested := calls(text)):
            child = nested[0]
            op = catalog.get(child.interface)
            if op and op.completion and not child.marker:
                raise ValueError(f"missing completion marker for {child.name} in {text}, expected {expected}")
        raise ArgumentMismatch(text, inferred, expected)
    return {"text": text, "inferred": inferred, "expected": expected, "refine": not candidates <= required}


def slot_type(owner, field):
    if owner == "RequestedExport" and field == "ModuleRequest":
        return owner, "ModuleRequest"
    if owner == "NamedReExport" and field == "ImportName":
        return owner, "String"
    # Key and Value are also used by other record types.
    if owner in ("ReturnCompletion|ThrowCompletion", "ThrowCompletion") and field == "Value":
        return owner, "Value"
    if owner == "Iterator" and field in ("Iterator", "NextMethod", "Done"):
        return owner, {"Iterator": "Object", "NextMethod": "Value", "Done": "Boolean"}[field]
    if owner == "Descriptor" and field in ("Enumerable", "Configurable", "Writable"):
        return "Descriptor", "Boolean"
    if owner == "PropertyUpdate" and field in ("Key", "Descriptor"):
        return owner, field
    if owner == "MapEntry" and field in ("Key", "Value"):
        return "MapEntry", "Value|Empty"
    if field not in SLOTS:
        raise ValueError(f"unknown slot {field}")
    return SLOTS[field]


def infer(expr, variables, catalog):
    if m := re.fullmatch(rf"ℤ\(({VAR})\)", expr):
        if argument(m[1], "Index", variables, catalog)["refine"]:
            raise ValueError(f"unrefined integer in {expr}")
        return "BigInt"
    if m := size.NUMBER.fullmatch(expr):
        expected = "FunctionLength" if variables.get(m[1]) == "FunctionLength" else "Index"
        argument(m[1], expected, variables, catalog)
        return "Number"
    if m := utf.HIGH.fullmatch(expr) or utf.LOW.fullmatch(expr):
        argument(m[1], "CodePoint", variables, catalog)
        return "CodeUnit"
    if m := utf.PAIR.fullmatch(expr):
        for operand in (m[1], m[4]):
            argument(operand, "CodeUnit", variables, catalog)
        return "PointValue"
    if m := utf.NUMERIC.fullmatch(expr):
        argument(m[1], "CodeUnit", variables, catalog)
        return "CodePoint"
    if m := utf.APPEND.fullmatch(expr):
        argument(m[1], "String", variables, catalog)
        if not utf.REPLACEMENT.fullmatch(m[2]):
            argument(m[2], "String", variables, catalog)
        return "String"
    if m := re.fullmatch(rf"({VAR})'s intrinsic object named ({VAR})", expr):
        argument(m[1], "Realm", variables, catalog)
        argument(m[2], "String", variables, catalog)
        return "Object"
    if m := re.fullmatch(rf"a newly created object with an internal slot for each name in ({VAR})", expr):
        argument(m[1], "List<SlotName>", variables, catalog)
        return "Object"
    if m := re.fullmatch(rf"the list-concatenation of ({VAR}) and (.+)", expr):
        for part in m.groups():
            if argument(part, "List<SlotName>", variables, catalog)["refine"]:
                raise ValueError("expected two lists of slot names")
        return "List<SlotName>"
    if m := bitwise_model.DIGIT.fullmatch(expr):
        argument(m[1], "MathInteger", variables, catalog)
        return "BinaryDigit"
    if expr in CONSTANTS:
        return CONSTANTS[expr]
    if m := re.fullmatch(rf"-({VAR})", expr):
        if infer(m[1], variables, catalog) != "BigInt":
            raise ValueError("expected BigInt negation")
        return "BigInt"
    if m := re.fullmatch(rf"𝔽\(ℝ\(({VAR})\)\)", expr):
        argument(m[1], "BigInt", variables, catalog)
        return "Number"
    if re.fullmatch(VAR, expr) or expr in ("NewTarget", "this production"):
        if expr not in variables:
            raise ValueError(f"unbound name {expr}")
        return variables[expr]
    if m := re.fullmatch(r"(?:(?:the (?:first|second|derived)|this) )?\|([A-Za-z][A-Za-z0-9]*)\|", expr):
        if node_type(m[1]) not in NODES:
            raise ValueError(f"unknown parse node {m[1]}")
        return node_type(m[1])
    if re.fullmatch(r'\*"[^"]*"\*', expr):
        return "String"
    if expr.isdecimal() and 2 <= int(expr) <= 36:
        return "Radix"
    if m := re.fullmatch(rf"the Record {{ \[\[Key\]\]: ({VAR}), \[\[Value\]\]: ({VAR}) }}", expr):
        if any(argument(field, "Value", variables, catalog)["refine"] for field in m.groups()):
            raise ValueError("Map entry requires two values")
        return "MapEntry"
    if link := promotion_model.LINK.fullmatch(expr):
        for value, kind in ((link[1], "Object"), (link[2], "Boolean")):
            if argument(value, kind, variables, catalog)["refine"]:
                raise ValueError(f"unrefined prototype descriptor in {expr}")
        return "Descriptor"
    if expr == "PropertyDescriptor { [[Writable]]: *false* }":
        return "Descriptor"
    slot = rf"\[\[(Get|Set)\]\]: ({VAR}|%ThrowTypeError%)"
    if m := re.fullmatch(rf"PropertyDescriptor \{{ {slot}, {slot}, "
                         r"\[\[Enumerable\]\]: \*(?:true|false)\*, \[\[Configurable\]\]: \*(?:true|false)\* \}", expr):
        if m[1] == m[3] or any(argument(m[i], "Function", variables, catalog)["refine"] for i in (2, 4)):
            raise ValueError(f"expected a getter and a setter in {expr}")
        return "Descriptor"
    if m := re.fullmatch(r"PropertyDescriptor \{ \[\[Value\]\]: (𝔽\(" + VAR + r"\)|" + VAR + r"|%Array\.prototype\.values%), "
                         r"\[\[Writable\]\]: \*(?:true|false)\*, \[\[Enumerable\]\]: \*(?:true|false)\*, "
                         r"\[\[Configurable\]\]: \*(?:true|false)\* \}", expr):
        expected = "Number" if size.NUMBER.fullmatch(m[1]) else "String"
        if variables.get(m[1]) == "Object":
            expected = "Object"
        if m[1] == "%Array.prototype.values%":
            expected = "Function"
        if argument(m[1], expected, variables, catalog)["refine"]:
            raise ValueError(f"unrefined value in {expr}")
        return "Descriptor"
    if expr.startswith("the PropertyDescriptor { ") and expr.endswith(" }"):
        return "Descriptor"
    if expr.startswith("« ") and expr.endswith(" »"):
        if re.fullmatch(r"« \[\[\w+\]\](?:, \[\[\w+\]\])* »", expr):
            names = re.findall(r"\[\[(\w+)\]\]", expr)
            if any(name not in SLOT_NAMES for name in names):
                raise ValueError(f"unknown internal slot in {expr}")
            return "List<SlotName>"
        items = [argument(item, "Value", variables, catalog) for item in expr[2:-2].split(", ")]
        return "List<String>" if all(a["inferred"] == "String" for a in items) else "List<Value>"
    if sites := calls(expr):
        site = sites[0]
        if (expr[:site.start] in ("", "? ", "! ", "the ", '? <emu-meta effects="user-code">', "? " + NO_USER_CODE)
                and expr[site.end:] in ("", "</emu-meta>") and site.interface in catalog):
            if site.name == "ParseText" and len(site.args) == 2 and site.args[1] in (
                    "|StringIntegerLiteral|", "|StringNumericLiteral|"):
                return site.args[1].strip("|") + "|SyntaxErrors"
            # A direct child of Completion retains the whole result.
            # Its own site checks that this unmarked call really was
            # captured. A ? or ! on the call extracts the payload.
            op = catalog[site.interface]
            return "Completion" if op.completion and not site.marker else op.result
    # A trailing slot may belong to the argument of an enclosing
    # syntax-directed call. First prefer a call covering the whole text.
    if m := re.fullmatch(r"(.+)\.\[\[(\w+)\]\]", expr):
        receiver, result = slot_type(infer(m[1], variables, catalog), m[2])
        argument(m[1], receiver, variables, catalog)
        return result
    raise ValueError(f"no interface type for {expr!r}")


def initial(rule, catalog):
    if rule.clause in entry_grammar.METHOD:
        op = entry_grammar.METHOD[rule.clause]
        decl = catalog[op]
        inputs = (TYPES[entry_grammar.ARGUMENT[op]],) if op in entry_grammar.ARGUMENT else ()
        result = f"List<{entry_grammar.ELEMENT[op]}>"
        if decl != Contract("syntax", "Node", inputs, len(inputs), result, False, rule.clause):
            raise ValueError(f"unexpected contract for {op}")
        return {name: ty for (name, _), ty in zip(rule.parameters, inputs, strict=True)}
    if rule.clause == generator_schema.BODY:
        inputs = ("PlainFunction", "List<Value>")
        decl = Contract("syntax", "Node", inputs, 2, "ReturnCompletion|ThrowCompletion", False, rule.clause)
        if catalog[rule.name] != decl:
            raise ValueError("unexpected EvaluateGeneratorBody signature")
        return {name: ty for (name, _), ty in zip(rule.parameters, inputs, strict=True)}
    if rule.clause in instantiation_grammar.METHOD:
        decl = catalog[instantiation_grammar.METHOD[rule.clause]]
        if (decl.kind != "syntax" or decl.receiver != "Node" or decl.clause != rule.clause
                or decl.completion or decl.result != "PlainFunction" or decl.required != 2
                or decl.inputs != ("Environment", "PrivateEnvironment|Null")):
            raise ValueError(f"{rule.name}: wrong function declaration contract")
        return {name: ty for (name, _), ty in zip(rule.parameters, decl.inputs, strict=True)}
    if rule.production:
        return {}
    if rule.clause in generator_schema.PROTOTYPE or rule.clause in (generator_schema.STRING,
                        IS_VIEW, DEFINE_REFLECT, DEFINE_OBJECT, LOOKUP_REFLECT, LOOKUP_OBJECT,
                        OBJECT_HAS_OWN, PROTO_HAS_OWN, IS_ENUMERABLE,
                        DEFINE_PROPERTIES, GET_DESCRIPTORS, OBJECT_CREATE, OWN_NAMES, OWN_SYMBOLS, REFLECT_KEYS,
                        OBJECT_ENTRIES, OBJECT_KEYS, OBJECT_VALUES) or rule.clause in REFLECT_METHODS or rule.clause in (TYPED_ACCESSORS | VIEW_ACCESSORS | VIEW_METHODS | COLLECTION_BUILTINS | STRING_BUILTINS | INDEX_BUILTINS | PREDICATE_HEADERS | MATH_BUILTINS | UNBOX_BUILTINS | CONSTRUCTOR_HEADERS) or rule.name in (
            "Array.prototype.at", "BigInt.prototype.toString", "BigInt", "BigInt.asIntN", "BigInt.asUintN", "Object.is", "Date.prototype[Symbol.toPrimitive]", "Object.isExtensible", "Reflect.isExtensible"):
        # The headings for these builtins give names but no parameter types.
        types = ["Value"] * len(rule.parameters)
    else:
        types = catalog[rule.name].inputs
    bindings = {name: ty for (name, _), ty in zip(rule.parameters, types, strict=True)}
    if rule.clause == BIGINT or rule.clause in CONSTRUCTOR_HEADERS:
        bindings["NewTarget"] = "Function|Undefined"
    if rule.clause in INTERNAL_RECEIVERS and rule.receiver:
        bindings[rule.receiver] = TYPES[INTERNAL_RECEIVERS[rule.clause]]
    elif rule.clause in DECLARATIVE_METHODS:
        bindings[rule.receiver] = "DeclarativeEnvironment"
    elif rule.clause in MODULE_METHODS:
        bindings[rule.receiver] = "ModuleEnvironment"
    elif rule.clause in module_schema.METHODS:
        bindings[rule.receiver] = module_schema.RECORDS[rule.clause]
    elif rule.receiver:
        bindings[rule.receiver] = "FunctionEnvironment" if rule.clause in FUNCTION_METHODS else "ObjectEnvironment"
    return bindings


def check_site(rule, site, variables, catalog):
    decl = catalog.get(site.interface)
    if site.kind == "closure" and (rule.clause != generator_schema.START or variables.get(site.name) != "Closure0"):
        raise ValueError(f"unproven nullary closure {site.name}")
    if not decl or site.kind != decl.kind or bool(site.base) != bool(decl.receiver):
        raise ValueError(f"unknown {site.kind} {site.name}")
    if not decl.required <= len(site.args) <= len(decl.inputs):
        raise ValueError(f"{site.name} expects {decl.required}..{len(decl.inputs)} arguments, got {len(site.args)}")
    if site.captured and site.marker:
        raise ValueError(f"cannot both capture and unwrap {site.name}")
    if decl.completion != (bool(site.marker) or site.captured):
        raise ValueError(f"wrong completion marker for {site.name}")
    data = {"name": site.interface, "kind": site.kind, "marker": site.marker, "result": decl.result}
    if decl.declared_result:
        data["declared_result"] = decl.declared_result
        data["result_evidence"] = "generator_message.hthr / Generator::outside_signature"
    if site.captured:
        data["captured"] = True
    normal = NORMAL.get((rule.name, site.name))
    if rule.name == "CanonicalNumericIndexString":
        # KeyReader has followed the reaching definition of the Number.
        required = {"ToNumber": "String", "ToString": "Number"}.get(site.name)
        if (not required or site.marker != "!" or len(site.args) != 1
                or variables.get(site.args[0]) != required):
            raise ValueError("expected ! ToNumber on the String or ! ToString on its Number")
        data["normal"] = "canonical_laws.hthr / JSString::index_calls"
    elif rule.name == "IsLooselyEqual" and site.name in ("ToNumber", "IsLooselyEqual"):
        if site.name == "ToNumber":
            if site.marker != "!":
                raise ValueError("expected ! ToNumber on a Boolean or String")
            data["normal"] = "number_laws.hthr / Calls::normal_boolean or Calls::normal_text"
        elif site.marker == "!":
            data["normal"] = "loose_laws.hthr / Calls::normal_pair on two primitives"
    elif rule.clause == ARRAY_AT and site.name == "ToString":
        if site.marker != "!" or not size.NUMBER.fullmatch(site.args[0]):
            raise ValueError("expected ! ToString on a Number index")
        data["normal"] = "size_laws.hthr / JSSize::normal_key on a bounded index"
    elif rule.clause == LIST_FROM_ARRAY and site.name == "ToString":
        if site.marker != "!" or not size.NUMBER.fullmatch(site.args[0]):
            raise ValueError("expected ! ToString on the argument index")
        data["normal"] = "list_read.hthr / ArrayLike::numeric_name on a Number"
    elif rule.clause == prop_grammar.CLAUSE and site.name == "ToString":
        if site.marker != "!" or len(site.args) != 1 or variables.get(site.args[0]) != "Number|BigInt":
            raise ValueError("expected ! ToString on the result of NumericValue")
        data["normal"] = "static_key_laws.hthr / StaticKey::normal_number on NumericValue"
    elif rule.clause in instantiation_grammar.METHOD and site.name == "DefinePropertyOrThrow":
        if site.marker != "!":
            raise ValueError("expected normal prototype definition on generator")
        data["normal"] = "instantiation_store.hthr / Instantiate::generator_write on the newly named function"
    elif rule.clause == NON_ENUMERABLE:
        if site.name != "DefinePropertyOrThrow" or site.marker != "!":
            raise ValueError("expected an asserted ordinary data definition")
        data["normal"] = "hidden_property.hthr / Hidden::ordinary under the extensibility and configurability assertion"
    elif rule.clause == PROMOTE and site.name == "DefinePropertyOrThrow":
        if site.marker != "!":
            raise ValueError("expected a normal definition on the new prototype or its constructor")
        if site.args[0] == rule.parameters[2][0]:
            data["normal"] = "promotion_store.hthr / Promotion::fresh on the new ordinary prototype"
        else:
            data["normal"] = ("promotion_laws.hthr / Promotion::normal for ECMAScript or "
                              "Promotion::possible under ordinary descriptor compatibility for a built-in")
    elif rule.clause in FUNCTION_LABELS:
        if site.name != "DefinePropertyOrThrow" or site.marker != "!":
            raise ValueError("expected a normal definition on an extensible ordinary function")
        data["normal"] = "function_store.hthr / FunctionInfo::install on a fresh key of an extensible ordinary function"
    elif rule.clause in arguments_schema.INTERNAL and site.marker == "!":
        if site.name not in arguments_methods.NORMAL:
            raise ValueError(f"unexpected arguments method assertion for {site.name}")
        data["normal"] = arguments_methods.NORMAL[site.name]
    elif rule.clause in arguments_schema.HEADERS and site.marker == "!":
        if site.name == "ToString" and size.NUMBER.fullmatch(site.args[0]):
            data["normal"] = "arguments_store.hthr / Arguments::name_call on a Number"
        elif site.name == "[[DefineOwnProperty]]":
            data["normal"] = "arguments_store.hthr / Arguments::private_writes on the new map"
        elif site.name in ("DefinePropertyOrThrow", "CreateDataPropertyOrThrow"):
            data["normal"] = "arguments_store.hthr / Arguments::public_writes while each earlier cell is configurable"
        else:
            raise ValueError(f"unexpected arguments object assertion for {site.name}")
    elif rule.clause == ARRAY_FROM_LIST:
        # The step reader checks the zero-length allocation, the counter
        # and the actual three arguments of the per-element write.
        if site.marker != "!":
            raise ValueError("expected a normal call while building the array")
        if site.name == "ArrayCreate" and tuple(site.args) == ("0",):
            data["normal"] = "array_created.hthr / JSArray::initialized with length zero"
        elif site.name == "ToString" and size.NUMBER.fullmatch(site.args[0]):
            data["normal"] = "array_build.hthr / JSArray::name_call on a Number"
        elif site.name == "CreateDataPropertyOrThrow":
            data["normal"] = "array_append.hthr / JSArray::appended on the array under construction"
        else:
            raise ValueError(f"unreviewed list construction assertion for {site.name}")
    elif rule.clause in ARRAY_METHODS and site.marker == "!":
        # The step reader verifies the array receiver and the guard on
        # each String, including the predicate in the loop header.
        if site.name == "ToUint32" and len(site.args) == 1 and variables.get(site.args[0]) == "String":
            data["normal"] = "array_index_value.hthr / JSArray::uint32 on an array index"
        elif site.name == "[[Delete]]" and rule.clause == ARRAY_SET_LENGTH:
            data["normal"] = "key_store.hthr / KeyLog::deletion on ordinary cells"
        elif site.name == "OrdinaryDefineOwnProperty":
            data["normal"] = "key_store.hthr / KeyLog::definition on ordinary cells"
        else:
            raise ValueError(f"unreviewed array assertion for {site.name}")
    elif rule.clause == iterator_schema.RESULT and site.name == "CreateDataPropertyOrThrow":
        if site.marker != "!":
            raise ValueError("expected a normal write on a fresh iterator result")
        data["normal"] = "iterator_result.hthr / Iteration::result_built on a fresh ordinary object"
    elif rule.clause == GET_DESCRIPTORS and site.name == "CreateDataPropertyOrThrow":
        # The receiver is the fresh dictionary, distinct from both the
        # source and each object created by FromPropertyDescriptor.
        if site.marker != "!":
            raise ValueError("expected a normal write on the fresh dictionary")
        data["normal"] = "dictionary_store.hthr / KeyLog::create_entry on the fresh extensible dictionary"
    elif rule.clause == FROM_DESCRIPTOR and site.name == "CreateDataPropertyOrThrow":
        # display_model checks the fresh object's binding, all six guards,
        # matching property names, value sources and the ! marker.
        if site.marker != "!":
            raise ValueError("expected a normal write on a fresh descriptor object")
        data["normal"] = "display_store.hthr / ObjectHeap::write_entries on a fresh extensible object"
    elif rule.clause in (builtin_schema.GET, builtin_schema.SET) and site.kind == "method":
        # The two closures are private to the parameter map. The proof
        # requires an initialized mutable binding at the time of use.
        if site.marker != "!" or variables.get(site.base) != "Environment":
            raise ValueError(f"expected a normal captured call to {site.name}")
        lemma = "read" if rule.clause == builtin_schema.GET else "write"
        data["normal"] = f"argument_access.hthr / Arg::{lemma} for an initialized mutable parameter"
    elif rule.clause == BLOCK_INIT and site.kind == "method":
        if site.marker != "!" or variables.get(site.base) != "DeclarativeEnvironment":
            raise ValueError(f"expected a normal declarative method call for {site.name}")
        data["normal"] = "block_total.hthr / BlockInit::total on accepted code with vacant names"
    elif rule.clause in DECLARATIVE_METHODS:
        # The reader checks that these follow the missing-name guard
        # and the strict early exit, on the same receiver and name.
        if (rule.name != "DeclarativeEnvironmentRecord.SetMutableBinding" or site.marker != "!"
                or site.name not in ("CreateMutableBinding", "InitializeBinding")):
            raise ValueError(f"unreviewed declarative method call {site.name}")
        data["normal"] = "declarative_laws.hthr / DeclarativeEnvironment::recreated"
    elif rule.clause == statement_schema.BOUND and site.marker == "!":
        if site.name != "InitializeBinding" or variables.get(site.base) != "Environment":
            raise ValueError("expected the supplied environment for initialization")
        data["normal"] = "module_initialize.hthr / LocalRecord::bound_name on a reserved cell"
    elif rule.clause == statement_schema.LEXICAL and site.marker == "!":
        if site.name not in declaration_model.NORMAL:
            raise ValueError("unreviewed declaration assertion")
        data["normal"] = declaration_model.NORMAL[site.name]
    elif rule.clause in namespace_schema.ACCESS and site.marker == "!":
        expected, proof = namespace_access.NORMAL.get(rule.clause, ("", ""))
        if site.name != expected:
            raise ValueError(f"unexpected namespace assertion for {site.name}")
        data["normal"] = proof
    elif site.marker == "!" or normal:
        if not normal or site.marker != "!" or normal[:2] != (site.base, site.args):
            raise ValueError(f"unreviewed normal completion assertion for {site.name}")
        data["normal"] = normal[2]
    if "normal" in data:
        # A proof about the implementation (ordinary storage, for
        # example) need not depend on any earlier step of the caller.
        # Data-flow checks below record the local evidence when it does.
        data["normal_from"] = []
    if site.base:
        data["receiver"] = argument(site.base, decl.receiver, variables, catalog)
    data["arguments"] = [argument(text, ty, variables, catalog) for text, ty in zip(site.args, decl.inputs)]
    return data


def guard(text):
    if text.startswith(("If ", "Else if ")):
        match = re.match(r"(?:If |Else if )(.+?), (?:then$|(?:return|throw|set|let|reverse|perform|append|suspend) )", text)
        if not match:
            raise ValueError(f"unsupported test {text!r}")
        return "condition", match[1]
    if test := re.fullmatch(r"For each own property key .+? such that (.+), "
                            r"in (?:ascending|descending) (?:numeric index order|chronological order of property creation), do", text):
        return "condition", test[1]
    if bitwise_model.UNTIL.fullmatch(text):
        return "condition", text.removeprefix("Repeat, until ").removesuffix(",")
    if text.startswith("Repeat, while "):
        return "condition", text.removeprefix("Repeat, while ").removesuffix(",")
    if text.startswith("Assert: "):
        return "assertion", text.removeprefix("Assert: ").removesuffix(".")
    return None



# Narrow only conditions in this fragment with a known interpretation.
# The statement readers still check the complete spelling of every test.
TYPE_TESTS = {
    "either a String, a Number, a BigInt, or a Symbol": "String|Number|BigInt|Symbol",
    "a List of errors": "SyntaxErrors",
    "a function object": "Function", "a Proxy exotic object": "Proxy",
    "a Private Name": "PrivateName",
    "a Number": "Number", "a BigInt": "BigInt", "an Object": "Object", "a Boolean": "Boolean",
    "a String": "String", "a Symbol": "Symbol", "a property key": "Key", "a Reference Record": "Reference",
    "an Environment Record": "Environment", "a Function Environment Record": "FunctionEnvironment",
    "*undefined*": "Undefined", "*null*": "Null", "~empty~": "Empty", "either *undefined* or *null*": "Undefined|Null",
}
LOCATION = rf"{VAR}(?:\.\[\[[A-Za-z]+\]\])?"
LENGTH = re.compile(rf"the length of ({VAR})")
UNIT = re.compile(rf"the numeric value of the code unit at index ({VAR}) within ({VAR})")
INDICES = re.compile(rf"For each integer ({VAR}) such that 0 ≤ \1 &lt; min\(({VAR}), ({VAR})\), in ascending order, do")
LIST_LENGTH = re.compile(rf"the number of elements in ({VAR})")
LIST_INDEX = re.compile(rf"({VAR})\[({VAR})\]")
WHILE_INDEX = re.compile(rf"Repeat, while ({VAR}) &lt; ({VAR}),")
REQUIRE_SLOT = re.compile(rf"Perform \? RequireInternalSlot\(({VAR}), \[\[(MapData|SetData)\]\]\)\.")
EACH = re.compile(rf"For each (element|code point|Private Name|PrivateElement|Record {{ \[\[Key\]\], \[\[Value\]\] }}) ({VAR}) of ({LOCATION}), do")
LIVE_KEY = re.compile(rf"({LOCATION} is not ~empty~) and SameValue\(")
NO_USER_CODE = '<emu-meta suppress-effects="user-code">'


def describe(domain):
    if not domain:
        raise ValueError("inconsistent type constraints")
    for ty, group in MEMBERS.items():
        if domain == group:
            return ty
    return union(sorted(domain))


@dataclass
class Flow:
    declared: dict
    # name or field -> (remaining type, source steps contributing to it)
    facts: dict = field(default_factory=dict)
    same: dict = field(default_factory=dict)
    # A local bound to a Reference Record’s [[Base]] can refine its name.
    bases: dict = field(default_factory=dict)
    # Associate lengths and index bounds with their particular list or
    # string. A loop may refresh a length only from that same list.
    lengths: dict = field(default_factory=dict)
    bounds: dict = field(default_factory=dict)
    # Fresh indexed Map entries have either two live fields or two holes.
    paired: set = field(default_factory=set)

    def copy(self):
        return Flow(self.declared.copy(), self.facts.copy(), self.same.copy(), self.bases.copy(),
                    self.lengths.copy(), self.bounds.copy(), self.paired.copy())

    def fact(self, text, catalog):
        # A slot's type is available only on the right kind of record.
        # A nonempty intersection with a declared union is insufficient
        # when the receiver can still be absent on the current path.
        if m := re.fullmatch(rf"({VAR})\.\[\[(\w+)\]\]", text):
            owner, _ = self.fact(m[1], catalog)
            receiver, _ = slot_type(owner, m[2])
            if (m[2] in PRIMITIVE_DATA or m[2] in ("BoundTargetFunction", "Realm")) and text not in self.facts:
                raise ValueError(f"missing slot guard for {text}")
            if m[2] in DATA_SLOTS and text not in self.facts:
                raise ValueError(f"missing RequireInternalSlot for {text}")
            if not members(owner) <= members(receiver):
                raise ValueError(f"cannot read {text} on {owner}, expected {receiver}")
        if m := re.fullmatch(rf"𝔽\(ℝ\(({VAR})\)\)", text):
            ty, why = self.fact(m[1], catalog)
            if ty != "BigInt":
                raise ValueError("expected the BigInt branch before numeric conversion")
            return "Number", why
        if m := size.NUMBER.fullmatch(text):
            ty, why = self.fact(m[1], catalog)
            if ty != "Index" or m[1] not in self.bounds:
                raise ValueError(f"missing bounds for Number index {m[1]}")
            return "Number", why
        if text in self.facts:
            return self.facts[text]
        return infer(text, self.declared, catalog), frozenset()

    def check(self, arg, catalog):
        text = arg["text"]
        if text.startswith("« ") and text.endswith(" »"):
            # A list literal's outer type can conceal a possibly empty
            # field. Check its elements in the same branch as the call.
            element = "SlotName" if arg["expected"] == "List<SlotName>" else "Value"
            arg["items"] = [argument(x, element, self.declared, catalog) for x in text[2:-2].split(", ")]
            for item in arg["items"]:
                self.check(item, catalog)
        ty, why = self.fact(text, catalog)
        if arg["refine"]:
            if not members(ty) <= members(arg["expected"]):
                raise ValueError(f"cannot refine {arg['text']} from {ty} to {arg['expected']}")
        # Preserve a known stronger type even for a broad formal
        # parameter. GetMethod accepts any Value, for example, but a
        # proxy passes its handler only after the Object assertion.
        if arg["refine"] or (why and members(ty) < members(arg["inferred"])):
            arg.update(refined=ty, evidence=sorted(why))

    def assign(self, name, expr, catalog, path, *, new):
        if new and (numeric.RATIO.fullmatch(expr) or numeric.TRUNC.fullmatch(expr)):
            if name in self.declared:
                raise ValueError(f"duplicate binding {name}")
            ty, _ = numeric.binding(expr, lambda arg: self.fact(arg, catalog)[0])
            self.declared[name] = ty
            return
        if m := LIST_LENGTH.fullmatch(expr):
            if self.fact(m[1], catalog)[0] not in DATA_SLOTS.values():
                raise ValueError("expected a Map or Set data length")
            if new and name in self.declared:
                raise ValueError(f"duplicate binding {name}")
            if not new and self.lengths.get(name) != m[1]:
                raise ValueError(f"cannot refresh {name} from {m[1]}")
            self.declared[name], self.lengths[name] = "Index", m[1]
            return
        if new and (m := LIST_INDEX.fullmatch(expr)):
            if name in self.declared or m[1] not in self.bounds.get(m[2], ()):
                raise ValueError(f"missing bound on {m[2]} for {m[1]}")
            kind = self.declared[m[1]]
            if kind == "List<MapEntry>":
                self.paired.add(name)
                self.declared[name] = "MapEntry"
            elif kind == "List<SetCell>":
                self.declared[name] = "Value|Empty"
            else:
                raise ValueError("expected indexed Map or Set data")
            return
        if not new and expr == f"{name} + 1" and self.declared.get(name) == "Index":
            if name in self.lengths:
                raise ValueError("cannot update length")
            self.bounds.pop(name, None)
            return
        if new and expr.startswith("? LengthOfArrayLike("):
            if name in self.declared or self.fact(expr, catalog)[0] != "Index":
                raise ValueError("expected a fresh binding for an array-like length")
            self.declared[name] = "ArrayLength"
            return
        if new and (m := utf.RELATIVE.fullmatch(expr)) and self.declared.get(m[1]) in ("Length", "ArrayLength"):
            if name in self.declared or self.declared.get(m[2]) != "IntegerOrInfinity":
                raise ValueError("expected a fresh relative index")
            self.declared[name] = "IntegerOrInfinity"
            self.facts[name] = "IntegerOrInfinity", frozenset((path,))
            return
        if new and (m := LENGTH.fullmatch(expr)):
            if name in self.declared or self.fact(m[1], catalog)[0] != "String":
                raise ValueError("expected a fresh binding for a String length")
            self.declared[name], self.lengths[name] = "Length", m[1]
            return
        if new and (m := utf.UNIT_AT.fullmatch(expr)):
            index = m[1] + (m[2] or "")
            if name in self.declared or m[3] not in self.bounds.get(index, ()):
                raise ValueError(f"missing bound on {index} for {m[3]}")
            self.declared[name] = "CodeUnit"
            return
        if not new and (m := utf.INCREMENT.fullmatch(expr)):
            if name != m[1] or name not in self.bounds or self.fact(m[2], catalog)[0] != "PointInfo":
                raise ValueError("expected a bounded cursor and a CodePointAt record")
            self.bounds.pop(name)
            return
        if new and (m := UNIT.fullmatch(expr)):
            if name in self.declared or m[2] not in self.bounds.get(m[1], ()):
                raise ValueError(f"missing bound on {m[1]} for {m[2]}")
            self.declared[name] = "UnitValue"
            return
        if not new and expr == "a new empty List":
            ty = infer(name, self.declared, catalog)
            if not ty.startswith("List<") or "|" in ty:
                raise ValueError(f"expected a list at {name}")
            why = frozenset()
        else:
            ty, why = self.fact(expr, catalog)
        if new:
            if name in self.declared:
                raise ValueError(f"duplicate binding {name}")
            self.declared[name] = infer(expr, self.declared, catalog)
            if m := re.fullmatch(rf"({VAR})\.\[\[Base\]\]", expr):
                self.bases[name] = m[1]
        else:
            self.paired.discard(name.split(".", 1)[0])
            if (slot := re.fullmatch(rf"{VAR}\.\[\[(\w+)\]\]", name)):
                if slot[1] in PRIMITIVE_DATA and name not in self.facts:
                    raise ValueError(f"missing creation of {name}")
            expected = infer(name, self.declared, catalog)
            if not members(ty) <= members(expected):
                raise ValueError(f"assignment of {ty} to {name}: expected {expected}")
            if (name in self.same or name in self.bases or name.removesuffix(".[[Base]]") in self.bases.values()
                    or any(k.startswith(name + ".") for k in self.facts)
                    or name in self.lengths or name in self.lengths.values() or name in self.bounds):
                raise ValueError(f"unhandled update of related bindings for {name}")
        if expr.startswith("? OrdinaryCreateFromConstructor("):
            (site,) = calls(expr)
            if len(site.args) == 3 and (slot := re.fullmatch(r"« \[\[([A-Za-z]+)\]\] »", site.args[2])):
                self.facts[f"{name}.[[{slot[1]}]]"] = "Undefined", frozenset((path,))
        if expr.startswith("? ToPrimitive("):
            # The translated operation has a stronger codomain than its
            # ecmarkup header. No successful path returns an object.
            ty = "Primitive"
        if re.fullmatch(rf"\? CreateListFromArrayLike\({VAR}, ~property-key~\)", expr):
            # ArrayLike::restricted and key_success witness this refinement.
            if ty != "List<Value>":
                raise ValueError("unexpected array-like list result")
            ty = "List<Key>"
        self.facts[name] = ty, why | {path}

    def check_suppressed(self, site, data, catalog):
        if site.name not in ("ToNumeric", "ToNumber", "ToBigInt") or site.marker != "?":
            raise ValueError("unsupported suppression of user-code effects")
        ty, why = self.fact(site.args[0], catalog)
        if not members(ty) <= members("Primitive"):
            raise ValueError(f"{site.name} can run user code on {site.args[0]} of type {ty}")
        data["no_user_code"] = {"ToNumber": "number_laws.hthr / Calls::primitive_number",
                                "ToNumeric": "order_laws.hthr / Calls::primitive_numeric",
                                "ToBigInt": "bigint_laws.hthr / Calls::primitive_bigint"}[site.name]
        data["primitive_from"] = sorted(why)

    def check_normal(self, site, data, catalog):
        if site.name == "IsLooselyEqual":
            why = set()
            for expr in site.args:
                ty, reason = self.fact(expr, catalog)
                # A nested ? propagates before the !. The successful
                # return type in Heather is the smaller Primitive.
                if not expr.startswith("? ToPrimitive(") and not members(ty) <= members("Primitive"):
                    raise ValueError(f"! IsLooselyEqual can throw on {expr} of type {ty}")
                why.update(reason)
        elif site.name == "ToNumber":
            ty, why = self.fact(site.args[0], catalog)
            if not members(ty) <= {"String", "Boolean"}:
                raise ValueError("! ToNumber requires a Boolean or String here")
        elif site.name == "ToString":
            key, why = self.fact(site.args[0], catalog)
            if not members(key) <= members("Stringable"):
                raise ValueError("! ToString requires a non-Symbol primitive")
        else:
            # The assumption is recorded explicitly as a dependency.
            ordinary = site.base + " is an ordinary object"
            if ordinary not in self.facts:
                raise ValueError("! [[GetPrototypeOf]] requires an ordinary object")
            _, why = self.facts[ordinary]
        data["normal_from"] = sorted(why)

    def assume(self, condition, truth, path, catalog):
        if condition.endswith(" is an ordinary object") and truth:
            self.facts[condition] = "Object", frozenset((path,))
        if truth and (m := utf.BOUND.fullmatch(condition)):
            if self.declared.get(m[1]) != "Index" or self.declared.get(m[2]) != "Length":
                raise ValueError("expected a String position and length")
            self.bounds[m[1]] = frozenset((self.lengths[m[2]],))
        if not truth and (m := utf.FINAL.fullmatch(condition)):
            source = self.lengths.get(m[3])
            if self.declared.get(m[1]) != "CodeUnit" or source not in self.bounds.get(m[2], ()):
                raise ValueError("expected a bounded first code unit")
            self.bounds[m[2] + " + 1"] = frozenset((source,))
        def narrow(name, target, positive):
            ty, reason = self.fact(name, catalog)
            group = members(target)
            current = members(ty)
            after = current & group if positive else current - group
            if after == current:
                return
            self.facts[name] = describe(after), reason | {path}
            if name in self.bases and after <= members("Environment"):
                key = self.bases[name] + ".[[ReferencedName]]"
                ty, why = self.fact(key, catalog)
                self.facts[key] = describe(members(ty) & members("String")), why | reason | {path}
            if name in self.same:
                other, linked = self.same[name]
                ty, why = self.fact(other, catalog)
                # SameType cannot distinguish callable from other objects.
                if after & members("Object"):
                    after |= members("Object")
                self.facts[other] = describe(members(ty) & after), why | reason | {linked, path}

        if condition in ("NewTarget is *undefined*", "NewTarget is not *undefined*"):
            narrow("NewTarget", "Undefined", truth != ("not " in condition))
        if truth and (m := re.fullmatch(rf"({VAR}) is a bound function exotic object", condition)):
            narrow(m[1], "PlainFunction", True)
            self.facts[m[1] + ".[[BoundTargetFunction]]"] = "Function", frozenset((path,))
        if truth and (m := re.fullmatch(rf"({VAR}) has a \[\[Realm\]\] internal slot", condition)):
            self.facts[m[1] + ".[[Realm]]"] = "Realm", frozenset((path,))

        if m := re.fullmatch(rf"({VAR}) is (not )?an integral Number", condition):
            if truth != bool(m[2]):
                narrow(m[1], "Number", True)
                self.facts[f"{m[1]} is an integral Number"] = "Number", frozenset((path,))
        if m := predicate_model.BOUND.fullmatch(condition):
            if f"{m[1]} is an integral Number" not in self.facts:
                raise ValueError("expected an integral Number before testing its magnitude")
        if m := re.fullmatch(rf"({VAR}) is not in the inclusive interval from 2 to 36", condition):
            if self.declared.get(m[1]) != "IntegerOrInfinity":
                raise ValueError("expected a converted radix")
            if not truth:
                narrow(m[1], "Radix", True)
        if m := size.RANGE.fullmatch(condition):
            if self.declared.get(m[1]) != "IntegerOrInfinity":
                raise ValueError("expected an integer or infinity")
            if not truth:
                narrow(m[1], "Index", True)
        if m := utf.OUTSIDE.fullmatch(condition):
            if (self.declared.get(m[1]) != "IntegerOrInfinity"
                    or self.declared.get(m[2]) not in ("Length", "ArrayLength")):
                raise ValueError("expected an integer or infinity and a length")
            if not truth:
                # Success excludes both infinities and negative integers.
                narrow(m[1], "Index", True)
                # A numeric bound does not grant access to any string's units.
                self.bounds[m[1]] = frozenset((self.lengths[m[2]],)) if m[2] in self.lengths else frozenset()

        # Both facts hold on the true edge. The false edge supplies
        # neither fact. Only split two complete, recognized type tests.
        conjunction = re.fullmatch(rf"({VAR}) is (.+) and ({VAR}) is (.+)", condition)
        slot = re.fullmatch(rf"({VAR}) is an Object and \1 has a \[\[([A-Za-z]+)\]\] internal slot", condition)
        if slot and slot[2] in PRIMITIVE_DATA:
            if truth:
                narrow(slot[1], "Object", True)
                self.facts[f"{slot[1]}.[[{slot[2]}]]"] = PRIMITIVE_DATA[slot[2]], frozenset((path,))
        elif conjunction and conjunction[2] in TYPE_TESTS and conjunction[4] in TYPE_TESTS:
            if truth:
                narrow(conjunction[1], TYPE_TESTS[conjunction[2]], True)
                narrow(conjunction[3], TYPE_TESTS[conjunction[4]], True)
        elif match := re.fullmatch(rf"({LOCATION}) is (not )?(.+)", condition):
            if target := TYPE_TESTS.get(match[3]):
                positive = truth != bool(match[2])
                narrow(match[1], target, positive)
                if target == "Empty" and match[1].endswith(".[[Key]]"):
                    entry = match[1].removesuffix(".[[Key]]")
                    if entry in self.paired:
                        narrow(entry + ".[[Value]]", target, positive)
        elif m := re.fullmatch(rf"SameType\(({VAR}), ({VAR})\) is \*(true|false)\*", condition):
            if truth == (m[3] == "true"):
                self.same[m[1]] = m[2], path
                self.same[m[2]] = m[1], path
        elif m := re.fullmatch(rf"Is(\w+)\(({VAR})\) is \*(true|false)\*", condition):
            test, name, value = m[1], m[2], truth == (m[3] == "true")
            base, key = name + ".[[Base]]", name + ".[[ReferencedName]]"
            if test == "Callable":
                narrow(name, "Function", value)
            elif test == "UnresolvableReference":
                narrow(base, "Unresolvable", value)
                if value:
                    narrow(key, "String", True)
            elif test == "PropertyReference":
                narrow(base, "Value", value)
                if not value:
                    narrow(key, "String", True)
            elif test == "PrivateReference":
                narrow(key, "PrivateName", value)


def join(paths):
    """Only bind names supplied on every path that can still reach the join."""
    if not paths:
        return None
    result = paths[0].copy()
    for p in paths[1:]:
        result.declared = {k: union((ty, p.declared[k])) for k, ty in result.declared.items() if k in p.declared}
        result.facts = {k: (union((ty, p.facts[k][0])), why | p.facts[k][1])
                        for k, (ty, why) in result.facts.items() if k in p.facts}
        result.same = {k: v for k, v in result.same.items() if p.same.get(k) == v}
        result.bases = {k: v for k, v in result.bases.items() if p.bases.get(k) == v}
        result.lengths = {k: v for k, v in result.lengths.items() if p.lengths.get(k) == v}
        result.bounds = {k: v for k, v in result.bounds.items() if p.bounds.get(k) == v}
        result.paired &= p.paired
    return result


MODULO = re.compile(rf"ℝ\(({VAR})\) modulo 2<sup>({VAR}|64)</sup>")
HIGH_RESIDUE = re.compile(rf"If ({VAR}) ≥ 2<sup>({VAR} - 1|63)</sup>, return ℤ\(({VAR}) - 2<sup>({VAR}|64)</sup>\)\.")


def residue_type(flow, expr, catalog, width):
    m = MODULO.fullmatch(expr)
    if not m or flow.fact(m[1], catalog)[0] != "BigInt":
        raise ValueError("expected modulo of a converted BigInt")
    if m[2] != width or (width != "64" and flow.fact(width, catalog)[0] != "Index"):
        raise ValueError("expected ToIndex before the BigInt modulus")
    return f"Residue<{m[2]}>"


def width_step(rule, flow, text, path, catalog):
    """Track the exponent carried by a residue, including the zero-bit case."""
    width = rule.parameters[0][0] if len(rule.parameters) == 2 else "64"
    if m := re.fullmatch(rf"Set ({VAR}) to \? ToIndex\(\1\)\.", text):
        if m[1] != width or flow.fact(width, catalog)[0] != "Value" or flow.fact(f"? ToIndex({width})", catalog)[0] != "Index":
            raise ValueError("expected an unchecked bit count and ToIndex")
        flow.declared[m[1]] = "Index"
        flow.facts[m[1]] = "Index", frozenset((path,))
    elif m := re.fullmatch(rf"Let ({VAR}) be (ℝ\(.+)\.", text):
        if m[1] in flow.declared:
            raise ValueError("expected a fresh BigInt residue")
        flow.declared[m[1]] = residue_type(flow, m[2], catalog, width)
    elif m := HIGH_RESIDUE.fullmatch(text):
        half = "63" if m[4] == "64" else m[4] + " - 1"
        if m[2] != half or m[1] != m[3] or flow.fact(m[1], catalog)[0] != f"Residue<{m[4]}>":
            raise ValueError("expected the sign threshold and subtraction for the same residue")
    elif m := re.fullmatch(r"Return ℤ\((.+)\)\.", text):
        if m[1].startswith("ℝ("):
            residue_type(flow, m[1], catalog, width)
        elif not flow.fact(m[1], catalog)[0].startswith("Residue<"):
            raise ValueError("expected a BigInt residue")
    elif re.fullmatch(rf"(?:Set {VAR} to|Let {VAR} be) \? ToBigInt\({VAR}\)\.", text):
        if width != "64" and flow.fact(width, catalog)[0] != "Index":
            raise ValueError("expected ToIndex before ToBigInt")
        return False  # The ordinary assignment check handles the BigInt result.
    else:
        raise ValueError("expected a BigInt width conversion step")
    return True


def check_view(rule, catalog):
    # A getter can use the slots only after its brand check. The view
    # union also narrows on the two arms of the DataView slot test.
    if rule.clause in INDEX_METHODS or rule.clause == ORDINARY_OWN:
        reader = typed_key.read(rule)
    elif rule.clause in TYPED_ELEMENT_OPS:
        reader = typed_index.read(rule)
    elif rule.clause in TYPED_CONSTRUCTION:
        reader = typed_create.read(rule)
    else:
        reader = (typed_views if rule.clause in TYPED_VIEWS else view_model).read(rule)
    variables = initial(rule, catalog) | reader.types
    checked = {}
    for i, (path, raw) in enumerate(numbered(rule), 1):
        sites = []
        current = variables | reader.arm_types.get(i, {})
        for site in calls(raw):
            data = check_site(rule, site, current, catalog)
            if any(arg["refine"] for arg in data["arguments"]):
                raise ValueError(f"{rule.label}: unchecked argument of {site.name}")
            sites.append((site, data))
        if reader.refinement and reader.refinement[0] == i:
            _, obj, slot, ty = reader.refinement
            require_slot = ("RequireInternalSlot", (obj, f"[[{slot}]]"))
            if [(call.name, call.args) for call, _ in sites] != [require_slot]:
                raise ValueError(f"{rule.label}: missing slot check")
            variables[obj] = ty
        if reader.converted and reader.converted[0] == i:
            variables[reader.converted[1]] = "Boolean"
        checked[path] = guard(raw.strip().removeprefix("1. ")), sites
    return checked


def check_typed(rule, catalog, local_types, after=None, before=None):
    # The step reader has checked the reaching definitions. Local types
    # need only include bindings used as arguments to abstract calls.
    variables = initial(rule, catalog) | local_types
    origins = {}
    checked = {}
    for i, (path, raw) in enumerate(numbered(rule), 1):
        if before and i in before:
            variables.update(before[i])
            origins.update(dict.fromkeys(before[i], path))
        sites = []
        for site in calls(raw):
            data = check_site(rule, site, variables, catalog)
            if raw[:site.start].endswith(NO_USER_CODE):
                kind = generator_schema.BRANDED.get(rule.clause)
                if (not kind or site.name != "GeneratorResume" or site.marker != "?"
                        or site.args != ("*this* value", "~empty~", f'*"%{kind}IteratorPrototype%"*')):
                    raise ValueError(f"{rule.label}: unchecked suppression of user code")
                data["no_user_code"] = "generator_quiet.hthr / Client::quiet"
                data["brand"] = f"%{kind}IteratorPrototype%"
            if any(arg["refine"] for arg in data["arguments"]):
                raise ValueError(f"{rule.label}: unchecked argument of {site.name}")
            if "normal" in data and (site.name in ("CreateDataPropertyOrThrow", "ToUint32")
                                     or rule.clause in FUNCTION_LABELS):
                # Follow the fresh object or the String introduced
                # by an array index test, including the loop predicate.
                if site.args[0] not in origins:
                    raise ValueError(f"{rule.label}: missing binding for {site.name}")
                data["normal_from"] = [origins[site.args[0]]]
            if rule.clause in (ARRAY_FROM_LIST, LIST_FROM_ARRAY) and site.name == "ToString":
                counter = size.NUMBER.fullmatch(site.args[0])[1]
                if counter not in origins:
                    raise ValueError(f"{rule.label}: missing counter for the numeric key")
                data["normal_from"] = [origins[counter]]
            if rule.clause == prop_grammar.CLAUSE and site.name == "ToString":
                data["normal_from"] = [origins[site.args[0]]]
            if rule.clause in instantiation_grammar.METHOD and site.name == "DefinePropertyOrThrow":
                data["normal_from"] = [origins[site.args[0]]]
            if rule.clause == PROMOTE and site.name == "DefinePropertyOrThrow":
                if site.args[0] == rule.parameters[2][0]:
                    data["normal_from"] = [origins[site.args[0]]]
            if rule.clause in arguments_schema.INTERNAL and "normal" in data:
                key = site.args[2] if site.name == "OrdinaryDefineOwnProperty" else site.base or site.args[0]
                data["normal_from"] = [origins[key]]
                if site.name == "Set":
                    # The reader checked the immediately preceding assertion.
                    data["normal_from"].append((*path[:-1], path[-1] - 1))
            if rule.clause in arguments_schema.HEADERS and "normal" in data:
                key = site.base or site.args[0]
                if site.name == "ToString":
                    key = size.NUMBER.fullmatch(key)[1]
                data["normal_from"] = [origins[key]]
            if rule.clause == NON_ENUMERABLE:
                # WriteReader checked the assertion on this very receiver.
                data["normal_from"] = [(1,)]
            if rule.clause == statement_schema.BOUND and "normal" in data:
                # This guard selects the environment. A waiting binding
                # is a separate premise, established at instantiation.
                data["normal_from"] = [(1,)]
            if rule.clause == statement_schema.LEXICAL and "normal" in data:
                # The entry must still be waiting after the initializer.
                # Lookup supplies the saved reference, not that premise.
                data["normal_from"] = [origins[site.args[0]]] if site.args[0] in origins else []
            if rule.clause == BLOCK_INIT and site.kind == "method":
                data["normal_from"] = [origins[arg] for arg in site.args if arg in origins]
            if rule.clause in DECLARATIVE_METHODS:
                data["normal_from"] = [(1,), (1, 1)]
                if site.name == "InitializeBinding":
                    data["normal_from"].append((1, 2))
            sites.append((site, data))
        checked[path] = guard(raw.strip().removeprefix("1. ")), sites
        if after and i in after:
            variables.update(after[i])
            origins.update(dict.fromkeys(after[i], path))
    return checked


def check_bytes(rule, catalog):
    # raw_model reads all arms together, including the binding of the
    # conversion column and both joins for the bytes or integer result.
    _, operation = raw_model.read(rule)
    variables = initial(rule, catalog)
    parameter = rule.parameters[1][0]
    checked = {}
    binding = None
    for path, raw in numbered(rule):
        text = raw.strip().removeprefix("1. ")
        if operation and text.startswith(f"Let {operation} be "):
            binding = path
        test = guard(text)
        sites = []
        for site in calls(raw):
            if site.kind == "closure":
                if not binding or site.name != operation or site.args != (parameter,) or site.marker != "!":
                    raise ValueError("expected ! on the bound conversion with the original numeric input")
                targets = {r.operation: r.tag for r in rule.elements if r.operation}
                expected = {name for name in raw_model.TAGS if name not in raw_model.FORMATS}
                if set(targets.values()) != expected:
                    raise ValueError("incomplete conversion column")
                for name, tag in targets.items():
                    d = catalog.get(name)
                    output = "BigInt" if tag in {"bigint64", "biguint64"} else "IntegralNumber"
                    if (not d or d.kind != "operation" or d.inputs != ("Value",) or d.required != 1
                            or not d.completion or d.result != output):
                        raise ValueError(f"unexpected conversion signature for {name}")
                data = {"name": site.name, "kind": site.kind, "marker": site.marker, "targets": targets,
                        "arguments": [argument(parameter, "Number|BigInt", variables, catalog)],
                        "result": "IntegralNumber|BigInt", "normal_from": [binding],
                        "normal": "element_calls.hthr / ArrayElement::convert for a matching numeric kind"}
            else:
                data = check_site(rule, site, variables, catalog)
                if data["result"] != "Boolean" or any(arg["refine"] for arg in data["arguments"]):
                    raise ValueError("expected an element predicate on the original type")
            sites.append((site, data))
        checked[path] = test, sites
    return checked


def declaration_contracts(evaluation):
    return {
        "Evaluation": evaluation,
        "StringValue": Contract("syntax", "Node", (), 0, "String", False, "sec-static-semantics-stringvalue"),
        "PutValue": Contract("operation", "", ("Reference|Value", "Value"), 2, "Unused", True, "sec-putvalue"),
        "BoundNames": Contract("syntax", "Node", (), 0, "List<String>", False, "sec-static-semantics-boundnames"),
        "BindingClassDeclarationEvaluation": Contract("syntax", "Node", (), 0, "Function", True,
                                                       "sec-runtime-semantics-bindingclassdeclarationevaluation"),
        "InitializeBoundName": Contract("operation", "", ("String", "Value", "Environment|Undefined"), 3, "Unused",
                                        True, statement_schema.BOUND),
        "InitializeBinding": Contract("method", "Environment", ("String", "Value"), 2, "Unused", True,
                                       "table-abstract-methods-of-environment-records"),
        "IsAnonymousFunctionDefinition": Contract("operation", "", ("AssignmentExpression|Initializer|Expression",),
                                                   1, "Boolean", False, "sec-isanonymousfunctiondefinition"),
        "NamedEvaluation": Contract("syntax", "Node", ("Key|PrivateName",), 1, "Function", True,
                                    "sec-runtime-semantics-namedevaluation"),
        "BindingInitialization": Contract("syntax", "Node", ("Value", "Environment|Undefined"), 2, "Unused", True,
                                          "sec-runtime-semantics-bindinginitialization"),
        "ResolveBinding": Contract("operation", "", ("String", "Environment|Undefined"), 1, "Reference", True,
                                   "sec-resolvebinding"),
        "InitializeReferencedBinding": Contract("operation", "", ("Reference", "Value"), 2, "Unused", True,
                                                "sec-initializereferencedbinding"),
        "GetValue": Contract("operation", "", ("Reference|Value",), 1, "Value", True, "sec-getvalue"),
    }


def check_statement(rule, catalog):
    plan = statement_model.read(rule)
    update = Contract("operation", "", ("Completion", "NonCompletion"), 2, "Completion", True, statement_schema.UPDATE)
    if catalog["UpdateEmpty"] != update:
        raise ValueError("expected UpdateEmpty to propagate a whole completion")
    if rule.clause == statement_schema.UPDATE:
        return check_typed(rule, catalog, {})
    evaluation = catalog["Evaluation"]
    if evaluation != Contract("syntax", "Node", (), 0, "Reference|Value", True, "sec-evaluation"):
        raise ValueError("unexpected Evaluation signature")
    if rule.clause in statement_schema.DECLARATIONS:
        local = catalog
        if rule.clause == statement_schema.EXPORT and rule.name in statement_schema.FORWARD:
            receiver = statement_schema.FORWARD[rule.name]
            slot = Contract("syntax", receiver, (), 0, "Empty", True, evaluation.clause)
            local = {**catalog, "Evaluation": slot}
        if rule.name in ("lexical_declaration", "comma_binding"):
            # The pattern path delegates to BindingInitialization,
            # whose normal result is unused. A single name returns empty.
            result = "Unused|Empty"
            slot = Contract("syntax", "BindingList|LexicalBinding", (), 0, result, True, evaluation.clause)
            local = {**catalog, "Evaluation": slot}
        checked = check_typed(rule, local, {}, plan.after, plan.before)
        expected = declaration_contracts(local["Evaluation"])
        for _, sites in checked.values():
            for site, data in sites:
                if local[site.name] != expected.get(site.name) or data.get("receiver", {}).get("refine"):
                    raise ValueError(f"unexpected declaration contract for {site.name}")
        return checked
    if rule.production == statement_schema.NONEMPTY:
        new = Contract("operation", "", ("Environment|Null",), 1, "DeclarativeEnvironment", False, NEW_DECLARATIVE)
        start = Contract("operation", "", ("Node", "DeclarativeEnvironment"), 2, "Unused", False, BLOCK_INIT)
        if catalog["NewDeclarativeEnvironment"] != new or catalog["BlockDeclarationInstantiation"] != start:
            raise ValueError("unexpected block initialization signature")
        body = Contract("syntax", "StatementList", (), 0, "Completion", True, evaluation.clause)
        return check_typed(rule, {**catalog, "Evaluation": body}, {}, plan.after)
    if rule.clause == statement_schema.MODULE:
        slot = Contract("syntax", "ModuleItemList|ModuleItem", (), 0, "Value|Empty", True, evaluation.clause)
        return check_typed(rule, {**catalog, "Evaluation": slot}, {}, plan.after)
    if rule.clause in (statement_schema.BLOCK, statement_schema.EMPTY):
        # ? extracts the normal value (possibly ~empty~) of the left
        # child. Completion captures the full result of the right child.
        slot = Contract("syntax", "StatementList|StatementListItem", (), 0, "Value|Empty", True, evaluation.clause)
        return check_typed(rule, {**catalog, "Evaluation": slot}, {}, plan.after, plan.before)
    caught = catalog["CatchClauseEvaluation"]
    if caught != Contract("syntax", "Node", ("Value",), 1, "Value|Empty", True,
                          "sec-runtime-semantics-catchclauseevaluation"):
        raise ValueError("unexpected CatchClauseEvaluation signature")
    # Here Evaluation is applied only to statement nodes. Its result
    # includes returns and labelled jumps, all captured by Completion.
    local = {**catalog, "Evaluation": Contract("syntax", "Block|Finally", (), 0, "Completion", True, evaluation.clause),
             "CatchClauseEvaluation": Contract("syntax", "Catch", caught.inputs, 1, caught.result, True, caught.clause)}
    checked = check_typed(rule, local, {}, plan.after, plan.before)
    for _, sites in checked.values():
        for site, data in sites:
            result = "Value|Empty" if site.name == "CatchClauseEvaluation" else "Completion"
            if data["result"] != result or data.get("receiver", {}).get("refine"):
                raise ValueError(f"unexpected statement contract for {site.name}")
    return checked


def check_start(rule, catalog):
    """The two body operations both supply a whole completion to the epilogue."""
    plan = generator_model.read(rule)
    body = rule.parameters[1][0]
    start = catalog["GeneratorStart"]
    evaluation = catalog["Evaluation"]
    if start != Contract("operation", "", ("Generator", "FunctionBody|Closure0"), 2, "Unused", False, rule.clause):
        raise ValueError("unexpected generator body domain")
    if evaluation != Contract("syntax", "Node", (), 0, "Reference|Value", True, "sec-evaluation"):
        raise ValueError("unexpected Evaluation signature")
    # Evaluation's heading permits any Completion Record. At a FunctionBody
    # the expression-only result refinement no longer applies. Inside the
    # Else arm the formal is known to be callable with no parameters.
    local = {**catalog, "Evaluation": Contract("syntax", "FunctionBody", (), 0, "Completion", True, evaluation.clause),
             body: Contract("closure", "", (), 0, "Completion", True, rule.clause)}
    checked = check_typed(rule, local, {}, plan.after)
    results = {"Evaluation": "Completion", body: "Completion", "Completion": "Completion",
               "NormalCompletion": "NormalCompletion", "CreateIteratorResultObject": "IteratorResult"}
    for _, sites in checked.values():
        for site, data in sites:
            if data["result"] != results.get(site.name) or data.get("receiver", {}).get("refine"):
                raise ValueError(f"unexpected generator body contract for {site.name}")
    return checked


def check_rule(rule, catalog):
    """Visit both branches, including the effects of early return and throw."""
    if rule.clause in statement_schema.HEADERS:
        return check_statement(rule, catalog)
    if (rule.clause not in iterator_schema.HEADERS and rule.clause not in generator_schema.HEADERS
            and any(local_marker(line) for line in rule.steps)):
        raise ValueError(f"{rule.label}: unchecked saved completion")
    if rule.clause in REFLECT_METHODS:
        reflect_model.read(rule)
    if rule.clause == PROMOTE:
        promotion_model.read(rule)
        # Step 10 assigns a new OrdinaryObjectCreate result only on the
        # absent-prototype path. It supplies the backlink's receiver.
        checked = check_typed(rule, catalog, {}, {10: {rule.parameters[2][0]: "Object"}})
        for _, sites in checked.values():
            for site, data in sites:
                if data["result"] != promotion_model.EXPECTED[site.name]:
                    raise ValueError(f"wrong constructor result for {site.name}")
        return checked
    if rule.clause == generator_schema.START:
        return check_start(rule, catalog)
    if rule.clause in iterator_schema.HEADERS or rule.clause in generator_schema.HEADERS:
        reader = generator_model if rule.clause in generator_schema.HEADERS else iterator_model
        plan = reader.read(rule)
        checked = check_typed(rule, catalog, {}, plan.after)
        for _, sites in checked.values():
            for site, data in sites:
                if data["result"] != reader.RESULTS[site.name]:
                    raise ValueError(f"unexpected iterator contract for {site.name}")
        return checked
    if rule.clause in arguments_schema.HEADERS or rule.clause in arguments_schema.INTERNAL:
        reader = arguments_methods if rule.clause in arguments_schema.INTERNAL else arguments_model
        plan = reader.read(rule)
        checked = check_typed(rule, catalog, {}, plan.after)
        for _, sites in checked.values():
            for site, data in sites:
                if data["result"] != reader.RESULTS[site.name] or data.get("receiver", {}).get("refine"):
                    raise ValueError(f"wrong arguments object contract for {site.name}")
        return checked
    if rule.clause in builtin_schema.HEADERS:
        plan = builtin_model.read(rule)
        checked = check_typed(rule, catalog, {}, plan.after)
        for _, sites in checked.values():
            for site, data in sites:
                if data["result"] != builtin_model.RESULTS[site.name] or data.get("receiver", {}).get("refine"):
                    raise ValueError(f"wrong built-in call contract for {site.name}")
        return checked
    if rule.clause == closure_schema.ACTIVE:
        closure_model.active(rule)
        return check_typed(rule, catalog, {})
    if rule.clause == closure_schema.CREATE:
        # The freshly allocated object becomes callable at step 3. The
        # parameter count is finite even though SetFunctionLength also
        # admits infinity. Check all five results before using the locals.
        plan = closure_model.read(rule)
        checked = check_typed(rule, catalog, {}, plan.after)
        for _, sites in checked.values():
            for site, data in sites:
                if data["result"] != closure_model.RESULTS[site.name] or data.get("receiver", {}).get("refine"):
                    raise ValueError(f"wrong function creation contract for {site.name}")
        return checked
    if rule.clause == BLOCK_INIT:
        plan = block_model.read(rule)
        checked = check_typed(rule, catalog, {}, plan.after)
        # Preserve the host conditions under their anchor and opt-in tag.
        for path, raw in numbered(rule):
            if ", normative-optional]" in raw:
                _, sites = checked[path]
                checked[path] = guard(raw.partition("] ")[2]), sites
            for site, data in checked[path][1]:
                if site.kind == "syntax":
                    if data["result"] != block_model.RESULTS[site.name] or data["receiver"]["refine"]:
                        raise ValueError(f"wrong block declaration contract for {site.name}")
                    if site.name == "InstantiateFunctionObject" and catalog[site.name].inputs != (
                            "Environment", "PrivateEnvironment|Null"):
                        raise ValueError("expected both function environment handles")
        return checked
    if rule.clause in ACCESS_HEADERS:
        binding_model.access(rule)
    if rule.name == "InitializeBinding":
        binding_model.binding(rule)
    if rule.clause in namespace_schema.ACCESS:
        return check_typed(rule, catalog, {}, before=namespace_access.read(rule).before)
    if rule.clause in namespace_schema.HEADERS:
        return check_typed(rule, catalog, {}, before=namespace_model.read(rule))
    if rule.clause == module_schema.PARSE:
        return check_typed(rule, catalog, {}, before=parse_module_model.read(rule).before)
    if rule.clause in module_schema.METHODS:
        reader = module_names_model if rule.clause in module_schema.ENUMERATORS else resolve_model
        plan = reader.read(rule)
        return check_typed(rule, catalog, {}, before=plan.before if plan else None)
    if rule.clause in module_schema.REQUESTS:
        step = request_model.read(rule)
        return check_typed(rule, catalog, step if rule.clause == module_schema.IMPORTED else {})
    if rule.clause in MODULE_HEADERS:
        step = module_model.read(rule)
        return check_typed(rule, catalog, {}, before=step.before if step else None)
    if rule.clause in DECLARATIVE_HEADERS:
        declarative.read(rule)
        return check_typed(rule, catalog, {})
    if rule.clause == PROXY_KEYS:
        proxy_model.read(rule)
    if rule.clause == PROXY_GET:
        proxy_get_model.read(rule)
    if rule.clause in KEY_HEADERS:
        key_order_model.read(rule)
        return check_typed(rule, catalog, {})
    if rule.clause == LIST_FROM_ARRAY:
        return check_typed(rule, catalog, {}, list_model.read(rule).after)
    if strict_model.selected(rule):
        strict_model.definition(rule)
        return check_typed(rule, catalog, {})
    if family := syntax_families.BY_CLAUSE.get(rule.clause):
        checked = check_typed(rule, catalog, {}, family.model.read(rule)[1])
        if results := getattr(family.model, "RESULTS", None):
            for _, sites in checked.values():
                for site, data in sites:
                    if data["result"] != results.get(site.name) or data.get("receiver", {}).get("refine"):
                        raise ValueError(f"wrong {family.grammar.METHOD[rule.clause]} result or receiver for {site.name}")
        return checked
    if rule.clause in FUNCTION_LABELS:
        return check_typed(rule, catalog, {}, function_model.read(rule).after)
    if rule.clause in ENUMERABLE_OPS:
        return check_typed(rule, catalog, {}, enumeration_model.read(rule).after)
    if rule.clause in PUBLIC_KEYS:
        return check_typed(rule, catalog, {}, entries_model.read(rule).after)
    if rule.clause in ARRAY_METHODS:
        reader = array_model.read(rule)
        return check_typed(rule, catalog, {}, reader.after, reader.before)
    if rule.clause in BATCH_ENTRY:
        return check_typed(rule, catalog, {}, batch_model.read(rule).after)
    if rule.clause in WRITE_ENTRY or rule.clause in LOOKUP_ENTRY:
        reader = (write_model if rule.clause in WRITE_ENTRY else display_model).read(rule)
        return check_typed(rule, catalog, {}, reader.after)
    if rule.clause in DEFINE_RULES:
        reader = define_model.read(rule)
        return check_typed(rule, catalog, reader.types, reader.after)
    if rule.clause in DESCRIPTOR_RULES:
        descriptor_model.read(rule)
        return check_typed(rule, catalog, {})
    if rule.clause == CANONICAL:
        # Also run ordinary flow analysis to record the parameter type
        # and the reaching definition for both normal completions.
        typed_key.read(rule)
    if (rule.clause in VIEW_HEADERS or rule.clause in TYPED_VIEWS or rule.clause in TYPED_CONSTRUCTION
            or rule.clause in TYPED_ELEMENT_OPS or rule.clause in INDEX_METHODS or rule.clause == ORDINARY_OWN):
        return check_view(rule, catalog)
    if rule.clause in BUFFER_HEADERS:
        return check_typed(rule, catalog, buffer_model.read(rule).types)
    if rule.clause in RAW_HEADERS:
        return check_bytes(rule, catalog)
    # Only the exact throwing guard justifies the Radix refinement.
    if rule.clause == FORMAT:
        radix_model.positional(rule)
    elif rule.clause == FORMAT_METHOD:
        radix_model.prototype(rule)
    # The reader checks the full arithmetic tail in one pass. The only
    # abstract call is the initial ToNumber, checked here as usual.
    rounding = rounding_model.read(rule) if rule.clause in ROUNDING_HEADERS else None
    blocks = {}
    result = {}
    for path, raw in numbered(rule):
        text = re.sub(r"^ *1\. (?:\[[^]]+\] )?", "", raw)
        # The draft spells the inline alternative of the Number conversion
        # “Otherwise”. It joins the same preceding branch as “Else”.
        text = re.sub(r"^Otherwise, let ", "Else, let ", text)
        blocks.setdefault(path[:-1], []).append((path, text, raw))

    def block(parent, flow):
        nonlocal current
        alternatives = []
        for index, (path, text, raw) in enumerate(blocks[parent]):
            current = path
            if not text.startswith("Else") and alternatives:
                flow = join([*alternatives, flow])
                alternatives = []
            if flow is None:
                raise ValueError(f"unreachable step {text!r}")
            test = guard(text)
            yes = flow.copy()
            if test:
                role, condition = test
                yes.assume(condition, True, path, catalog)
            sites = []
            for site in calls(raw):
                # A call in an inline return sees the true edge. The test
                # itself cannot rely on what it is about to establish.
                active = yes if test and site.start >= raw.index(condition) + len(condition) else flow
                if test and site.name == "SameValue" and (m := LIVE_KEY.match(condition)):
                    # A call in the second conjunct can rely on the
                    # first, even though the entire test is still open.
                    if site.start == raw.index(condition) + m.end() - len("SameValue("):
                        active = flow.copy()
                        active.assume(m[1], True, path, catalog)
                if rule.name == "BigInt" and site.name == "ToPrimitive" and active.fact("NewTarget", catalog)[0] != "Undefined":
                    raise ValueError("BigInt must exclude construction before converting its argument")
                data = check_site(rule, site, active.declared, catalog)
                if site.name == "CodePointAt" and site.args[0] not in active.bounds.get(site.args[1], ()):
                    raise ValueError(f"missing bound on {site.args[1]} for {site.args[0]}")
                for arg in data["arguments"]:
                    active.check(arg, catalog)
                if site.base:
                    active.check(data["receiver"], catalog)
                if "normal" in data:
                    active.check_normal(site, data, catalog)
                if raw[:site.start].endswith(NO_USER_CODE):
                    active.check_suppressed(site, data, catalog)
                sites.append((site, data))
            result[path] = test, sites
            if rule.clause == BITWISE_LOOP and bitwise_model.update(flow.declared, path, text, catalog):
                continue
            if rounding and path != (1,):
                if sites or flow.fact(rounding[0], catalog)[0] != "Number":
                    raise ValueError("expected pure rounding on a Number")
                if index + 1 == len(blocks[parent]):
                    flow = None
                continue
            if rule.clause in NUMBER_WIDTH_HEADERS and number_width.update(flow, text, path, catalog):
                if text.startswith("Return "):
                    flow = None
            elif rule.clause in WIDTH_HEADERS and width_step(rule, flow, text, path, catalog):
                if text.startswith("Return "):
                    flow = None
            elif path in blocks:
                if m := EACH.fullmatch(text):
                    collection, _ = flow.fact(m[3], catalog)
                    item = re.fullmatch(r"List<([A-Za-z]+)>", collection)
                    kind = "MapEntry" if m[1].startswith("Record ") else m[1].replace(" ", "")
                    if kind == "codepoint":
                        kind = "CodePoint"
                    if not item or (kind != "element" and item[1] != kind):
                        raise ValueError(f"expected a list of {m[1]}, found {collection}")
                    if m[2] in yes.declared:
                        raise ValueError(f"duplicate loop variable {m[2]}")
                    yes.declared[m[2]] = "Value|Empty" if item[1] == "SetCell" else item[1]
                    block(path, yes)
                elif m := WHILE_INDEX.fullmatch(text):
                    if (yes.declared.get(m[1]) != "Index" or m[2] not in yes.lengths
                            or yes.declared[m[2]] not in ("Index", "Length")):
                        raise ValueError("expected a list index and list length")
                    yes.bounds[m[1]] = frozenset((yes.lengths[m[2]],))
                    block(path, yes)
                elif m := INDICES.fullmatch(text):
                    if m[1] in yes.declared or any(n not in yes.lengths for n in m.groups()[1:]):
                        raise ValueError("expected a fresh index bounded by two String lengths")
                    yes.declared[m[1]] = "Index"
                    yes.bounds[m[1]] = frozenset(yes.lengths[n] for n in m.groups()[1:])
                    block(path, yes)
                elif rule.clause == BITWISE_LOOP and (m := bitwise_model.UNTIL.fullmatch(text)):
                    if any(flow.declared.get(arg) != "MathInteger" for arg in m.groups()):
                        raise ValueError("expected integer inputs to the bit loop")
                    # The condition is the exit test. Only the loop-local
                    # digits are discarded when control reaches the sign bit.
                    after = block(path, flow.copy())
                    if after is None or any(after.declared.get(k) != v for k, v in flow.declared.items()):
                        raise ValueError("bit loop failed to preserve the types of its inputs")
                elif text == "Repeat,":
                    block(path, yes)
                    flow = None
                elif text.endswith(", then") or text == "Else,":
                    branch = block(path, yes)
                    if branch is not None:
                        alternatives.append(branch)
                    if text == "Else,":
                        flow = join(alternatives)
                        alternatives = []
                    else:
                        flow.assume(condition, False, path, catalog)
                else:
                    raise ValueError(f"unsupported block {text!r}")
            elif m := re.fullmatch(rf"If .+, let ({VAR}) be (.+)\.", text):
                yes.assign(m[1], m[2], catalog, path, new=True)
                alternatives.append(yes)
                flow.assume(condition, False, path, catalog)
            elif m := re.fullmatch(rf"Else, let ({VAR}) be (.+)\.", text):
                if len(alternatives) != 1 or m[1] not in alternatives[0].declared:
                    raise ValueError(f"missing binding for {m[1]} on the first branch")
                if m[2] == "a new empty List":
                    ty = alternatives[0].declared[m[1]]
                    if m[1] in flow.declared or not ty.startswith("List<") or "|" in ty:
                        raise ValueError("expected a fresh list binding")
                    flow.declared[m[1]] = ty
                else:
                    flow.assign(m[1], m[2], catalog, path, new=True)
                flow = join([*alternatives, flow])
                alternatives = []
            elif m := re.fullmatch(rf"If .+, set ({LOCATION}) to (.+)\.", text):
                yes.assign(m[1], m[2], catalog, path, new=False)
                flow.assume(condition, False, path, catalog)
                flow = join([yes, flow])
            elif m := REQUIRE_SLOT.fullmatch(text):
                flow.assume(m[1] + " is an Object", True, path, catalog)
                flow.facts[m[1] + ".[[" + m[2] + "]]"] = DATA_SLOTS[m[2]], frozenset((path,))
            elif m := re.fullmatch(rf"Append ({LOCATION}) to ({LOCATION})\.", text):
                target, _ = flow.fact(m[2], catalog)
                actual, _ = flow.fact(m[1], catalog)
                need = {"List<MapEntry>": "MapEntry", "List<SetCell>": "Value",
                        "List<PrivateElement>": "PrivateElement", "List<Key>": "Key",
                        "List<CodePoint>": "CodePoint"}.get(target)
                if not need or not members(actual) <= members(need):
                    raise ValueError(f"cannot append {actual} to {target}")
            elif m := re.fullmatch(rf"Return 𝔽\(({VAR})\)\.", text):
                if flow.fact(m[1], catalog)[0] != "Index":
                    raise ValueError("expected a non-negative count")
                flow = None
            elif m := re.fullmatch(rf"Let ({VAR}) be (.+)\.", text):
                if rule.clause == PROXY_KEYS and m[2] == "a new empty List":
                    # The reader binds fresh lists, and each Append
                    # below must type-check against this element type.
                    flow.declared[m[1]] = "List<Key>"
                    continue
                if rule.clause == PROXY_KEYS and (copy := re.fullmatch(
                        rf"a List whose elements are the elements of ({VAR})", m[2])):
                    if flow.fact(copy[1], catalog)[0] != "List<Key>":
                        raise ValueError("expected a verified key list")
                    flow.declared[m[1]] = "List<Key>"
                    continue
                flow.assign(m[1], m[2], catalog, path, new=True)
                # ValidateNonRevokedProxy implies a non-null target at
                # this point. Carry the fact onto the immediate local
                # copy only. Later calls could revoke the proxy.
                if index and (target := re.fullmatch(rf"({VAR})\.\[\[ProxyTarget\]\]", m[2])):
                    checked, previous, _ = blocks[parent][index - 1]
                    if previous == f"Perform ? ValidateNonRevokedProxy({target[1]}).":
                        flow.facts[m[1]] = "Object", frozenset((checked, path))
            elif m := re.fullmatch(rf"Set ({LOCATION}) to (.+)\.", text):
                flow.assign(m[1], m[2], catalog, path, new=False)
            elif text.startswith("Return "):
                expr = text[len("Return "):-1]
                if rule.conversion and path == (rule.conversion.steps_before,):
                    m = re.fullmatch(rf'the value that ({VAR}) corresponds to in <emu-xref href="#table-tobigint"></emu-xref>', expr)
                    if not m or flow.fact(m[1], catalog)[0] != "Primitive":
                        raise ValueError("expected primitive dispatch to the BigInt conversion table")
                    cell = rule.conversion.path
                    branch = flow.copy()
                    branch.assume(f"{m[1]} is a String", True, cell, catalog)
                    if block(cell, branch) is not None:
                        raise ValueError("unterminated conversion table algorithm")
                elif rule.conversion and parent == rule.conversion.path:
                    if flow.fact(expr, catalog)[0] != "BigInt":
                        raise ValueError("expected a successful StringToBigInt result")
                elif m := re.fullmatch(rf"ℤ\(ℝ\(({VAR})\)\)", expr):
                    if f"{m[1]} is an integral Number" not in flow.facts:
                        raise ValueError("expected an integral Number before converting to BigInt")
                elif m := size.REAL.fullmatch(expr):
                    if flow.fact(m[1], catalog)[0] != "SizeNumber":
                        raise ValueError("expected a non-negative integral Number")
                elif m := size.LIMIT.fullmatch(expr):
                    if flow.fact(m[1], catalog)[0] != "IntegerOrInfinity":
                        raise ValueError("expected an integer or infinity for the length cap")
                elif rule.name == "ToIndex":
                    if flow.fact(expr, catalog)[0] != "Index":
                        raise ValueError("expected a checked index")
                elif m := utf.SUBSTRING.fullmatch(expr):
                    if m[1] not in flow.bounds.get(m[2], ()):
                        raise ValueError("unbounded one-unit substring")
                elif m := utf.CODE_VALUE.fullmatch(expr):
                    if m[2] not in flow.bounds.get(m[1], ()):
                        raise ValueError("unbounded code unit")
                elif m := utf.POINT_VALUE.fullmatch(expr):
                    if flow.fact(m[1], catalog)[0] != "PointInfo":
                        raise ValueError("expected a CodePointAt record")
                elif m := utf.TRUNCATE.fullmatch(expr):
                    if flow.fact(m[1], catalog)[0] != "Number":
                        raise ValueError("expected a Number for truncation")
                flow = None
            elif text.startswith("Throw "):
                flow = None
            elif test and role == "assertion":
                flow = yes
            elif test and ", set " not in text:
                flow.assume(condition, False, path, catalog)
        return join([*alternatives, flow]) if alternatives else flow

    current = ()
    try:
        block((), Flow(initial(rule, catalog)))
    except ValueError as e:
        location = ".".join(map(str, current))
        raise ValueError(f"{rule.label} step {location}: {e}") from e
    return result
