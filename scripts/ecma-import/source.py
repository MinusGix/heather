"""Read selected clauses of the ECMA-262 source before ecmarkup renders it."""
from collections import Counter
from dataclasses import dataclass, replace
import hashlib
from html import unescape
import os
from pathlib import Path
import re
from textwrap import dedent

import descriptor_schema
import key_schema
import element_table
import syntax_families
import parameter_grammar
import bound_grammar
import constant_grammar
import expression_grammar
import identifier_grammar
import digit_schema
import sv_schema
import identifier_characters
import reserved_schema
import lexical_schema
import bound_draft
import scope_grammar
import entry_grammar
import strict_schema
import asi_schema
import early_schema
import conflict_schema
import module_error_schema
import arguments_schema
import iterator_schema
import generator_schema
import statement_schema
import builtin_schema
import closure_schema
import module_schema
import namespace_schema

REVISION = "0248456c758431e4bb8e5d26333ff1865123c9cd"  # tc39/ecma262, es2026
SPEC_SHA256 = "ce7bc30174061fd8d212270b81cf6511661180c1e174f6911d10ced0581527b0"
SNAPSHOT_SHA256 = "efb64ba93d76e705942269e116e3304892df0eb1f41b92798afafd5c4b4b8b6c"
ROOT = Path(__file__).resolve().parents[2]
TARGET = Path(os.environ.get("CARGO_TARGET_DIR", ROOT / "target")).resolve()
DIRECTORY = ROOT / "examples/javascript"
SNAPSHOT = DIRECTORY / "spec.html"
OUTPUT = DIRECTORY / "algorithms.hthr"
TRAVERSAL = DIRECTORY / "traversal.hthr"
ORDINARY = DIRECTORY / "ordinary.hthr"
REFERENCES = DIRECTORY / "references.hthr"
BINDINGS = DIRECTORY / "bindings.hthr"
BINDING_ACCESS = DIRECTORY / "binding_access.hthr"
DECLARATIVE = DIRECTORY / "declarative.hthr"
MODULE_BINDINGS = DIRECTORY / "module_bindings.hthr"
MODULE_REQUESTS = DIRECTORY / "module_requests.hthr"
MODULE_RESOLUTION = DIRECTORY / "module_resolution.hthr"
MODULE_NAMES = DIRECTORY / "module_names.hthr"
MODULE_OBJECT = DIRECTORY / "module_object.hthr"
MODULE_ACCESS = DIRECTORY / "module_access.hthr"
MODULE_PARSE = DIRECTORY / "module_parse.hthr"
BLOCK_CODE = DIRECTORY / "block_instantiation.hthr"
BLOCK_INIT = "sec-blockdeclarationinstantiation"
SUPER_ACCESS = DIRECTORY / "super_access.hthr"
CONVERSIONS = DIRECTORY / "conversions.hthr"
PRIVATE_ELEMENTS = DIRECTORY / "private_elements.hthr"
PRIVATE_LOOKUP = DIRECTORY / "private_lookup.hthr"
PROPERTY_ACCESS = DIRECTORY / "property_access.hthr"
INSTANCES = DIRECTORY / "instances.hthr"
EXTENSIBILITY = DIRECTORY / "extensibility.hthr"
NUMBER_OPERATIONS = DIRECTORY / "numbers.hthr"
LOOSE_OPERATIONS = DIRECTORY / "loose.hthr"
LOOSE_UNFOLD = DIRECTORY / "loose_unfold.hthr"
LOOSE = "sec-islooselyequal"
ORDER = DIRECTORY / "order.hthr"
ORDER_OPERATORS = ("<", ">", "<=", ">=")
PARAMETER = re.compile(r"_[A-Za-z][A-Za-z0-9]*_")

# Headers include the argument and return contracts. In an Evaluation clause
# a grammar production, not its ordinal in the document, identifies a rule.
PRIVATE_OBJECT = "_O_: an Object, _P_: a Private Name, "
UNUSED = "): either a normal completion containing ~unused~ or a throw completion"
PRIVATE_HEADERS = {
    "sec-privateelementfind": f"PrivateElementFind ( {PRIVATE_OBJECT}): a PrivateElement or ~empty~",
    "sec-privatefieldadd": f"PrivateFieldAdd ( {PRIVATE_OBJECT}_value_: an ECMAScript language value, {UNUSED}",
    "sec-privatemethodoraccessoradd": f"PrivateMethodOrAccessorAdd ( _O_: an Object, _method_: a PrivateElement, {UNUSED}",
    "sec-privateget": (f"PrivateGet ( {PRIVATE_OBJECT}): either a normal completion containing "
                       "an ECMAScript language value or a throw completion"),
    "sec-privateset": f"PrivateSet ( {PRIVATE_OBJECT}_value_: an ECMAScript language value, {UNUSED}",
}
NUMBER = "( _x_: a Number, _y_: a Number, ): a Boolean"
VALUES = "( _x_: an ECMAScript language value, _y_: an ECMAScript language value, ): a Boolean"
PROPERTY = "_O_: an Object, _P_: a property key, "
ASSIGNED = "_V_: an ECMAScript language value, "
RECEIVER = "_Receiver_: an ECMAScript language value, "
MAY_THROW = "): either a normal completion containing a Boolean or a throw completion"
INITIALIZE = "sec-initializeinstanceelements"
CLASS_HEADERS = {
    "sec-createdatapropertyorthrow": f"CreateDataPropertyOrThrow ( {PROPERTY}{ASSIGNED}{UNUSED}",
    "sec-definefield": f"DefineField ( _receiver_: an Object, _fieldRecord_: a ClassFieldDefinition Record, {UNUSED}",
    INITIALIZE: ("InitializeInstanceElements ( _O_: an Object, _constructor_: an ECMAScript function object "
                 f"or a built-in function object, {UNUSED}"),
}
OBJECT_HEADERS = {
    "sec-ordinaryhasproperty": f"OrdinaryHasProperty ( {PROPERTY}{MAY_THROW}",
    "sec-createdataproperty": f"CreateDataProperty ( {PROPERTY}{ASSIGNED}{MAY_THROW}",
    "sec-ordinaryget": (f"OrdinaryGet ( {PROPERTY}{RECEIVER}): either a normal completion containing "
                        "an ECMAScript language value or a throw completion"),
    "sec-ordinarysetwithowndescriptor": (f"OrdinarySetWithOwnDescriptor ( {PROPERTY}{ASSIGNED}{RECEIVER}"
                                        f"_ownDesc_: a Property Descriptor or *undefined*, {MAY_THROW}"),
    "sec-ordinaryset": f"OrdinarySet ( {PROPERTY}{ASSIGNED}{RECEIVER}{MAY_THROW}",
    "sec-ordinarydelete": f"OrdinaryDelete ( {PROPERTY}{MAY_THROW}",
}
REFERENCE = "( _V_: a Reference Record, ): "
TARGET_VALUE = "_V_: a Reference Record or an ECMAScript language value, "
BASE = "_baseValue_: an ECMAScript language value, "
OP_RESULT = "): either a normal completion containing "
VALUE_RESULT = OP_RESULT + "an ECMAScript language value or a throw completion"
ARGUMENT = "_argument_: an ECMAScript language value, "
KEY = "_P_: a property key, "
DATE = "sec-date.prototype-%symbol.toprimitive%"
CONVERSION_HEADERS = {
    "sec-toobject": f"ToObject ( {ARGUMENT}{OP_RESULT}an Object or a throw completion",
    "sec-getv": f"GetV ( {ASSIGNED}{KEY}{VALUE_RESULT}",
    "sec-getmethod": (f"GetMethod ( {ASSIGNED}{KEY}{OP_RESULT}either a function object or *undefined*, "
                      "or a throw completion"),
    "sec-call": (f"Call ( _F_: an ECMAScript language value, {ASSIGNED}"
                 f"optional _argumentsList_: a List of ECMAScript language values, {VALUE_RESULT}"),
    "sec-ordinarytoprimitive": f"OrdinaryToPrimitive ( _O_: an Object, _hint_: ~string~ or ~number~, {VALUE_RESULT}",
    "sec-toprimitive": ("ToPrimitive ( _input_: an ECMAScript language value, "
                        f"optional _preferredType_: ~string~ or ~number~, {VALUE_RESULT}"),
    "sec-tostring": f"ToString ( {ARGUMENT}{OP_RESULT}a String or a throw completion",
    "sec-topropertykey": f"ToPropertyKey ( {ARGUMENT}{OP_RESULT}a property key or a throw completion",
    DATE: "Date.prototype [ %Symbol.toPrimitive% ] ( _hint_ )",
}
# Keep nested selections in the source excerpt exactly once. A parent
# owns its own algorithms, never those belonging to a subclause.
ORDINARY_EXT = "sec-ordinary-object-internal-methods-and-internal-slots-isextensible"
PROXY_EXT = "sec-proxy-object-internal-methods-and-internal-slots-isextensible"
REFLECT = DIRECTORY / "reflect.hthr"
REFLECT_DELETE = "sec-reflect.deleteproperty"
REFLECT_HAS = "sec-reflect.has"
REFLECT_GET = "sec-reflect.get"
REFLECT_SET = "sec-reflect.set"
REFLECT_METHODS = {
    REFLECT_DELETE: "Reflect.deleteProperty ( _target_, _propertyKey_ )",
    REFLECT_HAS: "Reflect.has ( _target_, _propertyKey_ )",
    REFLECT_GET: "Reflect.get ( _target_, _propertyKey_ [ , _receiver_ ] )",
    REFLECT_SET: "Reflect.set ( _target_, _propertyKey_, _V_ [ , _receiver_ ] )",
}
CANONICAL = "sec-canonicalnumericindexstring"
CANONICAL_SOURCE = DIRECTORY / "canonical.hthr"
TYPED_METHODS = DIRECTORY / "typed_methods.hthr"
DESC_ACCESS = "sec-isaccessordescriptor"
DESC_DATA = "sec-isdatadescriptor"
DESC_GENERIC = "sec-isgenericdescriptor"
DESC_COMPLETE = "sec-completepropertydescriptor"
DESCRIPTOR_CLASS = {
    DESC_ACCESS: "IsAccessorDescriptor",
    DESC_DATA: "IsDataDescriptor",
    DESC_GENERIC: "IsGenericDescriptor",
}
DESCRIPTOR_RULES = {
    **{k: f"{name} ( _Desc_: a Property Descriptor, ): a Boolean" for k, name in DESCRIPTOR_CLASS.items()},
    DESC_COMPLETE: "CompletePropertyDescriptor ( _Desc_: a Property Descriptor, ): ~unused~",
}
DESCRIPTOR_SOURCE = DIRECTORY / "descriptor_kind.hthr"
VALIDATE_DESC = "sec-validateandapplypropertydescriptor"
COMPATIBLE_DESC = "sec-iscompatiblepropertydescriptor"
DEFINE_ORDINARY = "sec-ordinarydefineownproperty"
DEFINE_RULES = {
    VALIDATE_DESC: ("ValidateAndApplyPropertyDescriptor ( _O_: an Object or *undefined*, "
                    "_P_: a property key, _extensible_: a Boolean, _Desc_: a Property Descriptor, "
                    "_current_: a Property Descriptor or *undefined*, ): a Boolean"),
    COMPATIBLE_DESC: ("IsCompatiblePropertyDescriptor ( _Extensible_: a Boolean, _Desc_: a Property Descriptor, "
                      "_Current_: a Property Descriptor or *undefined*, ): a Boolean"),
    DEFINE_ORDINARY: f"OrdinaryDefineOwnProperty ( {PROPERTY}_Desc_: a Property Descriptor, {MAY_THROW}",
}
DEFINE_SOURCE = DIRECTORY / "define_property.hthr"
PUBLIC_DEFINE = DIRECTORY / "public_define.hthr"
TO_DESCRIPTOR = "sec-topropertydescriptor"
DEFINE_THROW = "sec-definepropertyorthrow"
NON_ENUMERABLE = "sec-createnonenumerabledatapropertyorthrow"
DEFINE_REFLECT = "sec-reflect.defineproperty"
DEFINE_OBJECT = "sec-object.defineproperty"
WRITE_ENTRY = {
    TO_DESCRIPTOR: ("ToPropertyDescriptor ( _Obj_: an ECMAScript language value, ): "
                    "either a normal completion containing a Property Descriptor or a throw completion"),
    DEFINE_THROW: f"DefinePropertyOrThrow ( {PROPERTY}_desc_: a Property Descriptor, {UNUSED}",
    NON_ENUMERABLE: f"CreateNonEnumerableDataPropertyOrThrow ( {PROPERTY}{ASSIGNED}): ~unused~",
    DEFINE_REFLECT: "Reflect.defineProperty ( _target_, _propertyKey_, _attributes_ )",
    DEFINE_OBJECT: "Object.defineProperty ( _O_, _P_, _Attributes_ )",
}
DESCRIPTORS = DESCRIPTOR_RULES | DEFINE_RULES
PUBLIC_LOOKUP = DIRECTORY / "public_lookup.hthr"
FROM_DESCRIPTOR = "sec-frompropertydescriptor"
LOOKUP_REFLECT = "sec-reflect.getownpropertydescriptor"
LOOKUP_OBJECT = "sec-object.getownpropertydescriptor"
HAS_OWN = "sec-hasownproperty"
OBJECT_HAS_OWN = "sec-object.hasown"
PROTO_HAS_OWN = "sec-object.prototype.hasownproperty"
IS_ENUMERABLE = "sec-object.prototype.propertyisenumerable"
OWN_TESTS = {
    HAS_OWN: f"HasOwnProperty ( {PROPERTY}): either a normal completion containing a Boolean or a throw completion",
    OBJECT_HAS_OWN: "Object.hasOwn ( _O_, _P_ )",
    PROTO_HAS_OWN: "Object.prototype.hasOwnProperty ( _V_ )",
    IS_ENUMERABLE: "Object.prototype.propertyIsEnumerable ( _V_ )",
}
LOOKUP_ENTRY = {
    **OWN_TESTS,
    FROM_DESCRIPTOR: ("FromPropertyDescriptor ( _Desc_: a Property Descriptor or *undefined*, ): "
                      "an Object or *undefined*"),
    LOOKUP_REFLECT: "Reflect.getOwnPropertyDescriptor ( _target_, _propertyKey_ )",
    LOOKUP_OBJECT: "Object.getOwnPropertyDescriptor ( _O_, _P_ )",
}
BATCH = DIRECTORY / "define_properties.hthr"
ALL_DESCRIPTORS = DIRECTORY / "all_descriptors.hthr"
GET_DESCRIPTORS = "sec-object.getownpropertydescriptors"
COLLECT_DESCRIPTORS = "sec-objectdefineproperties"
DEFINE_PROPERTIES = "sec-object.defineproperties"
OBJECT_CREATE = "sec-object.create"
BATCH_ENTRY = {
    COLLECT_DESCRIPTORS: ("ObjectDefineProperties ( _O_: an Object, _Properties_: an ECMAScript language value, ): "
                          "either a normal completion containing an Object or a throw completion"),
    DEFINE_PROPERTIES: "Object.defineProperties ( _O_, _Properties_ )",
    OBJECT_CREATE: "Object.create ( _O_, _Properties_ )",
    GET_DESCRIPTORS: "Object.getOwnPropertyDescriptors ( _O_ )",
}
KEY_ORDER = DIRECTORY / "property_keys.hthr"
LIST_KEYS = "sec-ordinary-object-internal-methods-and-internal-slots-ownpropertykeys"
SORT_KEYS = "sec-ordinaryownpropertykeys"
KEY_HEADERS = {
    SORT_KEYS: "OrdinaryOwnPropertyKeys ( _O_: an Object, ): a List of property keys",
    LIST_KEYS: "[[OwnPropertyKeys]] ( ): a normal completion containing a List of property keys",
}
ARRAY_DEFINE = "sec-array-exotic-objects-defineownproperty-p-desc"
ARRAY_SET_LENGTH = "sec-arraysetlength"
ARRAY_CREATE = "sec-arraycreate"
ARRAY_METHODS = {
    ARRAY_SET_LENGTH: f"ArraySetLength ( _A_: an Array, _Desc_: a Property Descriptor, {MAY_THROW}",
    ARRAY_DEFINE: f"[[DefineOwnProperty]] ( {KEY}_Desc_: a Property Descriptor, {MAY_THROW}",
    ARRAY_CREATE: ("ArrayCreate ( _length_: a non-negative integer, optional _proto_: an Object, ): "
                   "either a normal completion containing an Array exotic object or a throw completion"),
}
ARRAY_OPERATIONS = DIRECTORY / "array_operations.hthr"
ARRAY_FROM_LIST = "sec-createarrayfromlist"
GET_KEYS = "sec-getownpropertykeys"
OWN_NAMES = "sec-object.getownpropertynames"
OWN_SYMBOLS = "sec-object.getownpropertysymbols"
REFLECT_KEYS = "sec-reflect.ownkeys"
PUBLIC_KEYS = {
    ARRAY_FROM_LIST: "CreateArrayFromList ( _elements_: a List of ECMAScript language values, ): an Array",
    GET_KEYS: ("GetOwnPropertyKeys ( _O_: an ECMAScript language value, _type_: ~string~ or ~symbol~, ): "
               "either a normal completion containing a List of property keys or a throw completion"),
    OWN_NAMES: "Object.getOwnPropertyNames ( _O_ )",
    OWN_SYMBOLS: "Object.getOwnPropertySymbols ( _O_ )",
    REFLECT_KEYS: "Reflect.ownKeys ( _target_ )",
}
KEY_ARRAYS = DIRECTORY / "key_arrays.hthr"
SET_LENGTH = "sec-setfunctionlength"
SET_NAME = "sec-setfunctionname"
FUNCTION_LABELS = {
    SET_LENGTH: "SetFunctionLength ( _F_: a function object, _length_: a non-negative integer or +&infin;, ): ~unused~",
    SET_NAME: ("SetFunctionName ( _F_: a function object, _name_: a property key or Private Name, "
               "optional _prefix_: a String, ): ~unused~"),
}
FUNCTION_PROPERTIES = DIRECTORY / "function_properties.hthr"
ENUMERABLE = "sec-enumerableownproperties"
OBJECT_KEYS = "sec-object.keys"
OBJECT_VALUES = "sec-object.values"
OBJECT_ENTRIES = "sec-object.entries"
ENUMERABLE_OPS = {
    ENUMERABLE: ("EnumerableOwnProperties ( _O_: an Object, _kind_: ~key~, ~value~, or ~key+value~, ): "
                 "either a normal completion containing a List of ECMAScript language values or a throw completion"),
    OBJECT_KEYS: "Object.keys ( _O_ )",
    OBJECT_VALUES: "Object.values ( _O_ )",
    OBJECT_ENTRIES: "Object.entries ( _O_ )",
}
ENUMERATION = DIRECTORY / "enumeration.hthr"
PROXY_KEYS = "sec-proxy-object-internal-methods-and-internal-slots-ownpropertykeys"
PROXY_OWN = DIRECTORY / "proxy_keys.hthr"
PROXY_GET = "sec-proxy-object-internal-methods-and-internal-slots-getownproperty-p"
PROXY_LOOKUP = DIRECTORY / "proxy_lookup.hthr"
PROPERTY_RULES = DESCRIPTORS | WRITE_ENTRY | LOOKUP_ENTRY | BATCH_ENTRY | KEY_HEADERS | ARRAY_METHODS | PUBLIC_KEYS | ENUMERABLE_OPS | {
    PROXY_GET: (f"[[GetOwnProperty]] ( {KEY}): either a normal completion containing "
                "either a Property Descriptor or *undefined*, or a throw completion"),
    PROXY_KEYS: "[[OwnPropertyKeys]] ( ): either a normal completion containing a List of property keys or a throw completion",
}
ORDINARY_OWN = "sec-ordinarygetownproperty"
OWN_LOOKUP = DIRECTORY / "own_lookup.hthr"
TYPED_OWN = DIRECTORY / "typed_own.hthr"
INDEX_OWN = "sec-typedarray-getownproperty"
INDEX_DEFINE = "sec-typedarray-defineownproperty"
INDEX_DELETE = "sec-typedarray-delete"
INDEX_HAS = "sec-typedarray-hasproperty"
INDEX_GET = "sec-typedarray-get"
INDEX_SET = "sec-typedarray-set"
INDEX_METHODS = {
    INDEX_OWN: (f"[[GetOwnProperty]] ( {KEY}): a normal completion containing "
                "either a Property Descriptor or *undefined*"),
    INDEX_DEFINE: f"[[DefineOwnProperty]] ( {KEY}_Desc_: a Property Descriptor, {MAY_THROW}",
    INDEX_DELETE: f"[[Delete]] ( {KEY}): a normal completion containing a Boolean",
    INDEX_HAS: f"[[HasProperty]] ( {KEY}{MAY_THROW}",
    INDEX_GET: f"[[Get]] ( {KEY}{RECEIVER}{VALUE_RESULT}",
    INDEX_SET: f"[[Set]] ( {KEY}{ASSIGNED}{RECEIVER}{MAY_THROW}",
}
INDEX_KEYS = {
    ORDINARY_OWN: f"OrdinaryGetOwnProperty ( {PROPERTY}): a Property Descriptor or *undefined*",
    CANONICAL: "CanonicalNumericIndexString ( _argument_: a String, ): a Number or *undefined*",
    **INDEX_METHODS,
}
INTERNAL_RECEIVERS = {**namespace_schema.RECEIVERS, ORDINARY_EXT: "an ordinary object", PROXY_EXT: "a Proxy exotic object",
                      PROXY_KEYS: "a Proxy exotic object", PROXY_GET: "a Proxy exotic object",
                      LIST_KEYS: "an ordinary object", ARRAY_DEFINE: "an Array exotic object",
                      **dict.fromkeys(INDEX_METHODS, "a TypedArray"),
                      **dict.fromkeys(arguments_schema.INTERNAL, "an arguments exotic object")}
EXT_HEADERS = {
    "sec-isextensible-o": f"IsExtensible ( _O_: an Object, {MAY_THROW}",
    "sec-ordinaryisextensible": "OrdinaryIsExtensible ( _O_: an Object, ): a Boolean",
    ORDINARY_EXT: "[[IsExtensible]] ( ): a normal completion containing a Boolean",
    "sec-validatenonrevokedproxy": f"ValidateNonRevokedProxy ( _proxy_: a Proxy exotic object, {UNUSED}",
    PROXY_EXT: f"[[IsExtensible]] ( {MAY_THROW}",
    "sec-object.isextensible": "Object.isExtensible ( _O_ )",
    "sec-reflect.isextensible": "Reflect.isExtensible ( _target_ )",
}
NUMBER_HEADERS = {
    "sec-stringtonumber": "StringToNumber ( _str_: a String, ): a Number",
    "sec-stringtobigint": "StringToBigInt ( _str_: a String, ): a BigInt or *undefined*",
    "sec-tonumber": f"ToNumber ( {ARGUMENT}{OP_RESULT}a Number or a throw completion",
}
# Getters have no parameter list. The two getOrInsert methods first
# appear in this release. Keep their absence explicit in edition review.
COLLECTIONS = DIRECTORY / "keyed.hthr"
UPSERT = {
    "sec-map.prototype.getorinsert": "Map.prototype.getOrInsert ( _key_, _value_ )",
    "sec-map.prototype.getorinsertcomputed": "Map.prototype.getOrInsertComputed ( _key_, _callback_ )",
}
ENCODING = DIRECTORY / "encoding.hthr"
CODE_POINTS = DIRECTORY / "code_points.hthr"
WELL_FORMED = DIRECTORY / "well_formed.hthr"
POINT_INFO = ("a Record with fields [[CodePoint]] (a code point), [[CodeUnitCount]] (a positive integer), "
              "and [[IsUnpairedSurrogate]] (a Boolean)")
UTF16_HEADERS = {
    "sec-utf16encodecodepoint": "Static Semantics: UTF16EncodeCodePoint ( _cp_: a Unicode code point, ): a String",
    "sec-codepointstostring": "Static Semantics: CodePointsToString ( _text_: a sequence of Unicode code points, ): a String",
    "sec-utf16decodesurrogatepair": "Static Semantics: UTF16SurrogatePairToCodePoint ( _lead_: a code unit, _trail_: a code unit, ): a code point",
}
POINT_HEADERS = {
    "sec-codepointat": "Static Semantics: CodePointAt ( _string_: a String, _position_: a non-negative integer, ): " + POINT_INFO,
    "sec-stringtocodepoints": "Static Semantics: StringToCodePoints ( _string_: a String, ): a List of code points",
    "sec-isstringwellformedunicode": "Static Semantics: IsStringWellFormedUnicode ( _string_: a String, ): a Boolean",
}
STRING_BUILTINS = {
    "sec-string.prototype.iswellformed": "String.prototype.isWellFormed ( )",
    "sec-string.prototype.towellformed": "String.prototype.toWellFormed ( )",
}
STRING_HEADERS = {
    "sec-requireobjectcoercible": "RequireObjectCoercible ( " + ARGUMENT + UNUSED,
    **STRING_BUILTINS,
}
UNICODE_HEADERS = {**UTF16_HEADERS, **POINT_HEADERS, **STRING_HEADERS}
POSITION = DIRECTORY / "position.hthr"
STRING_ACCESS = DIRECTORY / "string_access.hthr"
TO_INTEGER = "sec-tointegerorinfinity"
INTEGER_RANGE = "either an integer, +&infin;, or -&infin;"
POSITION_RESULT = f"{OP_RESULT}{INTEGER_RANGE}, or a throw completion"
INDEX_BUILTINS = {
    "sec-string.prototype.at": "String.prototype.at ( _index_ )",
    **{f"sec-string.prototype.{name.lower()}": f"String.prototype.{name} ( _pos_ )"
       for name in ("charAt", "charCodeAt", "codePointAt")},
}
INDEX_HEADERS = {TO_INTEGER: f"ToIntegerOrInfinity ( {ARGUMENT}{POSITION_RESULT}", **INDEX_BUILTINS}
ARRAY_LIKE = DIRECTORY / "array_like.hthr"
LIST_FROM_ARRAY = "sec-createlistfromarraylike"
LIST_HEADER = ("CreateListFromArrayLike ( _obj_: an ECMAScript language value, "
               f"optional _validElementTypes_: ~all~ or ~property-key~, {OP_RESULT}"
               "a List of ECMAScript language values or a throw completion")
LENGTHS = DIRECTORY / "lengths.hthr"
TO_LENGTH = "sec-tolength"
TO_INDEX = "sec-toindex"
ARRAY_LENGTH = "sec-lengthofarraylike"
ARRAY_AT = "sec-array.prototype.at"
SIZE_RESULT = OP_RESULT + "a non-negative integer or a throw completion"
SIZE_NUMBER = "a non-negative integral Number"
SIZE_HEADERS = {
    TO_LENGTH: f"ToLength ( {ARGUMENT}{OP_RESULT}{SIZE_NUMBER} or a throw completion",
    TO_INDEX: f"ToIndex ( _value_: an ECMAScript language value, {SIZE_RESULT}",
    ARRAY_LENGTH: f"LengthOfArrayLike ( _obj_: an Object, {SIZE_RESULT}",
    ARRAY_AT: "Array.prototype.at ( _index_ )",
}
BIGINT_CONVERSIONS = DIRECTORY / "bigint_conversions.hthr"
BIGINT = "sec-bigint-constructor-number-value"
TO_BIGINT = "sec-tobigint"
NUMBER_BIGINT = "sec-numbertobigint"
BIGINT_RESULT = OP_RESULT + "a BigInt or a throw completion"
BIGINT_HEADERS = {
    TO_BIGINT: f"ToBigInt ( {ARGUMENT}{BIGINT_RESULT}",
    NUMBER_BIGINT: f"NumberToBigInt ( _number_: a Number, {BIGINT_RESULT}",
    BIGINT: "BigInt ( _value_ )",
}
BIGINT_TEXT = DIRECTORY / "bigint_text.hthr"
FORMAT = "sec-numeric-types-bigint-tostring"
FORMAT_METHOD = "sec-bigint.prototype.tostring"
FORMAT_HEADERS = {
    FORMAT: ("BigInt::toString ( _x_: a BigInt, _radix_: an integer in the inclusive interval from 2 to 36, "
             "): a String"),
    FORMAT_METHOD: "BigInt.prototype.toString ( [ _radix_ ] )",
}
ALPHABET = "0123456789abcdefghijklmnopqrstuvwxyz"
TYPED_ARRAY = DIRECTORY / "typed_array.hthr"
ELEMENT = "a TypedArray element type"
ELEMENT_PREDICATES = {
    "sec-" + name.lower(): f"{name} ( _type_: {ELEMENT}, ): a Boolean"
    for name in ("IsUnsignedElementType", "IsUnclampedIntegerElementType", "IsBigIntElementType")
}
NO_TEAR = "sec-isnotearconfiguration"
ELEMENT_LOOKUPS = {
    "sec-typedarrayelementtype": f"TypedArrayElementType ( _O_: a TypedArray, ): {ELEMENT}",
    "sec-typedarrayelementsize": "TypedArrayElementSize ( _O_: a TypedArray, ): a non-negative integer",
}
ELEMENT_HEADERS = {
    **ELEMENT_LOOKUPS,
    **ELEMENT_PREDICATES,
    NO_TEAR: f"IsNoTearConfiguration ( _type_: {ELEMENT}, _order_: ~seq-cst~, ~unordered~, or ~init~, ): a Boolean",
}
RAW_BYTES = DIRECTORY / "raw_bytes.hthr"
RAW_READ = "sec-rawbytestonumeric"
RAW_WRITE = "sec-numerictorawbytes"
BYTE_LIST = "a List of byte values"
NUMERIC_VALUE = "a Number or a BigInt"
RAW_HEADERS = {
    RAW_READ: (f"RawBytesToNumeric ( _type_: {ELEMENT}, _rawBytes_: {BYTE_LIST}, "
               f"_isLittleEndian_: a Boolean, ): {NUMERIC_VALUE}"),
    RAW_WRITE: (f"NumericToRawBytes ( _type_: {ELEMENT}, _value_: {NUMERIC_VALUE}, "
                f"_isLittleEndian_: a Boolean, ): {BYTE_LIST}"),
}
BUFFER = DIRECTORY / "array_buffer.hthr"
SIGNIFIER = "sec-agentsignifier"
DETACHED = "sec-isdetachedbuffer"
FIXED_BUFFER = "sec-isfixedlengtharraybuffer"
SHARED_BUFFER = "sec-issharedarraybuffer"
GROWABLE = "sec-isgrowablesharedarraybuffer"
SHARED_READ = "sec-getrawbytesfromsharedblock"
BUFFER_LENGTH = "sec-arraybufferbytelength"
BUFFER_GET = "sec-getvaluefrombuffer"
BUFFER_SET = "sec-setvalueinbuffer"
ANY_BUFFER = "an ArrayBuffer or a SharedArrayBuffer"
BUFFER_ARG = "_arrayBuffer_: an ArrayBuffer or SharedArrayBuffer, "
ACCESS = f"_byteIndex_: a non-negative integer, _type_: {ELEMENT}, "
READ_ORDER = "_order_: ~seq-cst~ or ~unordered~, "
WRITE_ORDER = "_order_: ~seq-cst~, ~unordered~, or ~init~, "
OPTIONAL_ENDIAN = "optional _isLittleEndian_: a Boolean, "
BUFFER_HEADERS = {
    SIGNIFIER: "AgentSignifier ( ): an agent signifier",
    DETACHED: f"IsDetachedBuffer ( _arrayBuffer_: {ANY_BUFFER}, ): a Boolean",
    FIXED_BUFFER: f"IsFixedLengthArrayBuffer ( _arrayBuffer_: {ANY_BUFFER}, ): a Boolean",
    SHARED_BUFFER: f"IsSharedArrayBuffer ( _obj_: {ANY_BUFFER}, ): a Boolean",
    GROWABLE: f"IsGrowableSharedArrayBuffer ( _obj_: {ANY_BUFFER}, ): a Boolean",
    SHARED_READ: (f"GetRawBytesFromSharedBlock ( _block_: a Shared Data Block, {ACCESS}"
                  f"_isTypedArray_: a Boolean, {READ_ORDER}): {BYTE_LIST}"),
    BUFFER_LENGTH: f"ArrayBufferByteLength ( {BUFFER_ARG}{READ_ORDER}): a non-negative integer",
    BUFFER_GET: (f"GetValueFromBuffer ( {BUFFER_ARG}{ACCESS}_isTypedArray_: a Boolean, {READ_ORDER}"
                 f"{OPTIONAL_ENDIAN}): {NUMERIC_VALUE}"),
    BUFFER_SET: (f"SetValueInBuffer ( {BUFFER_ARG}{ACCESS}_value_: {NUMERIC_VALUE}, _isTypedArray_: a Boolean, "
                 f"{WRITE_ORDER}{OPTIONAL_ENDIAN}): ~unused~"),
}
VIEW_WITNESS = DIRECTORY / "view_witness.hthr"
VIEW_GETTERS = DIRECTORY / "view_getters.hthr"
VIEW_RECORD = "sec-makedataviewwithbufferwitnessrecord"
VIEW_OUT = "sec-isviewoutofbounds"
VIEW_LENGTH = "sec-getviewbytelength"
VIEW_BUFFER = "sec-get-dataview.prototype.buffer"
VIEW_SIZE = "sec-get-dataview.prototype.bytelength"
VIEW_OFFSET = "sec-get-dataview.prototype.byteoffset"
VIEW_RECORDS = {
    VIEW_RECORD: ("MakeDataViewWithBufferWitnessRecord ( _obj_: a DataView, _order_: ~seq-cst~ or ~unordered~, "
                  "): a DataView With Buffer Witness Record"),
    VIEW_OUT: "IsViewOutOfBounds ( _viewRecord_: a DataView With Buffer Witness Record, ): a Boolean",
    VIEW_LENGTH: "GetViewByteLength ( _viewRecord_: a DataView With Buffer Witness Record, ): a non-negative integer",
}
VIEW_ACCESSORS = {
    VIEW_BUFFER: "get DataView.prototype.buffer",
    VIEW_SIZE: "get DataView.prototype.byteLength",
    VIEW_OFFSET: "get DataView.prototype.byteOffset",
}
VIEW_IO = DIRECTORY / "view_access.hthr"
VIEW_BUILTINS = DIRECTORY / "view_methods.hthr"
VIEW_READ = "sec-getviewvalue"
VIEW_WRITE = "sec-setviewvalue"
VIEW_ARGS = ("_view_: an ECMAScript language value, _requestIndex_: an ECMAScript language value, "
             f"_isLittleEndian_: an ECMAScript language value, _type_: {ELEMENT}, ")
VIEW_VALUES = {
    VIEW_READ: f"GetViewValue ( {VIEW_ARGS}{OP_RESULT}either a Number or a BigInt, or a throw completion",
    VIEW_WRITE: (f"SetViewValue ( {VIEW_ARGS}_value_: an ECMAScript language value, {OP_RESULT}"
                 "*undefined* or a throw completion"),
}
VIEW_METHODS = {}
for verb in ("get", "set"):
    for tag, kind in element_table.TAGS.items():
        if tag == "uint8clamped":
            continue
        args = "_byteOffset_" + (", _value_" if verb == "set" else "")
        if tag not in ("int8", "uint8"):
            args += " [ , _littleEndian_ ]"
        name = f"DataView.prototype.{verb}{kind}"
        VIEW_METHODS["sec-" + name.lower()] = f"{name} ( {args} )"
VIEW_HEADERS = VIEW_RECORDS | VIEW_ACCESSORS | VIEW_VALUES | VIEW_METHODS

TYPED_WITNESS = DIRECTORY / "typed_witness.hthr"
TYPED_GETTERS = DIRECTORY / "typed_getters.hthr"
TYPED_RECORD = "sec-maketypedarraywithbufferwitnessrecord"
TYPED_OUT = "sec-istypedarrayoutofbounds"
TYPED_LENGTH = "sec-typedarraylength"
TYPED_BYTES = "sec-typedarraybytelength"
ANY_VIEW_OUT = "sec-isarraybufferviewoutofbounds"
TYPED_OFFSET = "sec-get-%typedarray%.prototype.byteoffset"
TYPED_SIZE = "sec-get-%typedarray%.prototype.bytelength"
TYPED_COUNT = "sec-get-%typedarray%.prototype.length"
TYPED_BUFFER = "sec-get-%typedarray%.prototype.buffer"
LOCAL_SIZE = "sec-get-arraybuffer.prototype.bytelength"
SHARED_SIZE = "sec-get-sharedarraybuffer.prototype.bytelength"
IS_VIEW = "sec-arraybuffer.isview"
WITNESS_ARG = "( _taRecord_: a TypedArray With Buffer Witness Record, )"
TYPED_RECORDS = {
    TYPED_RECORD: ("MakeTypedArrayWithBufferWitnessRecord ( _obj_: a TypedArray, _order_: ~seq-cst~ or ~unordered~, "
                   "): a TypedArray With Buffer Witness Record"),
    TYPED_OUT: f"IsTypedArrayOutOfBounds {WITNESS_ARG}: a Boolean",
    TYPED_LENGTH: f"TypedArrayLength {WITNESS_ARG}: a non-negative integer",
    TYPED_BYTES: f"TypedArrayByteLength {WITNESS_ARG}: a non-negative integer",
}
TYPED_ACCESSORS = {
    TYPED_OFFSET: "get %TypedArray%.prototype.byteOffset",
    TYPED_SIZE: "get %TypedArray%.prototype.byteLength",
    TYPED_COUNT: "get %TypedArray%.prototype.length",
    TYPED_BUFFER: "get %TypedArray%.prototype.buffer",
    LOCAL_SIZE: "get ArrayBuffer.prototype.byteLength",
    SHARED_SIZE: "get SharedArrayBuffer.prototype.byteLength",
}
TYPED_VIEWS = TYPED_RECORDS | TYPED_ACCESSORS | {
    ANY_VIEW_OUT: "IsArrayBufferViewOutOfBounds ( _O_: a TypedArray or a DataView, ): a Boolean",
    IS_VIEW: "ArrayBuffer.isView ( _arg_ )",
}

TYPED_ELEMENTS = DIRECTORY / "typed_elements.hthr"
VALID_INDEX = "sec-isvalidintegerindex"
TYPED_GET = "sec-typedarraygetelement"
TYPED_SET = "sec-typedarraysetelement"
TYPED_ELEMENT_OPS = {
    VALID_INDEX: "IsValidIntegerIndex ( _O_: a TypedArray, _index_: a Number, ): a Boolean",
    TYPED_GET: "TypedArrayGetElement ( _O_: a TypedArray, _index_: a Number, ): a Number, a BigInt, or *undefined*",
    TYPED_SET: ("TypedArraySetElement ( _O_: a TypedArray, _index_: a Number, "
                "_value_: an ECMAScript language value, " + UNUSED),
}
TYPED_CREATION = DIRECTORY / "typed_creation.hthr"
TYPED_INIT = "sec-initializetypedarrayfromarraybuffer"
TYPED_VALIDATE = "sec-validatetypedarray"
TYPED_BOUNDS = "sec-validatetypedarraybounds"
VALIDATED = ("_order_: ~seq-cst~ or ~unordered~, " + OP_RESULT
             + "a TypedArray With Buffer Witness Record or a throw completion")
TYPED_CONSTRUCTION = {
    TYPED_INIT: ("InitializeTypedArrayFromArrayBuffer ( _O_: a TypedArray, "
                 "_buffer_: an ArrayBuffer or a SharedArrayBuffer, "
                 "_byteOffset_: an ECMAScript language value, _length_: an ECMAScript language value, " + UNUSED),
    TYPED_VALIDATE: "ValidateTypedArray ( _O_: an ECMAScript language value, " + VALIDATED,
}
TYPED_HELPER = {TYPED_BOUNDS: "ValidateTypedArrayBounds ( _ta_: a TypedArray, " + VALIDATED}

BUFFER_TABLE = {k: BUFFER_HEADERS[k] for k in (SHARED_READ, BUFFER_GET, BUFFER_SET)}
ELEMENT_TABLE_USERS = ELEMENT_HEADERS | RAW_HEADERS | BUFFER_TABLE | VIEW_VALUES | VIEW_METHODS

MATH_ROUND = DIRECTORY / "math_round.hthr"
FLOAT_ROUNDING = {"sec-math.f16round": 16, "sec-math.fround": 32}
MATH_BUILTINS = {f"sec-math.{name}": f"Math.{name} ( _x_ )"
                 for name in ("floor", "ceil", "trunc", "round", "f16round", "fround")}
BYTE_CLAMP = "sec-touint8clamp"
ROUNDING_HEADERS = {
    BYTE_CLAMP: f"ToUint8Clamp ( {ARGUMENT}{OP_RESULT}an integral Number or a throw completion",
    **MATH_BUILTINS,
}
NUMBER_WIDTH = DIRECTORY / "number_width.hthr"
NUMBER_SIZES = {f"To{kind}{n}": f"to_{kind.lower()}{n}" for n in (32, 16, 8) for kind in ("Int", "Uint")}
NUMBER_WIDTH_HEADERS = {
    "sec-" + name.lower(): f"{name} ( {ARGUMENT}{OP_RESULT}an integral Number or a throw completion"
    for name in NUMBER_SIZES
}
BIGINT_WIDTH = DIRECTORY / "bigint_width.hthr"
WIDTH_HEADERS = {
    "sec-tobigint64": f"ToBigInt64 ( {ARGUMENT}{BIGINT_RESULT}",
    "sec-tobiguint64": f"ToBigUint64 ( {ARGUMENT}{BIGINT_RESULT}",
    "sec-bigint.asintn": "BigInt.asIntN ( _bits_, _bigint_ )",
    "sec-bigint.asuintn": "BigInt.asUintN ( _bits_, _bigint_ )",
}
BIGINT_ARITHMETIC = DIRECTORY / "bigint_arithmetic.hthr"
ARITHMETIC_HEADERS = {
    f"sec-numeric-types-bigint-{method}": f"BigInt::{method} ( _x_: a BigInt, {second}): a BigInt"
    for method, second in (("unaryMinus", ""), ("bitwiseNOT", ""),
                           ("multiply", "_y_: a BigInt, "), ("add", "_y_: a BigInt, "),
                           ("subtract", "_y_: a BigInt, "))
}
BIGINT_BITWISE = DIRECTORY / "bigint_bitwise.hthr"
DIGIT_HEADERS = {
    f"sec-binary{op.lower()}": f"Binary{op} ( _x_: 0 or 1, _y_: 0 or 1, ): 0 or 1"
    for op in ("And", "Or", "Xor")
}
BITWISE_LOOP = "sec-bigintbitwiseop"
BITWISE_HEADERS = {
    **DIGIT_HEADERS,
    BITWISE_LOOP: "BigIntBitwiseOp ( _op_: `&amp;`, `^`, or `|`, _x_: a BigInt, _y_: a BigInt, ): a BigInt",
    **{f"sec-numeric-types-bigint-bitwise{op}": f"BigInt::bitwise{op} ( _x_: a BigInt, _y_: a BigInt, ): a BigInt"
       for op in ("AND", "XOR", "OR")},
}
BIGINT_SHIFTS = DIRECTORY / "bigint_shifts.hthr"
SHIFT_HEADERS = {
    f"sec-numeric-types-bigint-{method}": f"BigInt::{method} ( _x_: a BigInt, _y_: a BigInt, ): a BigInt"
    for method in ("leftShift", "signedRightShift")
}
BIGINT_PARTIAL = DIRECTORY / "bigint_partial.hthr"
PARTIAL_HEADERS = {
    f"sec-numeric-types-bigint-{method}":
        f"BigInt::{method} ( _{x}_: a BigInt, _{y}_: a BigInt, {result}"
    for method, x, y, result in (("divide", "x", "y", BIGINT_RESULT),
                                 ("remainder", "n", "d", BIGINT_RESULT),
                                 ("exponentiate", "base", "exponent", BIGINT_RESULT),
                                 ("unsignedRightShift", "x", "y", "): a throw completion"))
}
CONSTRUCTORS = DIRECTORY / "constructors.hthr"
CONSTRUCTOR_HEADERS = {
    "sec-number-constructor-number-value": "Number ( _value_ )",
    "sec-boolean-constructor-boolean-value": "Boolean ( _value_ )",
}
PROMOTION = DIRECTORY / "promotion.hthr"
IS_CTOR = "sec-isconstructor"
PROMOTE = "sec-makeconstructor"
BUILTINS = DIRECTORY / "builtin_creation.hthr"
ARGUMENT_OBJECTS = DIRECTORY / "arguments_creation.hthr"
ITERATORS = DIRECTORY / "iterators.hthr"
GENERATORS = DIRECTORY / "generators.hthr"
STRING_ITERATOR = DIRECTORY / "string_iterator.hthr"
GENERATOR_START = DIRECTORY / "generator_start.hthr"
GENERATOR_BODY = DIRECTORY / "generator_body.hthr"
STATEMENTS = DIRECTORY / "statements.hthr"
STATEMENT_BLOCKS = DIRECTORY / "statement_blocks.hthr"
DECLARATION_STEPS = DIRECTORY / "declaration_steps.hthr"
GENERATOR_YIELD = DIRECTORY / "generator_yield.hthr"
GENERATOR_METHODS = DIRECTORY / "generator_methods.hthr"
ARGUMENT_METHODS = DIRECTORY / "arguments_methods.hthr"
CLOSURES = DIRECTORY / "function_creation.hthr"
CREATION = DIRECTORY / "creation.hthr"
REALMS = DIRECTORY / "realms.hthr"
CTOR_ARGS = "_constructor_: a function object, _intrinsicDefaultProto_: a String, "
CREATION_HEADERS = {
    "sec-makebasicobject": "MakeBasicObject ( _internalSlotsList_: a List of internal slot names, ): an Object",
    "sec-ordinaryobjectcreate": ("OrdinaryObjectCreate ( _proto_: an Object or *null*, "
                                  "optional _additionalInternalSlotsList_: a List of names of internal slots, ): an Object"),
    "sec-ordinarycreatefromconstructor": (f"OrdinaryCreateFromConstructor ( {CTOR_ARGS}"
                                          "optional _internalSlotsList_: a List of names of internal slots, "
                                          f"{OP_RESULT}an Object or a throw completion"),
}
REALM_HEADERS = {
    "sec-getfunctionrealm": f"GetFunctionRealm ( _obj_: a function object, {OP_RESULT}a Realm Record or a throw completion",
    "sec-getprototypefromconstructor": f"GetPrototypeFromConstructor ( {CTOR_ARGS}{OP_RESULT}an Object or a throw completion",
}
UNBOX = DIRECTORY / "unbox.hthr"
PRIMITIVES = ("Boolean", "Number", "BigInt", "String", "Symbol")
UNBOX_BUILTINS = {
    **{f"sec-{kind.lower()}.prototype.valueof": f"{kind}.prototype.valueOf ( )" for kind in PRIMITIVES},
    **{f"sec-{kind.lower()}.prototype.tostring": f"{kind}.prototype.toString ( )" for kind in ("Boolean", "String")},
    "sec-symbol.prototype-%symbol.toprimitive%": "Symbol.prototype [ %Symbol.toPrimitive% ] ( _hint_ )",
}
UNBOX_HEADERS = {
    **{f"sec-this{kind.lower()}value": f"This{kind}Value ( _value_: an ECMAScript language value, "
       f"): either a normal completion containing a {kind} or a throw completion" for kind in PRIMITIVES},
    **UNBOX_BUILTINS,
}
PREDICATES = DIRECTORY / "number_predicates.hthr"
PREDICATE_HEADERS = {f"sec-number.{name.lower()}": f"Number.{name} ( _number_ )"
                     for name in ("isFinite", "isInteger", "isNaN", "isSafeInteger")}
VISITS = DIRECTORY / "visits.hthr"
VISIT_HEADERS = {f"sec-{owner.lower()}.prototype.foreach": f"{owner}.prototype.forEach ( _callback_ [ , _thisArg_ ] )"
                 for owner in ("Map", "Set")}
COLLECTION_BUILTINS = {
    **VISIT_HEADERS,
    **{"sec-map.prototype." + op: f"Map.prototype.{op} ( _key_ )" for op in ("delete", "get", "has")},
    "sec-map.prototype.set": "Map.prototype.set ( _key_, _value_ )",
    **{"sec-set.prototype." + op: f"Set.prototype.{op} ( _value_ )" for op in ("add", "delete", "has")},
    **{f"sec-{owner.lower()}.prototype.clear": f"{owner}.prototype.clear ( )" for owner in ("Map", "Set")},
    **{f"sec-get-{owner.lower()}.prototype.size": f"get {owner}.prototype.size" for owner in ("Map", "Set")},
    **UPSERT,
}
SET_DATA = "_setData_: a List of either ECMAScript language values or ~empty~, "
COLLECTION_HEADERS = {
    "sec-requireinternalslot": "RequireInternalSlot ( _O_: an ECMAScript language value, "
                               "_internalSlot_: an internal slot name, " + UNUSED,
    "sec-setdataindex": f"SetDataIndex ( {SET_DATA}_value_: an ECMAScript language value, ): a non-negative integer or ~not-found~",
    "sec-setdatahas": f"SetDataHas ( {SET_DATA}_value_: an ECMAScript language value, ): a Boolean",
    "sec-setdatasize": f"SetDataSize ( {SET_DATA}): a non-negative integer",
    **COLLECTION_BUILTINS,
}
ORDER_HEADERS = {
    "sec-numeric-types-number-lessThan": f"Number::lessThan {NUMBER} or *undefined*",
    "sec-numeric-types-bigint-lessThan": "BigInt::lessThan ( _x_: a BigInt, _y_: a BigInt, ): a Boolean",
    "sec-tonumeric": ("ToNumeric ( _value_: an ECMAScript language value, " + OP_RESULT +
                      "either a Number or a BigInt, or a throw completion"),
    "sec-islessthan": ("IsLessThan ( _x_: an ECMAScript language value, _y_: an ECMAScript language value, "
                       "_LeftFirst_: a Boolean, " + OP_RESULT + "either a Boolean or *undefined*, or a throw completion"),
}
STRING_GRAMMAR = "sec-tonumber-applied-to-the-string-type"
INTEGER_MV = "sec-runtime-semantics-mv-for-stringintegerliteral"
CHILDREN = {
    arguments_schema.MAPPED: (builtin_schema.GET, builtin_schema.SET),
    strict_schema.PARENT: (strict_schema.IS_STRICT,),
    OWN_SYMBOLS: (GET_KEYS,),
    LIST_KEYS: (SORT_KEYS,),
    DEFINE_PROPERTIES: (COLLECT_DESCRIPTORS,),
    BIGINT: (NUMBER_BIGINT,),
    **{f"sec-{kind.lower()}.prototype.valueof": (f"sec-this{kind.lower()}value",) for kind in PRIMITIVES},
    "sec-toprimitive": ("sec-ordinarytoprimitive",),
    ORDINARY_EXT: ("sec-ordinaryisextensible",),
    "sec-tonumber": (STRING_GRAMMAR,),
    STRING_GRAMMAR: ("sec-stringtonumber", "sec-runtime-semantics-stringnumericvalue", "sec-roundmvresult"),
    "sec-stringtobigint": ("sec-stringintegerliteral-grammar", INTEGER_MV),
}
REFERENCE_HEADERS = {
    **{"sec-" + op.lower(): op + " " + REFERENCE + "a Boolean" for op in
       ("IsPropertyReference", "IsUnresolvableReference", "IsSuperReference", "IsPrivateReference")},
    "sec-getthisvalue": "GetThisValue " + REFERENCE + "an ECMAScript language value",
    "sec-hasproperty": f"HasProperty ( {PROPERTY}{MAY_THROW}",
    "sec-get-o-p": f"Get ( {PROPERTY}{OP_RESULT}an ECMAScript language value or a throw completion",
    "sec-set-o-p-v-throw": (f"Set ( {PROPERTY}{ASSIGNED}_Throw_: a Boolean, {OP_RESULT}"
                            "~unused~ or a throw completion"),
    "sec-getvalue": f"GetValue ( {TARGET_VALUE}{OP_RESULT}an ECMAScript language value or an abrupt completion",
    "sec-putvalue": (f"PutValue ( {TARGET_VALUE}_W_: an ECMAScript language value, {OP_RESULT}"
                     "~unused~ or an abrupt completion"),
    "sec-evaluate-property-access-with-expression-key": (
        f"EvaluatePropertyAccessWithExpressionKey ( {BASE}_expression_: an |Expression| Parse Node, "
        f"_strict_: a Boolean, {OP_RESULT}a Reference Record or an abrupt completion"),
    "sec-evaluate-property-access-with-identifier-key": (
        f"EvaluatePropertyAccessWithIdentifierKey ( {BASE}_identifierName_: an |IdentifierName| Parse Node, "
        "_strict_: a Boolean, ): a Reference Record"),
}
OBJECT_RECORD = "sec-object-environment-records-"
METHOD_HEADERS = {
    OBJECT_RECORD + "hasbinding-n": f"HasBinding ( _N_: a String, {MAY_THROW}",
    OBJECT_RECORD + "deletebinding-n": f"DeleteBinding ( _N_: a String, {MAY_THROW}",
    OBJECT_RECORD + "getbindingvalue-n-s": (f"GetBindingValue ( _N_: a String, _S_: a Boolean, {OP_RESULT}"
                                         "an ECMAScript language value or a throw completion"),
    OBJECT_RECORD + "setmutablebinding-n-v-s": (f"SetMutableBinding ( _N_: a String, {ASSIGNED}_S_: a Boolean, "
                                              f"{OP_RESULT}~unused~ or a throw completion"),
    OBJECT_RECORD + "initializebinding-n-v": (f"InitializeBinding ( _N_: a String, {ASSIGNED}"
                                              f"{OP_RESULT}~unused~ or a throw completion"),
}
RESOLVE_BINDING = "sec-resolvebinding"
INITIALIZE_REFERENCE = "sec-initializereferencedbinding"
ACCESS_HEADERS = {
    RESOLVE_BINDING: (
        "ResolveBinding ( _name_: a String, optional _env_: an Environment Record or *undefined*, "
        f"{OP_RESULT}a Reference Record or a throw completion"),
    INITIALIZE_REFERENCE: (
        "InitializeReferencedBinding ( _V_: a Reference Record, _W_: an ECMAScript language value, "
        f"{OP_RESULT}~unused~ or an abrupt completion"),
}
BINDING_HEADERS = {
    **METHOD_HEADERS,
    "sec-getidentifierreference": (
        "GetIdentifierReference ( _env_: an Environment Record or *null*, _name_: a String, "
        f"_strict_: a Boolean, {OP_RESULT}a Reference Record or a throw completion"),
}
DECLARATIVE_RECORD = "sec-declarative-environment-records-"
NEW_DECLARATIVE = "sec-newdeclarativeenvironment"
DECLARATIVE_METHODS = {
    DECLARATIVE_RECORD + "hasbinding-n": "HasBinding ( _N_: a String, ): a normal completion containing a Boolean",
    DECLARATIVE_RECORD + "createmutablebinding-n-d": (
        "CreateMutableBinding ( _N_: a String, _D_: a Boolean, ): a normal completion containing ~unused~"),
    DECLARATIVE_RECORD + "createimmutablebinding-n-s": (
        "CreateImmutableBinding ( _N_: a String, _S_: a Boolean, ): a normal completion containing ~unused~"),
    DECLARATIVE_RECORD + "initializebinding-n-v": (
        f"InitializeBinding ( _N_: a String, {ASSIGNED}): a normal completion containing ~unused~"),
    DECLARATIVE_RECORD + "setmutablebinding-n-v-s": METHOD_HEADERS[OBJECT_RECORD + "setmutablebinding-n-v-s"],
    DECLARATIVE_RECORD + "getbindingvalue-n-s": METHOD_HEADERS[OBJECT_RECORD + "getbindingvalue-n-s"],
    DECLARATIVE_RECORD + "deletebinding-n": (
        "DeleteBinding ( _N_: a String, ): a normal completion containing a Boolean"),
    DECLARATIVE_RECORD + "hasthisbinding": "HasThisBinding ( ): *false*",
    DECLARATIVE_RECORD + "hassuperbinding": "HasSuperBinding ( ): *false*",
    DECLARATIVE_RECORD + "withbaseobject": "WithBaseObject ( ): *undefined*",
}
DECLARATIVE_HEADERS = {
    **DECLARATIVE_METHODS,
    NEW_DECLARATIVE: ("NewDeclarativeEnvironment ( _E_: an Environment Record or *null*, "
                      "): a Declarative Environment Record"),
}
MODULE_RECORD = "sec-module-environment-records-"
MODULE_VALUE = MODULE_RECORD + "getbindingvalue-n-s"
CREATE_IMPORT = "sec-createimportbinding"
MODULE_METHODS = {
    MODULE_VALUE: METHOD_HEADERS[OBJECT_RECORD + "getbindingvalue-n-s"],
    MODULE_RECORD + "hasthisbinding": "HasThisBinding ( ): *true*",
    MODULE_RECORD + "getthisbinding": "GetThisBinding ( ): a normal completion containing *undefined*",
}
MODULE_HEADERS = {
    **MODULE_METHODS,
    CREATE_IMPORT: ("CreateImportBinding ( _envRec_: a Module Environment Record, _N_: a String, "
                    "_M_: a Module Record, _N2_: a String, ): ~unused~"),
}
FUNCTION_RECORD = "sec-function-environment-records-"
FUNCTION_METHODS = {
    FUNCTION_RECORD + "hasthisbinding": "HasThisBinding ( ): a Boolean",
    FUNCTION_RECORD + "getthisbinding": f"GetThisBinding ( {VALUE_RESULT}",
    FUNCTION_RECORD + "hassuperbinding": "HasSuperBinding ( ): a Boolean",
}
RECEIVERS = {**dict.fromkeys(METHOD_HEADERS, "an Object Environment Record"),
             **dict.fromkeys(DECLARATIVE_METHODS, "a Declarative Environment Record"),
             **dict.fromkeys(MODULE_METHODS, "a Module Environment Record"), **module_schema.RECEIVERS,
             **dict.fromkeys(FUNCTION_METHODS, "a Function Environment Record"), **INTERNAL_RECEIVERS}
THIS_HEADERS = {
    **FUNCTION_METHODS,
    "sec-getthisenvironment": "GetThisEnvironment ( ): an Environment Record",
    "sec-getsuperbase": "GetSuperBase ( _envRec_: a Function Environment Record, ): an Object, *null*, or *undefined*",
}
MAKE_SUPER = "sec-makesuperpropertyreference"
SUPER = "sec-super-keyword-runtime-semantics-evaluation"
RESOLVE = "sec-resolve-private-identifier"
MAKE_PRIVATE = "sec-makeprivatereference"
MEMBER = "sec-property-accessors-runtime-semantics-evaluation"
RELATIONAL = "sec-relational-operators-runtime-semantics-evaluation"
HEADERS = {
    "sec-numeric-types-number-equal": f"Number::equal {NUMBER}",
    "sec-numeric-types-number-sameValue": f"Number::sameValue {NUMBER}",
    "sec-numeric-types-number-sameValueZero": f"Number::sameValueZero {NUMBER}",
    "sec-numeric-types-bigint-equal": "BigInt::equal ( _x_: a BigInt, _y_: a BigInt, ): a Boolean",
    "sec-toboolean": "ToBoolean ( _argument_: an ECMAScript language value, ): a Boolean",
    "sec-iscallable": "IsCallable ( _argument_: an ECMAScript language value, ): a Boolean",
    "sec-sametype": f"SameType {VALUES}",
    "sec-samevaluenonnumber": ("SameValueNonNumber ( _x_: an ECMAScript language value, but not a Number,"
                              " _y_: an ECMAScript language value, but not a Number, ): a Boolean"),
    "sec-samevalue": f"SameValue {VALUES}",
    "sec-samevaluezero": f"SameValueZero {VALUES}",
    "sec-isstrictlyequal": f"IsStrictlyEqual {VALUES}",
    LOOSE: "IsLooselyEqual ( _x_: an ECMAScript language value, _y_: an ECMAScript language value, " + MAY_THROW,
    "sec-canonicalizekeyedcollectionkey": "CanonicalizeKeyedCollectionKey ( _key_: an ECMAScript language value, ): an ECMAScript language value",
    "sec-object.is": "Object.is ( _value1_, _value2_ )",
    **OBJECT_HEADERS,
    **PRIVATE_HEADERS,
    **CLASS_HEADERS,
    **EXT_HEADERS,
    RESOLVE: ("ResolvePrivateIdentifier ( _privateEnv_: a PrivateEnvironment Record, "
              "_identifier_: a String, ): a Private Name"),
    MAKE_PRIVATE: f"MakePrivateReference ( {BASE}_privateIdentifier_: a String, ): a Reference Record",
    **CONVERSION_HEADERS,
    **NUMBER_HEADERS,
    **ORDER_HEADERS,
    **COLLECTION_HEADERS,
    **UNICODE_HEADERS,
    **INDEX_HEADERS,
    **SIZE_HEADERS,
    LIST_FROM_ARRAY: LIST_HEADER,
    **PREDICATE_HEADERS,
    **UNBOX_HEADERS,
    **REALM_HEADERS,
    **CREATION_HEADERS,
    **closure_schema.HEADERS,
    **builtin_schema.HEADERS,
    **arguments_schema.HEADERS,
    **arguments_schema.INTERNAL,
    **iterator_schema.HEADERS,
    **generator_schema.OPERATIONS,
    **statement_schema.OPERATIONS,
    IS_CTOR: "IsConstructor ( _argument_: an ECMAScript language value, ): a Boolean",
    PROMOTE: ("MakeConstructor ( _F_: an ECMAScript function object or a built-in function object, "
              "optional _writablePrototype_: a Boolean, optional _prototype_: an Object, ): ~unused~"),
    **CONSTRUCTOR_HEADERS,
    **BIGINT_HEADERS,
    **NUMBER_WIDTH_HEADERS,
    **ROUNDING_HEADERS,
    **ELEMENT_HEADERS,
    **RAW_HEADERS,
    **BUFFER_HEADERS,
    **VIEW_HEADERS,
    **TYPED_VIEWS,
    **TYPED_CONSTRUCTION,
    **TYPED_ELEMENT_OPS,
    **INDEX_KEYS,
    **PROPERTY_RULES,
    **FUNCTION_LABELS,
    strict_schema.IS_STRICT: strict_schema.IS_HEADER,
    **REFLECT_METHODS,
    **FORMAT_HEADERS,
    **WIDTH_HEADERS,
    **ARITHMETIC_HEADERS,
    **PARTIAL_HEADERS,
    **SHIFT_HEADERS,
    **BITWISE_HEADERS,
    **REFERENCE_HEADERS,
    **BINDING_HEADERS,
    **ACCESS_HEADERS,
    **DECLARATIVE_HEADERS,
    **MODULE_HEADERS,
    module_schema.PARSE: module_schema.PARSE_HEADER,
    **module_schema.REQUESTS,
    **module_schema.METHODS,
    **namespace_schema.HEADERS,
    **namespace_schema.ACCESS,
    BLOCK_INIT: "BlockDeclarationInstantiation ( _code_: a Parse Node, _env_: a Declarative Environment Record, ): ~unused~",
    **THIS_HEADERS,
    MAKE_SUPER: ("MakeSuperPropertyReference ( _actualThis_: an ECMAScript language value, "
                 "_propertyKey_: an ECMAScript language value, _strict_: a Boolean, ): a Super Reference Record"),
}
ASSIGNMENT = "sec-assignment-operators-runtime-semantics-evaluation"
TYPEOF = "sec-typeof-operator-runtime-semantics-evaluation"
DELETE = "sec-delete-operator-runtime-semantics-evaluation"
PRODUCTIONS = {
    MEMBER: {
        f"{form}Expression : {form}Expression {suffix}": f"{form.lower()}{operator}"
        for form in ("Member", "Call")
        for suffix, operator in [("`[` Expression `]`", "[]"), ("`.` IdentifierName", "."),
                                 ("`.` PrivateIdentifier", ".#")]
    },
    RELATIONAL: {
        **{f"RelationalExpression : RelationalExpression `{op}` ShiftExpression": op for op in ORDER_OPERATORS},
        "RelationalExpression : RelationalExpression `instanceof` ShiftExpression": None,
        "RelationalExpression : RelationalExpression `in` ShiftExpression": "in",
        "RelationalExpression : PrivateIdentifier `in` ShiftExpression": "#in",
    },
    SUPER: {
        "SuperProperty : `super` `[` Expression `]`": "computed",
        "SuperProperty : `super` `.` IdentifierName": "named",
        "SuperCall : `super` Arguments": None,
    },
    DELETE: {"UnaryExpression : `delete` UnaryExpression": "delete"},
    TYPEOF: {"UnaryExpression : `typeof` UnaryExpression": "type_of"},
    "sec-void-operator-runtime-semantics-evaluation": {
        "UnaryExpression : `void` UnaryExpression": "discard",
    },
    "sec-logical-not-operator-runtime-semantics-evaluation": {
        "UnaryExpression : `!` UnaryExpression": "logical_not",
    },
    "sec-equality-operators-runtime-semantics-evaluation": {
        "EqualityExpression : EqualityExpression `==` RelationalExpression": "loose_eq",
        "EqualityExpression : EqualityExpression `!=` RelationalExpression": "loose_ne",
        "EqualityExpression : EqualityExpression `===` RelationalExpression": "strict_eq",
        "EqualityExpression : EqualityExpression `!==` RelationalExpression": "strict_ne",
    },
    "sec-binary-logical-operators-runtime-semantics-evaluation": {
        "LogicalANDExpression : LogicalANDExpression `&&` BitwiseORExpression": "logical_and",
        "LogicalORExpression : LogicalORExpression `||` LogicalANDExpression": "logical_or",
        "CoalesceExpression : CoalesceExpressionHead `??` BitwiseORExpression": "coalesce",
    },
    "sec-conditional-operator-runtime-semantics-evaluation": {
        "ConditionalExpression : ShortCircuitExpression `?` AssignmentExpression `:` AssignmentExpression": "conditional",
    },
    "sec-comma-operator-runtime-semantics-evaluation": {
        "Expression : Expression `,` AssignmentExpression": "comma",
    },
    ASSIGNMENT: {
        "AssignmentExpression : LeftHandSideExpression `=` AssignmentExpression": "simple_assign",
        "AssignmentExpression : LeftHandSideExpression AssignmentOperator AssignmentExpression": None,
        "AssignmentExpression : LeftHandSideExpression `&&=` AssignmentExpression": "and_assign",
        "AssignmentExpression : LeftHandSideExpression `||=` AssignmentExpression": "or_assign",
        "AssignmentExpression : LeftHandSideExpression `??=` AssignmentExpression": "coalesce_assign",
    },
    **{clause: family.grammar.PRODUCTIONS[clause] for clause, family in syntax_families.BY_CLAUSE.items()},
    **strict_schema.PRODUCTIONS,
    generator_schema.BODY: {generator_schema.PRODUCTION: generator_schema.METHOD},
    **statement_schema.PRODUCTIONS,
}
SDO_HEADERS = {clause: family.grammar.HEADERS[clause] for clause, family in syntax_families.BY_CLAUSE.items()}
SDO_HEADERS.update(strict_schema.HEADERS)
SDO_HEADERS.update(statement_schema.SYNTAX)
SDO_HEADERS[generator_schema.BODY] = generator_schema.BODY_HEADER


@dataclass(frozen=True)
class ConversionRow:
    name: str
    type_line: int
    result: str
    result_line: int


@dataclass(frozen=True)
class ConversionTable:
    rows: tuple[ConversionRow, ...]
    # The String case contains its own numbered algorithm. Give it
    # a path under the referring step and its one-based row number.
    steps_before: int
    row: int
    first_line: int

    @property
    def path(self):
        return self.steps_before, self.row


def read_conversion_table(text, blocks, origin):
    """Read both columns and account for the one nested numbered body."""
    body = table(text, "table-tobigint")
    start = text.index(body)
    header = r'<emu-table id="table-tobigint" caption="BigInt Conversions">\s*<table>\s*<thead>\s*'
    header += r'<tr>\s*<th>\s*Argument Type\s*</th>\s*<th>\s*Result\s*</th>\s*</tr>\s*</thead>\s*'
    head = re.match(r"\s*" + header, body)
    if not head or len(blocks) != 2 or blocks[0].end() > start:
        raise ValueError("expected the ToBigInt algorithm and conversion table")
    pos = head.end()
    cases = []
    program = None

    def line(offset):
        return origin + text.count("\n", 0, start + offset)

    pattern = re.compile(r"<tr>\s*<td>\s*(\w+)\s*</td>\s*<td>\s*(.*?)\s*</td>\s*</tr>\s*", re.S)
    while cell := pattern.match(body, pos):
        name, result = cell.groups()
        cases.append(ConversionRow(name, line(cell.start(1)), result, line(cell.start(2))))
        if name == "String":
            if start + cell.start(2) != blocks[1].start() or result != blocks[1][0]:
                raise ValueError("expected the String conversion algorithm inside its result cell")
            program = len(cases)
        elif "\n" in result or "<" in result:
            raise ValueError(f"unexpected markup in {name} conversion")
        pos = cell.end()
    expected = {"Undefined", "Null", "Boolean", "BigInt", "Number", "String", "Symbol"}
    if (not re.fullmatch(r"</table>\s*</emu-table>", body[pos:]) or len(cases) != len(expected)
            or {c.name for c in cases} != expected):
        raise ValueError("expected one conversion for each primitive type")
    main, nested = (dedent(b[2]).strip("\n").splitlines() for b in blocks)
    first = blocks[1].start(2) + len(blocks[1][2]) - len(blocks[1][2].lstrip())
    conversion = ConversionTable(tuple(cases), len(main), program, origin + text.count("\n", 0, first))
    return conversion, tuple(nested)


@dataclass(frozen=True)
class Algorithm:
    clause: str
    production: str
    steps: tuple[str, ...]
    first_line: int
    header: str
    parameters: tuple[tuple[str, str], ...] = ()
    receiver: str = ""
    accessor_field: str = ""
    conversion: ConversionTable | None = None
    elements: tuple[element_table.Row, ...] = ()
    attributes: descriptor_schema.Attributes | None = None
    indices: key_schema.Bounds | None = None
    strictness: strict_schema.Rules | None = None
    digits: digit_schema.Rules | None = None
    strings: sv_schema.Rules | None = None
    characters: tuple[identifier_characters.Rule, ...] = ()
    restrictions: reserved_schema.Rules | None = None
    lexical: lexical_schema.Rules | None = None
    conflicts: tuple[conflict_schema.Checks, ...] = ()
    module_errors: tuple[module_error_schema.Test, ...] = ()
    layout: closure_schema.Layout | None = None
    request_records: tuple[module_schema.Record, ...] = ()
    module_edition: str = "release"
    namespace: namespace_schema.Layout | None = None
    semicolons: asi_schema.Rules | None = None
    early: tuple[tuple[early_schema.Site, tuple[early_schema.Rule, ...]], ...] = ()

    # A later edition can move a production to a different operation.
    syntax_name: str = ""

    def line(self, index):
        if self.conversion and index >= self.conversion.steps_before:
            return self.conversion.first_line + index - self.conversion.steps_before
        return self.first_line + index

    def bodies(self):
        if self.conversion:
            cut = self.conversion.steps_before
            return self.steps[:cut], self.steps[cut:]
        return (self.steps,)

    @property
    def key(self):
        return self.clause, self.production

    @property
    def label(self):
        return " / ".join(filter(None, self.key))

    @property
    def name(self):
        if self.syntax_name:
            return self.syntax_name
        if self.clause in (MEMBER, RELATIONAL) or self.clause in SDO_HEADERS:
            return PRODUCTIONS[self.clause][self.production]
        if self.production:
            return "".join(re.findall(r"`([^`]+)`", self.production))
        name = self.header.removeprefix("Static Semantics: ").partition(" (")[0]
        if self.clause in DECLARATIVE_METHODS:
            return "DeclarativeEnvironmentRecord." + name
        if self.clause in MODULE_METHODS:
            return "ModuleEnvironmentRecord." + name
        if self.clause in module_schema.METHODS:
            return module_schema.RECORDS[self.clause] + "Record." + name
        if self.clause in INTERNAL_RECEIVERS:
            owner = ["Array"] if self.clause == ARRAY_DEFINE else INTERNAL_RECEIVERS[self.clause].split()[1:]
            return "".join(part[0].upper() + part[1:] for part in owner) + "." + name
        return re.sub(r" \[ %([^%]+)% \]", r"[\1]", name)

    def bind_parameters(self):
        """The selected value algorithms have no local binders. Rename by position,
        after matching corrections against the original spelling."""
        if self.production:
            return self
        names = dict(self.parameters)

        def resolve(match):
            if match[0] not in names:
                raise ValueError(f"{self.label}: undeclared parameter {match[0]}")
            return names[match[0]]

        return replace(self, steps=tuple(PARAMETER.sub(resolve, s) for s in self.steps))


@dataclass(frozen=True)
class Correction:
    clause: str
    production: str
    before: str
    after: str
    reason: str
    path: tuple[int, ...] | None = None
    # A single-line result cell is keyed by the row's type name. The
    # String cell's numbered body uses the ordinary step path instead.
    row: str | None = None


def numbered(rule):
    """Step addresses in the ecmarkup list, before parsing inline branches.

    The numbers are one-based sibling ordinals at each indentation level.
    They belong to the input and therefore survive normalization by a reader.
    """
    path, prefix = [], ()
    for i, line in enumerate(rule.steps):
        if rule.conversion and i == rule.conversion.steps_before:
            path, prefix = [], rule.conversion.path
        match = re.fullmatch(r"((?:  )*)1\. (.+)", line)
        if not match or len(match[1]) // 2 > len(path):
            raise ValueError(f"{rule.label} step {i + 1}: expected a numbered source step")
        depth = len(match[1]) // 2
        path[depth:] = [1 if depth == len(path) else path[depth] + 1]
        yield prefix + tuple(path), line


# Reviewed differences from this edition. A correction edits exactly one
# source step, before parsing, and never contains a fragment of Heather.
TC39_4067 = "https://github.com/tc39/ecma262/commit/8a3e4aae7c5026df76d278a265b5a8c524e18ca1"
CORRECTIONS = (
    Correction(LOOSE, "", "1. If _x_ is a Boolean, return ! IsLooselyEqual(! ToNumber(_x_), _y_).",
               "1. If _x_ is a Boolean, return ? IsLooselyEqual(! ToNumber(_x_), _y_).",
               "Propagate a throw converting the right operand. " + TC39_4067, (9,)),
    Correction(LOOSE, "", "1. If _y_ is a Boolean, return ! IsLooselyEqual(_x_, ! ToNumber(_y_)).",
               "1. If _y_ is a Boolean, return ? IsLooselyEqual(_x_, ! ToNumber(_y_)).",
               "Propagate a throw converting the left operand. " + TC39_4067, (10,)),
)


def locate_edits(algorithms, corrections):
    # Match every correction against the untouched source. Changing the order
    # of the corrections must not change what any of them matches.
    original = {a.key: a for a in algorithms}
    edits = {}
    for fix in corrections:
        key = fix.clause, fix.production
        rule = original.get(key)
        if fix.path is not None and (not isinstance(fix.path, tuple) or not fix.path
                                     or any(type(i) is not int or i <= 0 for i in fix.path)):
            raise ValueError(f"{key}: expected a nonempty path of positive step numbers")
        if fix.row is None:
            candidates = [] if not rule else [
                i for i, (path, line) in enumerate(numbered(rule))
                if line == fix.before and (fix.path is None or fix.path == path)
            ]
        else:
            table = rule.conversion if rule else None
            candidates = [] if not table else [
                row.name for i, row in enumerate(table.rows, 1)
                if row.name == fix.row and i != table.row and row.result == fix.before
                and (fix.path is None or fix.path == (table.steps_before, i))
            ]
        if len(candidates) != 1:
            raise ValueError(f"{key}: stale or ambiguous correction at {fix.path}: {fix.before}")
        indent = fix.before[:len(fix.before) - len(fix.before.lstrip(" "))]
        if (not fix.reason.strip() or fix.reason.splitlines() != [fix.reason]
                or fix.after.splitlines() != [fix.after] or fix.before == fix.after
                or not fix.after.strip() or (fix.row is None and not fix.after.startswith(indent + "1. "))):
            raise ValueError(f"{rule.label}: need a reason and a single changed step")
        site = key, candidates[0]
        if site in edits:
            raise ValueError(f"{rule.label}: conflicting corrections for {fix.before}")
        edits[site] = fix
    return edits


def correct(algorithms, corrections):
    edits = locate_edits(algorithms, corrections)
    result = []
    for rule in algorithms:
        steps = tuple(fix.after if (fix := edits.get((rule.key, i))) else line
                      for i, line in enumerate(rule.steps))
        table = rule.conversion
        if table:
            rows = tuple(replace(row, result=fix.after) if (fix := edits.get((rule.key, row.name))) else row
                         for row in table.rows)
            table = replace(table, rows=rows)
        result.append(replace(rule, steps=steps, conversion=table))
    return result


PRIVATE_TABLE = "sec-privateelement-specification-type"
CLASS_TABLE = "sec-classfielddefinition-record-specification-type"
FUNCTION_TABLE = "table-internal-slots-of-ecmascript-function-objects"


def table(text, name):
    found = re.findall(rf'^ *<emu-table id="{re.escape(name)}"[^>]*>.*?</emu-table>', text, re.M | re.S)
    if len(found) != 1:
        raise ValueError(f"expected one {name}")
    return found[0]


def rows(text, name, columns):
    body = table(text, name)
    result = []
    for row in re.findall(r"<tr>(.*?)</tr>", body, re.S):
        cells = [" ".join(s.split()) for s in re.findall(r"<td>(.*?)</td>", row, re.S)]
        if cells:
            if len(cells) != columns:
                raise ValueError(f"expected {columns} columns in {name}")
            result.append(cells[:-1])
    if body.count("<td") != columns * len(result):
        raise ValueError(f"unexpected cell in {name}")
    return result


def class_fields(text):
    section = clauses(text, {CLASS_TABLE: None})[CLASS_TABLE]
    if rows(section, "table-classfielddefinition-fields", 3) != [
        ["[[Name]]", "a Private Name, a String, or a Symbol"],
        ["[[Initializer]]", "an ECMAScript function object or ~empty~"],
    ]:
        raise ValueError("unexpected ClassFieldDefinition fields")
    slots = {"[[Fields]]": "a List of ClassFieldDefinition Records", "[[PrivateMethods]]": "a List of PrivateElements"}
    selected = [(field, ty) for field, ty in rows(text, FUNCTION_TABLE, 3) if field in slots]
    if sorted(selected) != sorted(slots.items()):
        raise ValueError("unexpected class instance slots")


def private_fields(text):
    """Tie both spellings of the accessor fields to the edition's type table."""
    section = clauses(text, {PRIVATE_TABLE: None})[PRIVATE_TABLE]
    fields = rows(section, "table-privateelement-fields", 4)
    for get, put in (("Get", "Set"), ("Getter", "Setter")):
        if fields == [
            ["[[Key]]", "All", "a Private Name"],
            ["[[Kind]]", "All", "~field~, ~method~, or ~accessor~"],
            ["[[Value]]", "~field~ and ~method~", "an ECMAScript language value"],
            [f"[[{get}]]", "~accessor~", "a function object or *undefined*"],
            [f"[[{put}]]", "~accessor~", "a function object or *undefined*"],
        ]:
            return {"PrivateGet": get, "PrivateSet": put}
    raise ValueError("unexpected PrivateElement fields")


def subtree(clause):
    yield clause
    for child in CHILDREN.get(clause, ()):
        yield from subtree(child)


def clauses(text, wanted=HEADERS | PRODUCTIONS | strict_schema.PROSE | asi_schema.PROSE
            | early_schema.PROSE | lexical_schema.PROSE | conflict_schema.PROSE | module_error_schema.PROSE | sv_schema.PROSE
            | {PRIVATE_TABLE: None, CLASS_TABLE: None}):
    # A lookahead finds both parent and child without consuming the
    # child. Require the closing tag at the opening indentation.
    expected = dict.fromkeys(c for root in wanted for c in subtree(root))
    ids = "|".join(map(re.escape, expected))
    start = r'<emu-clause (?:oldids="[^"\n]+" )?id="'
    pattern = rf'^(?=(?P<section>(?P<indent> *){start}(?P<id>{ids})"[^>\n]*>.*?^(?P=indent)</emu-clause>$))'
    found = {}
    for match in re.finditer(pattern, text, re.MULTILINE | re.DOTALL):
        clause, section = match["id"], match["section"]
        nested = tuple(re.findall(start + r'([^"]+)"', section))
        if (clause in found or nested != tuple(subtree(clause))
                or section.count("<emu-clause ") != len(nested)):
            raise ValueError(f"{clause}: duplicate or unexpected nested clause")
        found[clause] = section
    missing = expected.keys() - found.keys()
    if missing:
        raise ValueError(f"missing clauses: {', '.join(sorted(missing))}")
    for clause, body in found.items():
        for child in CHILDREN.get(clause, ()):
            if found[child] not in body:
                raise ValueError(f"{clause}: misplaced child {child}")
    return {k: body for k, body in found.items() if k in wanted}


def format_types(text):
    # Both the absence of a precision bound and the *unit* of the
    # String bound matter to the existence of a representable result.
    definitions = {
        "String": ('is the set of all ordered sequences of zero or more 16-bit unsigned integer values (“elements”) '
                   'up to a maximum length of 2<sup>53</sup> - 1 elements.'),
        "BigInt": ('represents an integer value. The value may be any size and is not limited to a particular '
                   'bit-width.'),
    }
    found = []
    for name, meaning in definitions.items():
        marker = f'<dfn variants="is a {name},is not a {name}">{name} type</dfn>'
        lines = [s for s in text.splitlines() if marker in s]
        if len(lines) > 1 or lines and lines[0].count(marker) > 1:
            raise ValueError(f"duplicate definition of the {name} type")
        if not lines or not lines[0].strip().startswith(f"<p>The {marker} {meaning} "):
            raise ValueError(f"expected one definition of the {name} type with the same size constraints")
        found.append(lines[0])
    return "\n".join(found)


def format_description(text, params):
    (x, _), (radix, _) = params
    header = re.findall(r'<dl class="header">(.*?)</dl>', text, re.DOTALL)
    expected = (f"<dt>description</dt> <dd>It represents {x} as a String using a positional numeral system with "
                f"radix {radix}. The digits used in the representation of a BigInt using radix _r_ are taken from "
                f'the first _r_ code units of *"{ALPHABET}"* in order. The representation of BigInts other than '
                "*0*<sub>ℤ</sub> never includes leading zeroes.</dd>")
    if len(header) != 1 or " ".join(header[0].split()) != expected:
        raise ValueError("expected positional notation, the lower-case digit alphabet and no leading zeroes")


def rounding_definitions(text):
    definitions = {
        "clamping": ('<p>The phrase "the result of <dfn id="clamping">clamping</dfn> _x_ between _lower_ and _upper_" '
                     '(where _x_ is an extended mathematical value and _lower_ and _upper_ are mathematical values such '
                     'that _lower_ ≤ _upper_) produces _lower_ if _x_ &lt; _lower_, produces _upper_ if _x_ > _upper_, '
                     'and otherwise produces _x_.</p>'),
        "eqn-floor": ('<p>The mathematical function <emu-eqn id="eqn-floor" aoid="floor">floor(_x_)</emu-eqn> '
                      'produces the largest integer (closest to +∞) that is not larger than _x_.</p>'),
    }
    found = []
    for name, expected in definitions.items():
        lines = [s for s in text.splitlines() if f'id="{name}"' in s]
        curled = expected.replace('phrase "', 'phrase “').replace('_upper_"', '_upper_”')
        if len(lines) > 1:
            raise ValueError(f"duplicate definition of {name}")
        if not lines or lines[0].strip() not in (expected, curled):
            raise ValueError(f"expected one definition of {name} with the same bounds")
        found.append(lines[0])
    return "\n".join(found)


def truncation(text):
    # The definition is an equation in prose, outside any algorithm.
    lines = [s for s in text.splitlines() if 'id="eqn-truncate"' in s]
    expected = ('<p>The mathematical function <emu-eqn id="eqn-truncate" aoid="truncate">truncate(_x_)</emu-eqn> '
                'removes the fractional part of _x_ by rounding towards zero, producing <emu-eqn>-floor(-_x_)</emu-eqn> '
                'if _x_ &lt; 0 and otherwise producing <emu-eqn>floor(_x_)</emu-eqn>.</p>')
    if len(lines) > 1:
        raise ValueError("duplicate definition of truncate")
    if not lines or lines[0].strip() != expected:
        raise ValueError("expected the definition of truncate towards zero")
    return lines[0]


def integral_number(text):
    lines = [s for s in text.splitlines() if 'id="integral-number"' in s]
    expected = ('<p>When the term <dfn id="integer" oldids="mathematical integer" variants="integers">integer</dfn> '
                'is used in this specification, it refers to a mathematical value which is in the set of integers, '
                'unless otherwise stated. When the term <dfn id="integral-number" '
                'oldids="sec-isintegralnumber,sec-isinteger" variants="integral Numbers">integral Number</dfn> '
                'is used in this specification, it refers to a finite Number value whose mathematical value is in '
                'the set of integers.</p>')
    if len(lines) > 1:
        raise ValueError("duplicate definition of an integral Number")
    if not lines or lines[0].strip() != expected:
        raise ValueError("expected the definition of an integral Number")
    return lines[0]


def builtin_arguments(text):
    # The four BigInt methods pass an optional operand straight on.
    # Retain the convention governing a missing argument as well as
    # explicit "is not present" branches in the other methods.
    paras = re.findall(r"(?m)^  <p>Unless otherwise specified in the description of a particular function, .*fewer arguments.*</p>\n",
                       text)
    expected = "d4206d7428c2abdbb102c241506a3083c32b32115538caf71b4468af380297f9"
    if len(paras) != 1 or hashlib.sha256(paras[0].encode()).hexdigest() != expected:
        raise ValueError("review the built-in convention for missing arguments")
    return paras[0].rstrip()


def extract(full_source: bytes):
    if hashlib.sha256(full_source).hexdigest() != SPEC_SHA256:
        raise ValueError(f"expected unmodified spec.html at tc39/ecma262@{REVISION}")
    text = full_source.decode("utf-8")
    parts = clauses(text)
    notice = f"<!-- Excerpts from tc39/ecma262@{REVISION}, spec.html. © 2026 Ecma International. See LICENSE-ECMA. -->"
    nested = {child for children in CHILDREN.values() for child in children}
    excerpt = [v for k, v in parts.items() if k not in nested]
    excerpt.append(table(text, FUNCTION_TABLE))
    excerpt.extend(table(text, name) for name in module_schema.TABLES)
    excerpt.append(table(text, module_schema.EXPORTS))
    excerpt.append(table(text, namespace_schema.TABLE))
    excerpt.extend(namespace_schema.excerpts(text))
    excerpt.append(table(text, element_table.TABLE))
    excerpt.extend((descriptor_schema.classification(text), table(text, descriptor_schema.TABLE)))
    excerpt.append(key_schema.definitions(text))
    excerpt.append(rounding_definitions(text))
    excerpt.append(format_types(text))
    excerpt.append(truncation(text))
    excerpt.append(integral_number(text))
    excerpt.append(builtin_arguments(text))
    excerpt.extend(builtin_schema.requirements(text))
    excerpt.append(parameter_grammar.excerpt(text))
    excerpt.append(strict_schema.source(text)[0])
    excerpt.append(asi_schema.source(text)[0])
    # Some of the grammar lives in the blocks already selected for
    # IsSimpleParameterList and the body SDOs. Keep one copy only.
    groups = [f.grammar for f in syntax_families.FAMILIES if f.grammar is not parameter_grammar]
    for grammar in (*groups, digit_schema, identifier_characters, reserved_schema, sv_schema):
        selected = "\n\n".join(excerpt)
        excerpt.extend(block for block in grammar.source(text)[0] if block not in selected)
    return notice + "\n" + "\n\n".join(excerpt) + "\n"


def pinned_snapshot(path=SNAPSHOT):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != SNAPSHOT_SHA256:
        raise ValueError("changed spec.html excerpt, verify against the full source with --source")
    return data.decode("utf-8")


def inventory(text):
    """Lexical counts for planning. An algorithm block can cover many productions."""
    blocks = re.findall(r"<emu-alg\b([^>]*)>(.*?)</emu-alg>", text, re.DOTALL)
    bodies = [body for attrs, body in blocks if "example" not in attrs.split()]
    return tally(bodies)


def tally(bodies):
    counts = Counter({"blocks": len(bodies)})
    for body in bodies:
        for first in re.findall(r"^ *1\. (?:\[[^]]+\] )?([^\s,:(]+)", body, re.MULTILINE):
            counts["steps"] += 1
            counts[first] += 1
    return counts


def read_algorithms(snapshot, *, headers=HEADERS, productions=PRODUCTIONS, earlier=False, syntax=None,
                    receivers=RECEIVERS, draft_namespace=False):
    syntax_headers = SDO_HEADERS if syntax is None else syntax
    module_edition = "earlier" if earlier else "draft" if draft_namespace else "release"
    if headers.keys() & VIEW_METHODS.keys():
        builtin_arguments(snapshot)
    if builtin_schema.CREATE in headers:
        builtin_schema.requirements(snapshot, earlier=earlier)
    if FORMAT in headers:
        format_types(snapshot)
    if headers.keys() & ROUNDING_HEADERS.keys():
        rounding_definitions(snapshot)
    if NUMBER_BIGINT in headers or headers.keys() & (PREDICATE_HEADERS | ROUNDING_HEADERS).keys():
        integral_number(snapshot)
    if TO_INTEGER in headers or "sec-math.trunc" in headers:
        truncation(snapshot)
    if productions.keys() & parameter_grammar.METHOD.keys():
        parameter_grammar.excerpt(snapshot)
    digits = strings = None
    characters = ()
    restrictions = None
    if productions.keys() & identifier_grammar.METHOD.keys():
        restrictions = reserved_schema.source(snapshot)[2]
        characters = identifier_characters.source(snapshot)[2]
        digits = digit_schema.source(snapshot)[2]
        strings = sv_schema.source(snapshot)[2]
    extended = {g for g in (bound_grammar, constant_grammar) if bound_draft.USING in productions.get(g.CLAUSE, {})}
    if extended:
        bound_draft.check(snapshot)
        if productions.keys() & expression_grammar.METHOD.keys():
            expression_grammar.source(snapshot, extended=True)
            extended.add(expression_grammar)
        if productions.keys() & scope_grammar.METHOD.keys():
            scope_grammar.source(snapshot, extended=True)
            extended.add(scope_grammar)
        if productions.keys() & entry_grammar.METHOD.keys():
            entry_grammar.source(snapshot, extended=True)
            extended.add(entry_grammar)
    for family in syntax_families.FAMILIES:
        grammar = family.grammar
        if grammar is not parameter_grammar and grammar not in extended and productions.keys() & grammar.METHOD.keys():
            grammar.source(snapshot)
    lexical = None
    if constant_grammar.CLAUSE in productions:
        lexical = lexical_schema.source(snapshot, extended=constant_grammar in extended)[0]
    early = early_schema.source(snapshot)[0] if strict_schema.IS_STRICT in headers else ()
    conflicts = conflict_schema.source(snapshot, earlier=earlier)[0] if strict_schema.IS_STRICT in headers else ()
    module_errors = module_error_schema.source(snapshot)[0] if strict_schema.IS_STRICT in headers else ()
    semicolons = asi_schema.source(snapshot)[2] if strict_schema.IS_STRICT in headers else None
    strictness = None
    if strict_schema.IS_STRICT in headers or productions.keys() & strict_schema.METHOD.keys():
        strictness = strict_schema.source(snapshot)[2]
    wanted = headers | productions
    parts = clauses(snapshot, {c: None for root in wanted for c in subtree(root)})
    indices = key_schema.read(snapshot) if headers.keys() & (KEY_HEADERS | ARRAY_METHODS).keys() else None
    attributes = None
    if headers.keys() & (PROPERTY_RULES | arguments_schema.HEADERS).keys():
        attributes = descriptor_schema.read(descriptor_schema.classification(snapshot),
                                            table(snapshot, descriptor_schema.TABLE))
    elements = element_table.read(table(snapshot, element_table.TABLE)) if headers.keys() & ELEMENT_TABLE_USERS.keys() else ()
    fields = private_fields(snapshot) if headers.keys() & PRIVATE_HEADERS.keys() else {}
    if headers.keys() & CLASS_HEADERS.keys():
        class_fields(snapshot)
    layout = closure_schema.layout(rows(snapshot, FUNCTION_TABLE, 3)) if closure_schema.CREATE in headers else None
    namespace = None
    if namespace_schema.CREATE in headers:
        namespace = namespace_schema.read(snapshot, rows(snapshot, namespace_schema.TABLE, 3))
    requests = ()
    if module_schema.PARSE in headers or headers.keys() & module_schema.METHODS.keys():
        module_schema.exports(rows(snapshot, module_schema.EXPORTS, 3), draft=draft_namespace)
    if headers.keys() & module_schema.REQUESTS.keys():
        requests = module_schema.layout(lambda name: rows(snapshot, name, 3), draft=draft_namespace)
    algorithms = []
    for clause in wanted:
        text = parts[clause]
        start = snapshot.index(text)
        for child in CHILDREN.get(clause, ()):
            # Preserve offsets into the unmodified source.
            text = text.replace(parts[child], re.sub(r"[^\n]", " ", parts[child]))
        header = re.search(r"<h1>(.*?)</h1>", text, re.DOTALL)
        actual = " ".join(header[1].split()) if header else ""
        contract = headers.get(clause, "Runtime Semantics: Evaluation")
        if clause in syntax_headers:
            if not re.fullmatch(r'<emu-clause id="[^"]+" (?:oldids="[^"]+" )?type="sdo">', text.strip().splitlines()[0]):
                raise ValueError(f"{clause}: expected syntax-directed operation")
            contract = syntax_headers[clause]
        names = PARAMETER.findall(actual)
        if len(names) != len(set(names)) or PARAMETER.sub("_", actual) != PARAMETER.sub("_", contract):
            raise ValueError(f"{clause}: unexpected signature")
        params = tuple(zip(names, PARAMETER.findall(contract), strict=True))
        if (clause in (CREATE_IMPORT, module_schema.PARSE, namespace_schema.IMMUTABLE) or clause in module_schema.REQUESTS
                or clause in namespace_schema.HEADERS):
            if not text.lstrip().startswith(f'<emu-clause id="{clause}" type="abstract operation">'):
                raise ValueError(f"expected {contract.removeprefix('Static Semantics: ').split()[0]} abstract operation")
        if clause == FORMAT:
            format_description(text, params)
        receiver = ""
        if clause in receivers:
            # The receiver is bound by a separate "for" entry in the
            # method header, never by an argument of the call.
            bound = re.findall(r"<dt>for</dt>\s*<dd>([^<]*)</dd>", text)
            kind = "internal" if clause in INTERNAL_RECEIVERS else "concrete"
            opening = rf'<emu-clause id="{re.escape(clause)}" (?:oldids="[^"\n]+" )?type="{kind} method">'
            unnamed = clause in namespace_schema.UNNAMED
            expected_receiver = re.escape(receivers[clause]) + ("" if unnamed else " " + PARAMETER.pattern)
            if (not re.match(opening, text.lstrip())
                    or text.count("<dt>for</dt>") != 1 or len(bound) != 1
                    or not re.fullmatch(expected_receiver, bound[0])):
                raise ValueError(f"{clause}: expected {receivers[clause]} receiver")
            receiver = "" if unnamed else bound[0].split()[-1]
            if receiver in names:
                raise ValueError(f"{clause}: duplicate binding {receiver}")
        expected = productions.get(clause, {"": True})
        seen = {}
        # Consume every grammar and algorithm in the clause. Reject added
        # alternatives, including those without a grammar or algorithm.
        blocks = list(re.finditer(r"<emu-(grammar|alg)>(.*?)</emu-\1>", text, re.DOTALL))
        # A production test inside an algorithm is not a new rule.
        # Count just the two forms the scope reader can consume.
        inline = 0
        if clause in scope_grammar.METHOD:
            inline = sum(body.count(tag) for kind, body in (b.groups() for b in blocks) if kind == "alg"
                         for tag in scope_grammar.TESTS)
        if len(blocks) + inline != len(re.findall(r"<emu-(?:grammar|alg)\b", text)):
            raise ValueError(f"{clause}: unsupported grammar or algorithm markup")
        conversion, nested = None, ()
        if clause == TO_BIGINT:
            conversion, nested = read_conversion_table(text, blocks, 1 + snapshot.count("\n", 0, start))
            blocks = blocks[:1]
        production = ""
        for block in blocks:
            kind, body = block.groups()
            if kind == "grammar":
                if production:
                    raise ValueError(f"{clause}: no algorithm for {production}")
                production = unescape(body.strip())
                if clause in identifier_grammar.METHOD:
                    production = identifier_grammar.normalize(production)
                elif clause in syntax_headers:
                    production = parameter_grammar.normalize(production)
                continue
            if production not in expected or production in seen:
                raise ValueError(f"{clause}: unexpected or duplicate production {production!r}")
            first = start + block.start(2) + len(body) - len(body.lstrip())
            steps = tuple(dedent(body).strip("\n").splitlines())
            seen[production] = Algorithm(clause, production, steps + nested, 1 + snapshot.count("\n", 0, first),
                                         production or actual, params, receiver, conversion=conversion,
                                         syntax_name=expected[production] if syntax and clause in syntax else "",
                                         elements=elements if clause in ELEMENT_TABLE_USERS else (),
                                         attributes=attributes if clause in PROPERTY_RULES or clause in arguments_schema.HEADERS else None,
                                         indices=indices if clause in KEY_HEADERS or clause in ARRAY_METHODS else None,
                                         strictness=strictness if clause == strict_schema.IS_STRICT else None,
                                         semicolons=semicolons if clause == strict_schema.IS_STRICT else None,
                                         early=early if clause == strict_schema.IS_STRICT else (),
                                         layout=layout if clause == closure_schema.CREATE else None,
                                         request_records=requests if clause in module_schema.REQUESTS else (),
                                         namespace=namespace if clause == namespace_schema.CREATE else None,
                                         module_edition=module_edition if (clause in module_schema.METHODS
                                             or clause == module_schema.PARSE or clause in entry_grammar.METHOD) else "release",
                                         conflicts=conflicts if clause == strict_schema.IS_STRICT else (),
                                         module_errors=module_errors if clause == strict_schema.IS_STRICT else (),
                                         restrictions=restrictions if production.startswith("Identifier : ") else None,
                                         lexical=lexical if clause == constant_grammar.CLAUSE
                                         and production == lexical_schema.LEXICAL else None,
                                         characters=characters if clause == "sec-identifiercodepoint" else (),
                                         digits=digits if production.startswith("UnicodeEscapeSequence ::") else None,
                                         strings=strings if production.startswith("UnicodeEscapeSequence ::") else None)
            production = ""
        if production or seen.keys() != expected.keys():
            raise ValueError(f"{clause}: missing algorithm for {production or expected.keys() - seen.keys()}")
        for production, name in expected.items():
            if name is not None:
                rule = seen[production]
                algorithms.append(replace(rule, accessor_field=fields.get(rule.name, "")))
    return algorithms


@dataclass(frozen=True)
class Step:
    number: int
    text: str
    branch: tuple["Step", ...] = ()


def parse(algorithm):
    """Put inline and indented branches in the same form, retaining source line numbers."""
    lines = algorithm.steps

    def block(i, depth):
        steps = []
        prefix = "  " * depth
        while i < len(lines) and lines[i].startswith(prefix):
            line = lines[i].removeprefix(prefix)
            i += 1
            if match := re.fullmatch(r"1\. If (.+), return (.+?)(?:; otherwise,?|; else|\. Otherwise,) return (.+)\.", line):
                # A return ends this path. The alternative can follow it at
                # the same level and both returns retain the same source line.
                steps.append(Step(i, match[1], (Step(i, "Return " + match[2]),)))
                steps.append(Step(i, "Return " + match[3]))
            elif match := re.fullmatch(r"1\. If (.+), return (.+); otherwise throw (.+)\.", line):
                steps.append(Step(i, match[1], (Step(i, "Return " + match[2]),)))
                steps.append(Step(i, "Throw " + match[3]))
            elif match := re.fullmatch(r"1\. If (.+), throw (.+)\.", line):
                steps.append(Step(i, match[1], (Step(i, "Throw " + match[2]),)))
            elif match := re.fullmatch(r"1\. If (.+), return (.+)\.", line):
                steps.append(Step(i, match[1], (Step(i, "Return " + match[2]),)))
            elif match := re.fullmatch(r"1\. (\[.+?\] )?If (.+), then", line):
                start = i
                nested, i = block(i, depth + 1)
                if not nested:
                    raise ValueError(f"{algorithm.label} step {start}: empty branch")
                steps.append(Step(start, (match[1] or "") + match[2], nested))
                if i < len(lines) and lines[i] == prefix + "1. Else,":
                    alternative, i = block(i + 1, depth + 1)
                    # In the earlier OrdinarySetWithOwnDescriptor the last
                    # step sets the descriptor before the outer block resumes.
                    exits = ("Return ", "Set ") if algorithm.clause in OBJECT_HEADERS else ("Return ",)
                    if (not alternative or not nested[-1].text.startswith("Return ")
                            or not alternative[-1].text.startswith(exits)
                            or (i < len(lines) and lines[i].startswith(prefix))):
                        raise ValueError(f"{algorithm.label} step {start}: expected two terminal branches")
                    steps.extend(alternative)
            elif match := re.fullmatch(r'1\. ((?:\[id="[a-z0-9-]+"\] )?(?:Let|Perform|Return|Throw|Set|Remove|Assert:|NOTE:) .+)\.', line):
                steps.append(Step(i, match[1]))
            else:
                raise ValueError(f"{algorithm.label} step {i}: unsupported step {line!r}")
        return tuple(steps), i

    steps, _ = block(0, 0)
    if not steps:
        raise ValueError(f"{algorithm.label}: empty algorithm")
    return steps
