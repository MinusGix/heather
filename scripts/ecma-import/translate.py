#!/usr/bin/env python3
"""Translate an explicitly selected fragment of ECMA-262 to ordinary Heather."""
import argparse
import json
from pathlib import Path
import re
import sys

import catalogue
import collections_model
import index_model
import size_model
import predicate_model
import receiver_model
import bigint_model
import arithmetic_model
import partial_arithmetic
import shift_model
import number_width
import radix_model
import rounding_model
import element_model
import raw_model
import buffer_model
import view_model
import typed_emit
import typed_views
import typed_create
import typed_create_emit
import typed_index
import descriptor_model
import define_emit
import define_model
import write_model
import write_emit
from source import PUBLIC_DEFINE, WRITE_ENTRY, PUBLIC_LOOKUP, LOOKUP_ENTRY
import display_model
import display_emit
from source import ALL_DESCRIPTORS, BATCH, BATCH_ENTRY, GET_DESCRIPTORS, KEY_HEADERS, KEY_ORDER
import key_order_emit
import key_order_model
import function_emit
import function_model
import syntax_families
import digit_model
import sv_model
import identifier_checks
import reserved_model
import lexical_model
import strict_schema
import strict_model
import asi_model
import early_model
import conflict_model
import module_error_model
import syntax_forms
import module_forms
import entry_model
import asi_schema
import enumeration_emit
import enumeration_model
import entries_emit
import entries_model
import proxy_emit
import proxy_model
import proxy_get_model
import proxy_get_emit
import list_emit
import list_model
from source import ARRAY_LIKE, LIST_FROM_ARRAY, PROXY_KEYS, PROXY_OWN, PROXY_GET, PROXY_LOOKUP
from source import FUNCTION_LABELS, FUNCTION_PROPERTIES
from source import ENUMERABLE_OPS, ENUMERATION
from source import KEY_ARRAYS, PUBLIC_KEYS
import array_emit
import array_model
from source import ARRAY_METHODS, ARRAY_OPERATIONS
import batch_emit
import batch_model
import typed_key
import typed_key_emit
import reflect_model
import reflect_emit
from source import DESCRIPTOR_RULES, DESCRIPTOR_SOURCE, DEFINE_RULES, DEFINE_SOURCE
from source import REFLECT, REFLECT_METHODS, ORDINARY_OWN, OWN_LOOKUP, TYPED_OWN, INDEX_OWN, INDEX_DEFINE, INDEX_DELETE
import typed_index_emit
from source import CANONICAL, CANONICAL_SOURCE, INDEX_KEYS, TYPED_ELEMENTS, TYPED_ELEMENT_OPS, TYPED_METHODS
from source import TYPED_CONSTRUCTION, TYPED_CREATION
from source import TYPED_GETTERS, TYPED_RECORDS, TYPED_VIEWS, TYPED_WITNESS
import width_notes
import bitwise_model
import constructor_model
import creation_model
import realm_model
import unicode_model
import visit_model
import contracts
import source_map
from assignment import RIGHT, assignment
from bindings import access, binding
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
import arguments_model
import arguments_methods
import arguments_schema
import iterator_schema
import iterator_model
import generator_schema
import generator_model
import statement_model
import statement_schema
from source import DECLARATION_STEPS, STATEMENTS, STATEMENT_BLOCKS
from source import GENERATOR_BODY, GENERATOR_METHODS, GENERATOR_START, GENERATOR_YIELD, GENERATORS, ITERATORS, STRING_ITERATOR
import builtin_model
import builtin_schema
import closure_model
import closure_schema
import promotion_model
from source import ARGUMENT_METHODS, ARGUMENT_OBJECTS, BUILTINS, CLOSURES, PROMOTION, PROMOTE, IS_CTOR
from source import MODULE_ACCESS, MODULE_OBJECT, MODULE_NAMES, MODULE_PARSE, MODULE_RESOLUTION, MODULE_REQUESTS, MODULE_BINDINGS, MODULE_HEADERS, DECLARATIVE, DECLARATIVE_HEADERS, BLOCK_CODE, BLOCK_INIT
from conversions import conversion
from extensibility import extensibility
from instances import instance_operation
import loose
import loose_unfold
import order
from number_conversion import numeric_operation
from objects import ordinary
from private_ops import private_operation
from property_access import property_access
from references import delete, reference
from read_rules import Bind, Branch, Evaluate, Form, GetValue, Pure, Return, direct, traversal
from source import (ACCESS_HEADERS, ASSIGNMENT, BINDING_ACCESS, BINDING_HEADERS, BINDINGS,
                    CLASS_HEADERS, CONVERSION_HEADERS, CONVERSIONS, CORRECTIONS,
                    DELETE, EXT_HEADERS, EXTENSIBILITY, INSTANCES, MAKE_PRIVATE, MAKE_SUPER, MEMBER, NUMBER_HEADERS, NUMBER_OPERATIONS,
                    LOOSE, LOOSE_OPERATIONS, LOOSE_UNFOLD, OBJECT_HEADERS, ORDINARY, OUTPUT,
                    INDEX_HEADERS, POSITION, STRING_ACCESS, TO_INTEGER, SIZE_HEADERS, LENGTHS, PREDICATE_HEADERS, PREDICATES,
                    UNBOX_HEADERS, UNBOX,
                    FORMAT_HEADERS, BIGINT_TEXT,
                    BIGINT_HEADERS, BIGINT_CONVERSIONS, WIDTH_HEADERS, BIGINT_WIDTH, NUMBER_WIDTH_HEADERS, NUMBER_WIDTH, MATH_ROUND, ROUNDING_HEADERS,
                    TYPED_ARRAY, ELEMENT_HEADERS, RAW_BYTES, RAW_HEADERS, ELEMENT_TABLE_USERS, BUFFER, BUFFER_HEADERS,
                    VIEW_RECORDS, VIEW_HEADERS, VIEW_WITNESS, VIEW_GETTERS, VIEW_BUILTINS, VIEW_METHODS, VIEW_IO, VIEW_VALUES,
                    ARITHMETIC_HEADERS, BIGINT_ARITHMETIC, PARTIAL_HEADERS, BIGINT_PARTIAL, SHIFT_HEADERS, BIGINT_SHIFTS,
                    BITWISE_HEADERS, BIGINT_BITWISE,
                    CONSTRUCTOR_HEADERS, CONSTRUCTORS,
                    CREATION_HEADERS, CREATION,
                    REALM_HEADERS, REALMS,
                    CODE_POINTS, ENCODING, POINT_HEADERS, UNICODE_HEADERS, UTF16_HEADERS, WELL_FORMED,
                    COLLECTIONS, COLLECTION_HEADERS, VISITS, VISIT_HEADERS, ORDER, ORDER_HEADERS, ORDER_OPERATORS,
                    PRIVATE_ELEMENTS, PRIVATE_HEADERS, PRIVATE_LOOKUP, PRODUCTIONS, PROPERTY_ACCESS,
                    RECEIVERS, REFERENCE_HEADERS, REFERENCES, RELATIONAL, RESOLVE, REVISION, SNAPSHOT,
                    SUPER, SUPER_ACCESS, THIS_HEADERS, TRAVERSAL, TYPEOF, correct, extract, inventory, locate_edits,
                    parse, pinned_snapshot, read_algorithms, tally)
from super_access import super_access
from type_queries import callable_test, type_of

BOOL = {"*true*": "true", "*false*": "false"}
NUMBERS = {"*NaN*": "JSNumber::nan", "*+0*<sub>𝔽</sub>": "JSNumber::zero(false)",
           "*-0*<sub>𝔽</sub>": "JSNumber::zero(true)"}
VALUES = {"*null*": "Null", "*undefined*": "Undefined", "*0*<sub>ℤ</sub>": "BigInt(0)",
          "the empty String": "Value::string([])", **{k: f"Number({v})" for k, v in NUMBERS.items()}}
METHODS = {"Number::equal": "JSNumber::equal", "Number::sameValue": "JSNumber::same_value",
           "Number::sameValueZero": "JSNumber::same_value_zero"}
COMPARISONS = {"SameValue": "same_value", "SameValueZero": "same_value_zero",
               "IsStrictlyEqual": "is_strictly_equal"}
WEB_LABEL = '[id="step-to-boolean-web-compat-insertion-point", normative-optional]'
WEB_HOST = ('the host is a web browser or otherwise supports '
            '<emu-xref href="#sec-IsHTMLDDA-internal-slot" title></emu-xref>')
HAS_SLOT = "_argument_ is an Object and _argument_ has an [[IsHTMLDDA]] internal slot"
TAGS = {"*undefined*": "Undefined", "*null*": "Null", "a Boolean": "Boolean(_)",
        "a Number": "Number(_)", "a BigInt": "BigInt(_)", "a Symbol": "Symbol(_)",
        "a String": "Str(_)", "an Object": "Object(_)"}


def lookup(table, name):
    if name not in table:
        raise ValueError(f"unsupported term {name!r}")
    return table[name]


def returned(steps):
    if len(steps) != 1 or steps[0].branch or not steps[0].text.startswith("Return "):
        raise ValueError("expected a single return")
    return steps[0].text.removeprefix("Return ")


def same_type(steps):
    arms = []
    for step in steps[:-1]:
        match = re.fullmatch(r"_x_ is (.+) and _y_ is (.+)", step.text)
        if not match:
            raise ValueError(f"step {step.number}: expected two type tests")
        left, right = (lookup(TAGS, t) for t in match.groups())
        arms.append(f"    ({left}, {right}) => {lookup(BOOL, returned(step.branch))},")
    arms.append(f"    _ => {lookup(BOOL, returned(steps[-1:]))},")
    return definition("Value::same_type(x, y: Value) → Bool", ["match (x, y) {", *arms, "}"])


def predicate(steps, test, code):
    # If P, return true. Return false.
    if (len(steps) != 2 or steps[0].text != test or returned(steps[0].branch) != "*true*"
            or returned(steps[1:]) != "*false*"):
        raise ValueError(f"expected Boolean test {test!r}")
    return code


def boolean_equality(steps):
    """Recognize either a joint predicate or a decision table for two Booleans."""
    if len(steps) == 2:
        return predicate(steps, "_x_ and _y_ are both *true* or both *false*", "a == b")
    matches = set()
    for step in steps[:-1]:
        case = re.fullmatch(r"_x_ is (\*\w+\*) and _y_ is (\*\w+\*)", step.text)
        if not case or returned(step.branch) != "*true*":
            raise ValueError(f"step {step.number}: expected Boolean pair test")
        matches.add(tuple(lookup(BOOL, term) for term in case.groups()))
    if matches != {("true", "true"), ("false", "false")} or returned(steps[-1:]) != "*false*":
        raise ValueError("Boolean tests do not describe equality")
    return "a == b"


def non_number(steps):
    # Carry the signature restrictions and the Assert into the Heather
    # signature. Case splits are valid under exactly these hypotheses.
    if not steps or steps[0].text != "Assert: SameType(_x_, _y_) is *true*" or steps[0].branch:
        raise ValueError("expected the SameType assertion")
    if (len(steps) < 4 or steps[-3].branch
            or steps[-3].text != "NOTE: All other ECMAScript language values are compared by identity"):
        raise ValueError("expected the identity rule")
    arms = []
    for step in steps[1:-3]:
        if step.text in ("_x_ is either *undefined* or *null*", "_x_ is either *null* or *undefined*"):
            result = lookup(BOOL, returned(step.branch))
            arms.extend([f"    (Undefined, _) => {result},", f"    (Null, _) => {result},"])
        elif step.text == "_x_ is a BigInt" and returned(step.branch) == "BigInt::equal(_x_, _y_)":
            arms.append("    (BigInt(a), BigInt(b)) => bigint_equal(a, b),")
        elif step.text == "_x_ is a String":
            test = "_x_ and _y_ have the same length and the same code units in the same positions"
            arms.append(f"    (Str(a), Str(b)) => {predicate(step.branch, test, 'a == b')},")
        elif step.text == "_x_ is a Boolean":
            arms.append(f"    (Boolean(a), Boolean(b)) => {boolean_equality(step.branch)},")
        else:
            raise ValueError(f"step {step.number}: unsupported case {step.text!r}")
    arms.append(f"    _ => {predicate(steps[-2:], '_x_ is _y_', 'x == y')},")
    head = """Value::same_value_non_number(
    x, y: Value,
    same: ∥x.same_type(y)∥,
    nx: ∥x.non_number()∥ := by decide,
    ny: ∥y.non_number()∥ := by decide,
) → Bool"""
    return definition(head, ["match (x, y) {", *arms, "}"])


# A common body for the three comparisons. Heather checks that a mixed
# Number case really is impossible, and checks all three proofs on the call.
DISPATCH = """fn Value::compare(x, y: Value, numbers: JSNumber → JSNumber → Bool) → Bool {
    if same: x.same_type(y) {
        match (x, y) {
            (Number(a), Number(b)) => numbers(a, b),
            (Number(_), _) => impossible_ft(same),
            (_, Number(_)) => impossible_ft(same),
            (a, b) => a.same_value_non_number(b, same),
        }
    } else {
        false
    }
}"""


def comparison(steps):
    if (len(steps) != 3 or steps[0].text != "SameType(_x_, _y_) is *false*"
            or returned(steps[0].branch) != "*false*" or steps[1].text != "_x_ is a Number"
            or returned(steps[2:]) != "SameValueNonNumber(_x_, _y_)"):
        raise ValueError("expected the SameType / Number / SameValueNonNumber dispatch")
    call = returned(steps[1].branch)
    method = lookup({k + "(_x_, _y_)": v for k, v in METHODS.items()}, call)
    return f"x.compare(y, {method})"


def pure(name, steps):
    if name == "BigInt::equal":
        eq = predicate(steps, "ℝ(_x_) = ℝ(_y_)", "x == y")
        return f"fn bigint_equal(x, y: ℤ) → Bool {{ {eq} }}"
    if name == "SameType":
        return same_type(steps)
    if name == "SameValueNonNumber":
        return non_number(steps)
    if name in COMPARISONS:
        return f"fn Value::{COMPARISONS[name]}(x, y: Value) → Bool {{ {comparison(steps)} }}"
    if name == "Object.is":
        call = lookup({k + "(_value1_, _value2_)": v for k, v in COMPARISONS.items()}, returned(steps))
        return f"fn Value::object_is(x, y: Value) → Bool {{ x.{call}(y) }}"
    if name in METHODS:
        head = f"{METHODS[name]}(x, y: JSNumber) → Bool"
        tests = NUMBERS | {"_x_": "x", "_y_": "y"}
        results = BOOL
    elif name == "ToBoolean":
        head = "Host::to_boolean(host: Host, argument: Value) → Bool"
        tests = VALUES | {"_argument_": "argument"}
        results = BOOL
    elif name == "CanonicalizeKeyedCollectionKey":
        head = "Value::canonicalize_keyed_collection_key(key: Value) → Value"
        tests = results = VALUES | {"_key_": "key"}
    else:
        raise ValueError(f"unknown operation {name}")
    body = []
    for step in steps[:-1]:
        cond = step.text
        if not step.branch:
            raise ValueError(f"step {step.number}: expected a guarded return, got {cond!r}")
        if name == "ToBoolean" and cond == "_argument_ is a Boolean" and returned(step.branch) == "_argument_":
            body.extend(["if let Boolean(b) := argument {", "    return b;", "}"])
        elif name == "ToBoolean" and cond.startswith("_argument_ is one of "):
            items, last = cond.removeprefix("_argument_ is one of ").rsplit(", or ", 1)
            result = lookup(BOOL, returned(step.branch))
            for item in [*items.split(", "), last]:
                body.extend([f"if argument = {lookup(VALUES, item)} {{", f"    return {result};", "}"])
        elif name == "ToBoolean" and cond == f"{WEB_LABEL} {WEB_HOST}":
            if len(step.branch) != 1 or step.branch[0].text != HAS_SLOT:
                raise ValueError("unknown normative-optional web rule")
            result = lookup(BOOL, returned(step.branch[0].branch))
            body.extend(["if let Web(has_slot) := host {", "    if let Object(id) := argument {",
                         "        if has_slot(id) {", f"            return {result};", "        }", "    }", "}"])
        else:
            terms = []
            for test in cond.split(" and "):
                lhs, sep, rhs = test.partition(" is ")
                if not sep:
                    raise ValueError(f"step {step.number}: unsupported test {test!r}")
                terms.append(f"{lookup(tests, lhs)} == {lookup(tests, rhs)}")
            body.extend([f"if {' && '.join(terms)} {{", f"    return {lookup(results, returned(step.branch))};", "}"])
    body.append(lookup(results, returned(steps[-1:])))
    return definition(head, body)


def definition(head, lines):
    return "fn " + head + " {\n" + "".join(f"    {line}\n" for line in lines) + "}"


def operands(production):
    # Repeated nonterminals are distinguished by occurrence, as in a ? b : c.
    terms = [word for word in production.split(" : ")[1].split() if not word.startswith("`")]
    names = {1: ["arg"], 2: ["left", "right"], 3: ["condition", "yes", "no"]}[len(terms)]
    positions = {}
    for i, term in enumerate(terms):
        ordinal = ""
        if terms.count(term) > 1:
            ordinal = ["the first ", "the second "][terms[:i].count(term)]
        positions[f"{ordinal}|{term}|"] = names[i]
    return positions


def expression(algorithm, steps):
    """Resolve each occurrence and distinguish Evaluation, reads and pure terms."""
    args = operands(algorithm.production)
    name = PRODUCTIONS[algorithm.clause][algorithm.production]
    uses_host = False

    def block(steps, scope):
        def var(token, kind):
            actual = lookup(scope, token)
            if actual.kind != kind:
                raise ValueError(f"{token} is a {actual.kind}, expected {kind}")
            return actual.code

        def term(text):
            nonlocal uses_host
            if text in BOOL:
                return Pure(BOOL[text], "bool")
            if text in VALUES:
                return Pure(VALUES[text], "value")
            if text in scope:
                return scope[text]
            if text.startswith("? Evaluation of "):
                return Evaluate(lookup(args, text.removeprefix("? Evaluation of ")))
            if m := re.fullmatch(r"\? GetValue\((_.+_)\)", text):
                return GetValue(var(m[1], "reference or value"))
            if m := re.fullmatch(r"ToBoolean\((.+)\)", text):
                uses_host = True
                arg = term(m[1])
                if arg.kind != "value":
                    raise ValueError(f"expected a value in {text}")
                if isinstance(arg, GetValue):
                    return GetValue(arg.reference, to_boolean=True)
                return Pure(f"host.to_boolean({arg.code})", "bool")
            if m := re.fullmatch(r"IsStrictlyEqual\((_.+_), (_.+_)\)", text):
                lhs, rhs = (var(token, "value") for token in m.groups())
                return Pure(f"{lhs}.is_strictly_equal({rhs})", "bool")
            raise ValueError(f"unsupported expression {text!r}")

        def guard(text):
            if m := re.fullmatch(r"(_.+_) is either (.+) or (.+)", text):
                x = var(m[1], "value")
                return f"{x} == {lookup(VALUES, m[2])} || {x} == {lookup(VALUES, m[3])}"
            if m := re.fullmatch(r"(_.+_) is neither (.+) nor (.+)", text):
                x = var(m[1], "value")
                return f"! ({x} == {lookup(VALUES, m[2])} || {x} == {lookup(VALUES, m[3])})"
            test, sep, bit = text.rpartition(" is ")
            if not sep:
                raise ValueError(f"unsupported guard {text!r}")
            expr = term(test)
            if not isinstance(expr, Pure) or expr.kind != "bool":
                raise ValueError(f"expected a pure Boolean test in {text}")
            return expr.code if lookup(BOOL, bit) == "true" else f"! {expr.code}"

        body = []
        for i, step in enumerate(steps):
            text = step.text
            rest = steps[i + 1:]
            try:
                if step.branch:
                    body.append(Branch(step.number, guard(text), block(step.branch, scope.copy()), block(rest, scope.copy())))
                    return tuple(body)
                if m := re.fullmatch(r"Let (_[a-zA-Z]+_) be (.+)", text):
                    local = re.sub(r"[A-Z]", lambda m: "_" + m[0].lower(), m[1][1:-1])
                    if m[1] in scope or local in args.values() or local in ("host", "s"):
                        raise ValueError(f"duplicate binding {local}")
                    expr = term(m[2])
                    scope[m[1]] = Pure(local, expr.kind)
                    body.append(Bind(step.number, local, expr))
                elif text.startswith("Perform "):
                    expr = term(text.removeprefix("Perform "))
                    if not isinstance(expr, GetValue) or expr.to_boolean:
                        raise ValueError("expected a read action")
                    body.append(Bind(step.number, None, expr))
                elif text.startswith("Return ") and not rest:
                    expr = term(text.removeprefix("Return "))
                    if expr.kind == "reference or value":
                        raise ValueError("cannot return a reference")
                    if isinstance(expr, GetValue) and expr.to_boolean:
                        raise ValueError("unexpected conversion of a read in a return")
                    body.append(Return(step.number, expr))
                    return tuple(body)
                else:
                    raise ValueError(f"unexpected step {text!r}")
            except ValueError as err:
                raise ValueError(f"step {step.number}: {err}") from err
        raise ValueError("missing return")

    body = block(steps, {})
    form = Form(name, tuple(args.values()), uses_host, body)
    owner = "Host" if form.host else "Operand"
    code = definition(f"{owner}::{name}<S>({form.parameters('Operand<S>')}) → Eval<S, Value>", direct(body))
    return code, form


def syntax(forms):
    """Keep a constructor, an interpreter clause and its rewrite rule together."""
    variants = ["    Input(key: A),", "    Literal(v: Value),"]
    arms = ["    Input(key) => input(key),", "    Literal(v) => Operand::literal(v),"]
    equations = []
    for form in forms:
        names = form.operands
        method = form.name
        variant = form.variant
        fields = ", ".join(f"{name}: JSExpr<A>" for name in names)
        variants.append(f"    {variant}({fields}),")
        args = ", ".join(names)
        ignored = ", ".join("_" for _ in names)
        arms.append(f"    {variant}({ignored}) with ({args}) => {form.call(names)},")
        variables = ["a", "b", "c"][:len(names)]
        inputs = ", ".join(variables)
        action = form.call([f"{v}.operand(host, input)" for v in variables])
        equations.append(f"""theorem JSExpr::{method}_operand<A, S>({inputs}: JSExpr<A>, host: Host, input: A → Operand<S>):
    {variant}({inputs}).operand(host, input) =
    {action}
{{
    Refl()
}}""")
    tree = "\n".join(["// Expression trees with caller-supplied inputs and literal values.",
                      "inductive JSExpr<A> {", *variants, "}"])
    head = "JSExpr::operand<A, S>(e: JSExpr<A>, host: Host, input: A → Operand<S>) → Operand<S>"
    interpreter = definition(head, ["match e {", *arms, "}"])
    evaluate = """fn JSExpr::eval<A, S>(e: JSExpr<A>, host: Host, input: A → Operand<S>) → Eval<S, Value> {
    e.operand(host, input).read()
}"""
    return "\n\n".join([tree, interpreter, evaluate, *equations])


def translate(snapshot, corrections=CORRECTIONS):
    return generate(read_algorithms(snapshot), corrections)[OUTPUT]


def emit(algorithm):
    try:
        if strict_model.selected(algorithm):
            return strict_model.definition(algorithm), None
        if algorithm.clause in REALM_HEADERS:
            return realm_model.operation(algorithm), None
        if algorithm.clause in statement_schema.HEADERS:
            return statement_model.read(algorithm).code, None
        if algorithm.clause in generator_schema.HEADERS:
            return generator_model.read(algorithm).code, None
        if algorithm.clause in iterator_schema.HEADERS:
            return iterator_model.read(algorithm).code, None
        if algorithm.clause in arguments_schema.INTERNAL:
            return arguments_methods.read(algorithm).code, None
        if algorithm.clause in arguments_schema.HEADERS:
            return arguments_model.lower(arguments_model.read(algorithm)), None
        if algorithm.clause in builtin_schema.HEADERS:
            return builtin_model.read(algorithm).code, None
        if algorithm.clause in closure_schema.HEADERS:
            return closure_model.emit(algorithm), None
        if algorithm.clause in CREATION_HEADERS:
            return creation_model.operation(algorithm), None
        if algorithm.clause in CONSTRUCTOR_HEADERS:
            return constructor_model.operation(algorithm), None
        if algorithm.clause in BITWISE_HEADERS:
            return bitwise_model.operation(algorithm), None
        if algorithm.clause in SHIFT_HEADERS:
            return shift_model.operation(algorithm), None
        if algorithm.clause in PARTIAL_HEADERS:
            return partial_arithmetic.operation(algorithm), None
        if algorithm.clause in ARITHMETIC_HEADERS:
            return arithmetic_model.operation(algorithm), None
        if algorithm.clause in FORMAT_HEADERS:
            return radix_model.operation(algorithm), None
        if algorithm.clause in REFLECT_METHODS:
            return reflect_emit.definition(algorithm.clause, reflect_model.read(algorithm)), None
        if algorithm.clause == LIST_FROM_ARRAY:
            return list_emit.definition(list_model.read(algorithm).plan), None
        if algorithm.clause == PROXY_GET:
            return proxy_get_emit.definition(proxy_get_model.read(algorithm)), None
        if algorithm.clause == PROXY_KEYS:
            return proxy_emit.definition(proxy_model.read(algorithm)), None
        if family := syntax_families.BY_CLAUSE.get(algorithm.clause):
            return family.model.read(algorithm)[0].emit(), None
        if algorithm.clause in FUNCTION_LABELS:
            return function_emit.definition(algorithm.clause, function_model.read(algorithm).plan), None
        if algorithm.clause in ENUMERABLE_OPS:
            return enumeration_emit.definition(algorithm.clause, enumeration_model.read(algorithm).plan), None
        if algorithm.clause in PUBLIC_KEYS:
            return entries_emit.definition(algorithm.clause, entries_model.read(algorithm).plan), None
        if algorithm.clause in ARRAY_METHODS:
            return array_emit.definition(algorithm.clause, array_model.read(algorithm).plan), None
        if algorithm.clause in KEY_HEADERS:
            return key_order_emit.definition(algorithm.clause, key_order_model.read(algorithm)), None
        if algorithm.clause in BATCH_ENTRY:
            return batch_emit.definition(algorithm.clause, batch_model.read(algorithm).plan), None
        if algorithm.clause in LOOKUP_ENTRY:
            return display_emit.definition(algorithm.clause, display_model.read(algorithm).plan), None
        if algorithm.clause in WRITE_ENTRY:
            return write_emit.definition(algorithm.clause, write_model.read(algorithm).plan), None
        if algorithm.clause in DEFINE_RULES:
            return define_emit.definition(algorithm.clause, define_model.read(algorithm).plan), None
        if algorithm.clause in DESCRIPTOR_RULES:
            return descriptor_model.definition(algorithm.clause, descriptor_model.read(algorithm)), None
        if algorithm.clause in INDEX_KEYS:
            return typed_key_emit.definition(algorithm.clause, typed_key.read(algorithm).plan), None
        if algorithm.clause in TYPED_ELEMENT_OPS:
            return typed_index_emit.definition(algorithm.clause, typed_index.read(algorithm).plan), None
        if algorithm.clause in TYPED_CONSTRUCTION:
            return typed_create_emit.definition(algorithm.clause, typed_create.read(algorithm).plan), None
        if algorithm.clause in TYPED_VIEWS:
            return typed_emit.definition(algorithm.clause, typed_views.read(algorithm).plan), None
        if algorithm.clause in VIEW_HEADERS:
            return view_model.operation(algorithm), None
        if algorithm.clause in BUFFER_HEADERS:
            return buffer_model.operation(algorithm), None
        if algorithm.clause in RAW_HEADERS:
            return raw_model.operation(algorithm), None
        if algorithm.clause in ELEMENT_HEADERS:
            return element_model.operation(algorithm), None
        if algorithm.clause in ROUNDING_HEADERS:
            return rounding_model.operation(algorithm), None
        if algorithm.clause in NUMBER_WIDTH_HEADERS:
            return number_width.operation(algorithm), None
        if algorithm.clause in WIDTH_HEADERS:
            return bigint_model.narrow(algorithm), None
        if algorithm.clause in BIGINT_HEADERS:
            return bigint_model.operation(algorithm), None
        if algorithm.clause in UNBOX_HEADERS:
            return receiver_model.operation(algorithm), None
        if algorithm.clause in PREDICATE_HEADERS:
            return predicate_model.operation(algorithm), None
        if algorithm.clause in SIZE_HEADERS:
            return size_model.operation(algorithm), None
        if algorithm.clause in INDEX_HEADERS:
            return index_model.operation(algorithm), None
        if algorithm.clause in UNICODE_HEADERS:
            return unicode_model.operation(algorithm), None
        if algorithm.clause in VISIT_HEADERS:
            return visit_model.read(algorithm).emit(), None
        if algorithm.clause in COLLECTION_HEADERS:
            return collections_model.operation(algorithm), None
        if algorithm.clause in ORDER_HEADERS or algorithm.name in ORDER_OPERATORS:
            return order.operation(algorithm), None
        if algorithm.clause == LOOSE:
            return loose.comparison(algorithm, WEB_HOST), None
        if algorithm.name in ("==", "!="):
            return loose.evaluation(algorithm), None
        if algorithm.clause in (RESOLVE, MAKE_PRIVATE, MEMBER, RELATIONAL):
            return property_access(algorithm), None
        if algorithm.clause in THIS_HEADERS or algorithm.clause in (MAKE_SUPER, SUPER):
            return super_access(algorithm), None
        if algorithm.clause == TYPEOF:
            return type_of(algorithm, TAGS, WEB_HOST), None
        if algorithm.clause == DELETE:
            return delete(algorithm), None
        if algorithm.clause == PROMOTE:
            return promotion_model.emit(algorithm), None
        if algorithm.name in ("IsCallable", "IsConstructor"):
            return callable_test(algorithm), None
        if algorithm.clause == ASSIGNMENT:
            return assignment(algorithm, VALUES).emit(), None
        if algorithm.clause in PRIVATE_HEADERS:
            return private_operation(algorithm), None
        if algorithm.clause in CLASS_HEADERS:
            return instance_operation(algorithm), None
        if algorithm.clause in EXT_HEADERS:
            return extensibility(algorithm), None
        if algorithm.clause in OBJECT_HEADERS:
            return ordinary(algorithm), None
        if algorithm.clause in NUMBER_HEADERS:
            return numeric_operation(algorithm), None
        if algorithm.clause in CONVERSION_HEADERS:
            return conversion(algorithm), None
        if algorithm.clause in REFERENCE_HEADERS:
            return reference(algorithm), None
        if algorithm.clause == BLOCK_INIT:
            return block_model.emit(algorithm), None
        if algorithm.clause in DECLARATIVE_HEADERS:
            return declarative.emit(algorithm), None
        if algorithm.clause in MODULE_HEADERS:
            return module_model.emit(algorithm), None
        if algorithm.clause in namespace_schema.ACCESS:
            return namespace_access.emit(algorithm), None
        if algorithm.clause in namespace_schema.HEADERS:
            return namespace_model.emit(algorithm), None
        if algorithm.clause == module_schema.PARSE:
            return parse_module_model.emit(algorithm), None
        if algorithm.clause in module_schema.ENUMERATORS:
            return module_names_model.emit(algorithm), None
        if algorithm.clause in module_schema.RESOLVERS:
            return resolve_model.emit(algorithm), None
        if algorithm.clause in module_schema.REQUESTS:
            return request_model.emit(algorithm), None
        if algorithm.clause in ACCESS_HEADERS:
            return access(algorithm), None
        if algorithm.clause in BINDING_HEADERS:
            return binding(algorithm), None
        steps = parse(algorithm.bind_parameters())
        if algorithm.production:
            return expression(algorithm, steps)
        return pure(algorithm.name, steps), None
    except ValueError as err:
        raise ValueError(f"{algorithm.label}: {err}") from err


def destination(algorithm):
    if strict_model.selected(algorithm):
        return strict_model.RULES
    if algorithm.clause in BITWISE_HEADERS:
        return BIGINT_BITWISE
    if algorithm.clause in SHIFT_HEADERS:
        return BIGINT_SHIFTS
    if algorithm.clause in PARTIAL_HEADERS:
        return BIGINT_PARTIAL
    if algorithm.clause in ARITHMETIC_HEADERS:
        return BIGINT_ARITHMETIC
    if algorithm.clause in FORMAT_HEADERS:
        return BIGINT_TEXT
    if algorithm.clause in REFLECT_METHODS:
        return REFLECT
    if algorithm.clause == LIST_FROM_ARRAY:
        return ARRAY_LIKE
    if algorithm.clause == PROXY_GET:
        return PROXY_LOOKUP
    if algorithm.clause == PROXY_KEYS:
        return PROXY_OWN
    if family := syntax_families.BY_CLAUSE.get(algorithm.clause):
        return family.model.RULES
    if algorithm.clause in FUNCTION_LABELS:
        return FUNCTION_PROPERTIES
    if algorithm.clause in ENUMERABLE_OPS:
        return ENUMERATION
    if algorithm.clause in PUBLIC_KEYS:
        return KEY_ARRAYS
    if algorithm.clause in ARRAY_METHODS:
        return ARRAY_OPERATIONS
    if algorithm.clause in KEY_HEADERS:
        return KEY_ORDER
    if algorithm.clause in BATCH_ENTRY:
        return ALL_DESCRIPTORS if algorithm.clause == GET_DESCRIPTORS else BATCH
    if algorithm.clause in LOOKUP_ENTRY:
        return PUBLIC_LOOKUP
    if algorithm.clause in WRITE_ENTRY:
        return PUBLIC_DEFINE
    if algorithm.clause in DEFINE_RULES:
        return DEFINE_SOURCE
    if algorithm.clause in DESCRIPTOR_RULES:
        return DESCRIPTOR_SOURCE
    if algorithm.clause == ORDINARY_OWN:
        return OWN_LOOKUP
    if algorithm.clause in (INDEX_OWN, INDEX_DEFINE, INDEX_DELETE):
        return TYPED_OWN
    if algorithm.clause in INDEX_KEYS:
        return CANONICAL_SOURCE if algorithm.clause == CANONICAL else TYPED_METHODS
    if algorithm.clause in TYPED_ELEMENT_OPS:
        return TYPED_ELEMENTS
    if algorithm.clause in TYPED_CONSTRUCTION:
        return TYPED_CREATION
    if algorithm.clause in TYPED_VIEWS:
        return TYPED_WITNESS if algorithm.clause in TYPED_RECORDS else TYPED_GETTERS
    if algorithm.clause in VIEW_METHODS:
        return VIEW_BUILTINS
    if algorithm.clause in VIEW_VALUES:
        return VIEW_IO
    if algorithm.clause in VIEW_HEADERS:
        return VIEW_WITNESS if algorithm.clause in VIEW_RECORDS else VIEW_GETTERS
    if algorithm.clause in BUFFER_HEADERS:
        return BUFFER
    if algorithm.clause in RAW_HEADERS:
        return RAW_BYTES
    if algorithm.clause in ELEMENT_HEADERS:
        return TYPED_ARRAY
    if algorithm.clause in ROUNDING_HEADERS:
        return MATH_ROUND
    if algorithm.clause in NUMBER_WIDTH_HEADERS:
        return NUMBER_WIDTH
    if algorithm.clause in WIDTH_HEADERS:
        return BIGINT_WIDTH
    if algorithm.clause in BIGINT_HEADERS:
        return BIGINT_CONVERSIONS
    if algorithm.clause in CONSTRUCTOR_HEADERS:
        return CONSTRUCTORS
    if algorithm.clause in CREATION_HEADERS:
        return CREATION
    if algorithm.clause in REALM_HEADERS:
        return REALMS
    if algorithm.clause in UNBOX_HEADERS:
        return UNBOX
    if algorithm.clause in PREDICATE_HEADERS:
        return PREDICATES
    if algorithm.clause in SIZE_HEADERS:
        return LENGTHS
    if algorithm.clause in INDEX_HEADERS:
        return POSITION if algorithm.clause == TO_INTEGER else STRING_ACCESS
    if algorithm.clause in UTF16_HEADERS:
        return ENCODING
    if algorithm.clause in POINT_HEADERS or algorithm.name == unicode_model.REPAIR:
        return CODE_POINTS
    if algorithm.clause in UNICODE_HEADERS:
        return WELL_FORMED
    if algorithm.clause in VISIT_HEADERS:
        return VISITS
    if algorithm.clause in COLLECTION_HEADERS:
        return COLLECTIONS
    if algorithm.clause in ORDER_HEADERS or algorithm.name in ORDER_OPERATORS:
        return ORDER
    if algorithm.clause == LOOSE or algorithm.name in ("==", "!="):
        return LOOSE_OPERATIONS
    if algorithm.clause == RESOLVE:
        return PRIVATE_LOOKUP
    if algorithm.clause in (MAKE_PRIVATE, MEMBER, RELATIONAL):
        return PROPERTY_ACCESS
    if algorithm.clause in (MAKE_SUPER, SUPER):
        return SUPER_ACCESS
    if algorithm.clause in THIS_HEADERS:
        return BINDINGS
    if algorithm.clause in PRIVATE_HEADERS:
        return PRIVATE_ELEMENTS
    if algorithm.clause in CLASS_HEADERS:
        return INSTANCES
    if algorithm.clause in EXT_HEADERS:
        return EXTENSIBILITY
    if algorithm.clause in OBJECT_HEADERS:
        return ORDINARY
    if algorithm.clause in NUMBER_HEADERS:
        return NUMBER_OPERATIONS
    if algorithm.clause in CONVERSION_HEADERS:
        return REFERENCES if algorithm.name in ("ToObject", "GetV") else CONVERSIONS
    if algorithm.clause in REFERENCE_HEADERS or algorithm.clause in (TYPEOF, DELETE):
        return REFERENCES
    if algorithm.clause in (IS_CTOR, PROMOTE):
        return PROMOTION
    if algorithm.clause in statement_schema.HEADERS:
        if algorithm.clause in statement_schema.DECLARATIONS:
            return DECLARATION_STEPS
        return STATEMENT_BLOCKS if algorithm.production == statement_schema.NONEMPTY else STATEMENTS
    if algorithm.clause in generator_schema.HEADERS:
        if algorithm.clause == generator_schema.BODY:
            return GENERATOR_BODY
        if algorithm.clause == generator_schema.START:
            return GENERATOR_START
        if algorithm.clause == generator_schema.STRING:
            return STRING_ITERATOR
        if algorithm.clause == generator_schema.YIELD:
            return GENERATOR_YIELD
        return GENERATOR_METHODS if algorithm.clause in generator_schema.METHODS else GENERATORS
    if algorithm.clause in iterator_schema.HEADERS:
        return ITERATORS
    if algorithm.clause in arguments_schema.INTERNAL:
        return ARGUMENT_METHODS
    if algorithm.clause in arguments_schema.HEADERS:
        return ARGUMENT_OBJECTS
    if algorithm.clause in builtin_schema.HEADERS:
        return BUILTINS
    if algorithm.clause in closure_schema.HEADERS:
        return CLOSURES
    if algorithm.clause == BLOCK_INIT:
        return BLOCK_CODE
    if algorithm.clause in DECLARATIVE_HEADERS:
        return DECLARATIVE
    if algorithm.clause in MODULE_HEADERS:
        return MODULE_BINDINGS
    if algorithm.clause in module_schema.REQUESTS:
        return MODULE_REQUESTS
    if algorithm.clause in namespace_schema.ACCESS:
        return MODULE_ACCESS
    if algorithm.clause in namespace_schema.HEADERS:
        return MODULE_OBJECT
    if algorithm.clause == module_schema.PARSE:
        return MODULE_PARSE
    if algorithm.clause in module_schema.ENUMERATORS:
        return MODULE_NAMES
    if algorithm.clause in module_schema.RESOLVERS:
        return MODULE_RESOLUTION
    if algorithm.clause in ACCESS_HEADERS:
        return BINDING_ACCESS
    if algorithm.clause in BINDING_HEADERS:
        return BINDINGS
    return OUTPUT


def generate(algorithms, corrections=CORRECTIONS):
    notice = f"""// Translated from tc39/ecma262@{REVISION}, spec.html.
// © 2026 Ecma International. See LICENSE-ECMA. Regenerate with scripts/ecma-import/translate.py --write.
"""
    files = {path: [notice + "import self::" + module + ";"] for path, module in
             ((OUTPUT, "references"), (ORDINARY, "descriptors"), (REFERENCES, "records"),
              (DECLARATIVE, "declarative_inputs"), (MODULE_BINDINGS, "module_record_inputs"),
              (MODULE_REQUESTS, "values"), (MODULE_RESOLUTION, "module_graph"), (MODULE_PARSE, "module_syntax"),
              (MODULE_NAMES, "module_name_inputs"), (MODULE_OBJECT, "module_object_inputs"),
              (MODULE_ACCESS, "module_access_inputs"),
              (BLOCK_CODE, "block_inputs"),
              (BINDINGS, "algorithms"), (BINDING_ACCESS, "binding_access_inputs"),
              (CONVERSIONS, "coercion"), (NUMBER_OPERATIONS, "number_data"),
              (SUPER_ACCESS, "super_scope"), (LOOSE_OPERATIONS, "loose_data"), (LOOSE_UNFOLD, "loose_spec"),
              (PROMOTION, "promotion_inputs"), (BUILTINS, "builtin_inputs"), (ARGUMENT_OBJECTS, "arguments_inputs"),
              (ARGUMENT_METHODS, "arguments_runtime"), (ITERATORS, "iterator_inputs"), (GENERATORS, "generator_start"),
              (GENERATOR_BODY, "generator_call"), (STATEMENTS, "statement_inputs"),
              (STATEMENT_BLOCKS, "statement_scope"), (DECLARATION_STEPS, "declaration_inputs"),
              (GENERATOR_START, "generator_activation"), (GENERATOR_YIELD, "generator_list"), (GENERATOR_METHODS, "generator_execute"),
              (STRING_ITERATOR, "generator_substring"),
              (CLOSURES, "closure_inputs"), (REALMS, "realm_data"), (CREATION, "creation_data"), (CONSTRUCTORS, "constructor_data"), (BIGINT_CONVERSIONS, "order"),
              (BIGINT_ARITHMETIC, "values"), (BIGINT_PARTIAL, "records"), (BIGINT_SHIFTS, "values"),
              (BIGINT_BITWISE, "bigint_bits_kernel"), (BIGINT_TEXT, "radix_data"),
              (TYPED_ARRAY, "element_data"), (RAW_BYTES, "raw_float"), (BUFFER, "buffer_data"),
              (VIEW_WITNESS, "view_data"), (VIEW_GETTERS, "view_state"),
              (TYPED_WITNESS, "typed_view"), (TYPED_GETTERS, "view_objects"), (TYPED_CREATION, "typed_creator"),
              (TYPED_ELEMENTS, "typed_storage"), (CANONICAL_SOURCE, "numbers"), (TYPED_METHODS, "typed_target"),
              (DESCRIPTOR_SOURCE, "partial_descriptor"), (DEFINE_SOURCE, "define_data"), (PUBLIC_DEFINE, "define_inputs"),
              (PUBLIC_LOOKUP, "display_inputs"), (BATCH, "batch_inputs"), (ALL_DESCRIPTORS, "batch_inputs"),
              (KEY_ORDER, "key_order_inputs"), (ARRAY_OPERATIONS, "array_inputs"),
              (FUNCTION_PROPERTIES, "function_inputs"),
              *((f.model.RULES, f.inputs) for f in syntax_families.FAMILIES),
              (strict_model.RULES, "strict_code"),
              (KEY_ARRAYS, "array_factory"), (ENUMERATION, "enum_inputs"),
              (ARRAY_LIKE, "list_inputs"), (PROXY_OWN, "proxy_inputs"), (PROXY_LOOKUP, "extensibility"),
              (REFLECT, "conversions"), (OWN_LOOKUP, "ordinary_slots"), (TYPED_OWN, "typed_slots"),
              (VIEW_IO, "view_store"), (VIEW_BUILTINS, "view_access"),
              (MATH_ROUND, "rounding_data"),
              (NUMBER_WIDTH, "number_bits"), (BIGINT_WIDTH, "bigint_bits"),
              (UNBOX, "primitive_slots"), (PREDICATES, "integral_number"),
              (POSITION, "truncation"), (STRING_ACCESS, "string_offsets"), (LENGTHS, "size_data"),
              (ENCODING, "unicode_data"), (CODE_POINTS, "encoding"), (WELL_FORMED, "conversions"),
              (ORDER, "numbers"), (COLLECTIONS, "collection_data"), (VISITS, "traversal_data"),
              (PRIVATE_ELEMENTS, "private_data"), (PRIVATE_LOOKUP, "private_data"),
              (PROPERTY_ACCESS, "private_scope"), (INSTANCES, "class_data"), (EXTENSIBILITY, "proxy_data"))}
    for path in (PROPERTY_ACCESS, SUPER_ACCESS):
        files[path][0] += "\nimport self::directive_rules;"
    files[PROXY_LOOKUP][0] += "\nimport self::display_inputs;\nimport self::define_property;\nimport self::public_define;"
    files[TYPED_OWN][0] += "\nimport self::property_store;"
    files[BIGINT_PARTIAL][0] += "\nimport self::truncation;"
    files[BIGINT_CONVERSIONS][0] += "\nimport self::integral_number;"
    files[WELL_FORMED][0] += "\nimport self::repair_laws;"
    requests = {a.request_records for a in algorithms if a.clause in module_schema.REQUESTS}
    if requests:
        if len(requests) != 1:
            raise ValueError("inconsistent module request tables")
        files[MODULE_REQUESTS].append(module_schema.records(requests.pop()))
    tables = {a.elements for a in algorithms if a.clause in ELEMENT_TABLE_USERS}
    if tables:
        if len(tables) != 1:
            raise ValueError("inconsistent TypedArray tables")
        files[TYPED_ARRAY].append(element_model.table(tables.pop()))
    parts = files[OUTPUT]
    dispatch = False
    assignment_rhs = False
    forms = []
    updated = correct(algorithms, corrections)
    for raw, algorithm in zip(algorithms, updated, strict=True):
        code, form = emit(algorithm)
        if form:
            forms.append(form)
        if algorithm.name in COMPARISONS and not dispatch:
            parts.append("// Shared by SameValue, SameValueZero and IsStrictlyEqual.\n" + DISPATCH)
            dispatch = True
        if algorithm.clause == ASSIGNMENT and not assignment_rhs:
            parts.append("// Shared by the simple and logical assignments.\n" + RIGHT)
            assignment_rhs = True
        notes = [f"// ECMA-262 #{algorithm.clause}"]
        if algorithm.production:
            notes.append(f"// {algorithm.production}")
        for fix in corrections:
            if (fix.clause, fix.production) == algorithm.key:
                notes.append(f"// Correction: {fix.reason}")
        files[destination(algorithm)].append("\n".join(notes + [code]))
        if algorithm.name == unicode_model.REPAIR:
            files[WELL_FORMED].append("\n".join(notes + [unicode_model.clean()]))
        if algorithm.clause == LOOSE:
            equations = loose_unfold.generate(raw, algorithm, WEB_HOST)
            files[LOOSE_UNFOLD].append("\n".join(notes + [equations]))
    if forms:
        parts.append(syntax(forms))
    generated = {path: "\n\n".join(blocks) + "\n" for path, blocks in files.items()}
    for family in syntax_families.FAMILIES:
        model = family.model
        rules = [a for a in updated if a.clause in family.grammar.METHOD]
        if rules:
            generated[model.OUTPUT] = (notice + f"import self::{model.RULES.stem};\n\n"
                                       + model.dispatch(rules) + "\n")
    if all(f.model.OUTPUT in generated for f in syntax_families.FAMILIES
           if f.key in ("bindings", "scopes", "constants", "expressions")):
        generated[syntax_forms.OUTPUT] = (notice + "import self::phrase;\n\n"
                                          + syntax_forms.functions() + "\n")
    if syntax_forms.OUTPUT in generated and entry_model.OUTPUT in generated:
        generated[module_forms.OUTPUT] = (notice + "import self::module_text;\nimport self::syntax_forms;\n\n"
                                          + module_forms.functions() + "\n")
        generated[module_forms.LAWS] = (notice + "import self::module_forms;\nimport self::module_text_scope;\n\n"
                                        + module_forms.laws() + "\n")
    if any(a.lexical is not None for a in updated):
        tests = lexical_model.shared(updated)
        generated[lexical_model.OUTPUT] = (notice + "import self::lexical_inputs;\n\n"
                                           + lexical_model.functions(tests) + "\n")
    if any(a.restrictions is not None for a in updated):
        tests = reserved_model.shared(updated)
        generated[reserved_model.OUTPUT] = (notice + "import self::reserved_inputs;\n\n"
                                            + reserved_model.functions(tests) + "\n")
    if any(a.characters for a in updated):
        chars = identifier_checks.shared(updated)
        generated[identifier_checks.OUTPUT] = (notice + "import self::identifiers;\nimport self::identifier_unicode;\n\n"
                                              + identifier_checks.types() + "\n\n"
                                              + identifier_checks.functions(chars) + "\n")
    if any(a.strings for a in updated):
        strings = sv_model.shared(updated)
        for file, dep in ((sv_model.TABLES, "string_literal_inputs"), (sv_model.OUTPUT, "string_bounds")):
            generated[file] = notice + f"import self::{dep};\n\n" + sv_model.functions(strings, file) + "\n"
    if any(a.digits for a in updated):
        digits = digit_model.shared(updated)
        generated[digit_model.OUTPUT] = (notice + "import self::values;\n\n" + digit_model.types() + "\n\n"
                                         + digit_model.functions(digits) + "\n")
    modes = [a for a in updated if a.clause == strict_schema.IS_STRICT]
    if modes:
        mode, = modes
        generated[conflict_model.OUTPUT] = (notice + "import self::conflict_inputs;\n\n"
                                            + conflict_model.functions(mode.conflicts) + "\n")
        generated[module_error_model.OUTPUT] = (notice + "import self::module_text_scope;\n"
                                                "import self::module_attributes;\nimport self::identifier_restrictions;\n"
                                                "import self::lexical_inputs;\n\n"
                                                + module_error_model.functions(mode.module_errors) + "\n")
        generated[early_model.OUTPUT] = (notice + "import self::early_inputs;\n\n"
                                         + early_model.decisions(mode.early) + "\n")
        generated[asi_model.OUTPUT] = (notice + "import self::semicolon_inputs;\n\n"
                                       + asi_model.decisions(mode.semicolons) + "\n")
        generated[strict_model.MODE] = (notice + "import self::directive_inputs;\n\n"
                                        + strict_model.mode(mode.strictness) + "\n")
        generated[strict_model.OUTPUT] = (notice + "import self::directive_rules;\n\n"
                                          + strict_model.dispatch(updated) + "\n")
    generated[TRAVERSAL] = traversal(forms)
    return generated


def verify(files):
    for path, text in files.items():
        if path.read_bytes() != text.encode("utf-8"):
            raise ValueError(f"{path.name} is stale, review the source and regenerate with --write")


def snippets(algorithm, original):
    body, form = emit(algorithm)
    if algorithm.name in COMPARISONS:
        yield OUTPUT, DISPATCH
    if algorithm.clause == ASSIGNMENT:
        yield OUTPUT, RIGHT
    if algorithm.clause == strict_schema.IS_STRICT:
        yield strict_model.MODE, strict_model.mode(algorithm.strictness)
    yield destination(algorithm), body
    if algorithm.name == unicode_model.REPAIR:
        yield WELL_FORMED, unicode_model.clean()
    if algorithm.clause == LOOSE:
        yield LOOSE_UNFOLD, loose_unfold.generate(original, algorithm, WEB_HOST)
    if form:
        yield TRAVERSAL, form.congruence()


def explain(name, algorithms, corrections, generated):
    if name == "ModuleRequestRecords":
        definitions, = {a.request_records for a in algorithms if a.clause in module_schema.REQUESTS}
        body = module_schema.records(definitions)
        line = 1 + generated[MODULE_REQUESTS].count("\n", 0, generated[MODULE_REQUESTS].index(body))
        sources = [f"#{k}  " + ", ".join(f"[[{field}]] {ty}" for field, ty in fields)
                   for k, (_, fields) in module_schema.TABLES.items()]
        return "\n".join(sources) + f"\n\n{MODULE_REQUESTS.name}:{line}\n{body}"
    if name == "StringValues":
        rules = sv_model.shared(algorithms)
        parts = ["SV, escape values and StringLiteral early errors"]
        for file in (sv_model.TABLES, sv_model.OUTPUT):
            body = sv_model.functions(rules, file)
            line = 1 + generated[file].count("\n", 0, generated[file].index(body))
            parts.append(f"{file.name}:{line}\n{body}")
        return "\n\n".join(parts)
    if name in ("IdentifierRestrictions", "IdentifierCharacters", "DigitValues", "ParameterEarlyErrors",
                "AutomaticSemicolonInsertion", "LexicalEarlyErrors", "ScopeEarlyErrors", "ModuleEarlyErrors"):
        if name == "LexicalEarlyErrors":
            body = lexical_model.functions(lexical_model.shared(algorithms))
            path = lexical_model.OUTPUT
            label = "LexicalDeclaration and LexicalBinding early errors"
        elif name == "IdentifierRestrictions":
            body = reserved_model.functions(reserved_model.shared(algorithms))
            path = reserved_model.OUTPUT
            label = "ReservedWord and identifier early errors"
        elif name == "IdentifierCharacters":
            body = identifier_checks.functions(identifier_checks.shared(algorithms))
            path = identifier_checks.OUTPUT
            label = "Identifier characters and escape early errors"
        elif name == "DigitValues":
            body = digit_model.functions(digit_model.shared(algorithms))
            path = digit_model.OUTPUT
            label = "Mathematical values of digits and hexadecimal escapes"
        else:
            strict, = (a for a in algorithms if a.clause == strict_schema.IS_STRICT)
            if name == "ScopeEarlyErrors":
                body = conflict_model.functions(strict.conflicts)
                path = conflict_model.OUTPUT
                label = "Scope early errors on declared names and bindings"
            elif name == "ModuleEarlyErrors":
                body = module_error_model.functions(strict.module_errors)
                path = module_error_model.OUTPUT
                label = "Module early errors on names, bindings and attribute keys"
            elif name == "ParameterEarlyErrors":
                body = early_model.decisions(strict.early)
                path = early_model.OUTPUT
                label = "Parameter uniqueness and local directives"
            else:
                body = asi_model.decisions(strict.semicolons)
                path = asi_model.OUTPUT
                label = "#" + asi_schema.INSERT
        line = 1 + generated[path].count("\n", 0, generated[path].index(body))
        return f"{label}\n\n{path.name}:{line}\n{body}"
    if name.endswith(".ModuleSource") and name in module_forms.lookup():
        form = module_forms.lookup()[name]
        info = module_forms.fields(form)
        labels = ["StringLiteral" if i in info["literals"] else
                  "retained" if i in form.keep else "source only" for i in range(len(form.children))]
        fields = [f"{child} ({label})" for child, label in zip(form.children, labels, strict=True)]
        if form.comma:
            fields.append("trailing comma (source only)")
        parts = [f"{name}\n{form.alt.node} : {form.alt.rhs}\nChildren: {', '.join(fields) or 'none'}"]
        if info["projection"]:
            parts.append("Projection: " + info["projection"])
        for path, code in module_forms.blocks(form):
            line = 1 + generated[path].count("\n", 0, generated[path].index(code))
            parts.append(f"{path.name}:{line}\n{code}")
        return "\n\n".join(parts)
    if name.endswith(".Source") and name in syntax_forms.lookup():
        form = syntax_forms.lookup()[name]
        body = form.emit()
        path = syntax_forms.OUTPUT
        line = 1 + generated[path].count("\n", 0, generated[path].index(body))
        fields = ", ".join(f"{s} ({'retained' if i in form.keep else 'source only'})"
                           for i, s in enumerate(form.children))
        return f"{name}\n{form.alt.node} : {form.alt.rhs}\nChildren: {fields or 'none'}\n\n{path.name}:{line}\n{body}"
    if name in strict_schema.ALTERNATIVES:
        return "\n\n".join(explain(a.name, algorithms, corrections, generated) for a in algorithms
                           if strict_schema.METHOD.get(a.clause) == name)
    for node, i, site in strict_schema.routes():
        if site["target"] != name:
            continue
        if "delegate" in site:
            body = strict_schema.SHAPES[node][i]
            target = site["delegate"] + "[0,0]." + site["method"]
            return (f"{name}\n{node} : {body}\nImplicit delegation to |{site['delegate']}|\n\n"
                    + explain(target, algorithms, corrections, generated))
        name = site["rule"]
        break
    method = name.rsplit(".", 1)[-1]
    family = syntax_families.BY_METHOD.get(method)
    if family and name == method:
        return "\n\n".join(explain(a.name, algorithms, corrections, generated) for a in algorithms
                           if family.grammar.METHOD.get(a.clause) == name)
    matches = [a for a in algorithms if a.name == name]
    if family and not matches:
        schema, model = family.grammar, family.model
        for alt, sites in family.routes():
            if name == syntax_families.target(alt, method) and method not in sites:
                return (f"{name}\n{alt.node} : {alt.rhs}\n"
                        "No explicit definition or applicable chain in the selected grammar.")
            for site in sites.values():
                if name != site["target"]:
                    continue
                if "rule" in site:
                    # A single step can define multiple grammar alternatives.
                    return explain(site["rule"], algorithms, corrections, generated)
                rules = [a for a in algorithms if a.clause in schema.METHOD]
                fixes = [c for c in corrections if c.clause in schema.METHOD]
                parts = model.functions(correct(rules, fixes))
                path = model.OUTPUT
                body = parts[alt.node]
                line = 1 + generated[path].count("\n", 0, generated[path].index(body))
                return (f"{name}\n{getattr(alt, 'lhs', alt.node + ' :')} {alt.rhs}\n"
                        f"Implicit delegation to |{site['delegate']}|\n\n{path.name}:{line}\n{body}")
    if len(matches) != 1:
        names = ", ".join(repr(a.name) for a in algorithms)
        raise ValueError(f"expected a unique selected operation or operator, choose from {names}")
    original, = matches
    edits = [fix for fix in corrections if (fix.clause, fix.production) == original.key]
    sites = locate_edits([original], edits)
    updated, = correct([original], edits)
    contract = [original.header]
    if original.receiver:
        contract.append(f"for {RECEIVERS[original.clause]} {original.receiver}")
    lines = [f"#{original.clause}", *contract, "", SNAPSHOT.name]
    saved = source_map.saved_uses(updated)
    for i, (before, after) in enumerate(zip(original.steps, updated.steps)):
        if original.conversion and i == original.conversion.steps_before:
            for row in original.conversion.rows:
                body = "see algorithm below" if row.name == "String" else row.result
                lines.append(f"{row.type_line:3} | {row.name} → {body}")
                if fix := sites.get((original.key, row.name)):
                    lines.extend([f"    + {fix.after}", f"      {fix.reason}"])
        lines.append(f"{original.line(i):3} | {before}")
        if before != after:
            reason = sites[original.key, i].reason
            lines.extend([f"    + {after}", f"      {reason}"])
        if i in saved:
            lines.append("      " + source_map.explain_saved(saved[i]))
    for path, code in snippets(updated, original):
        number = generated[path].count("\n", 0, generated[path].index(code)) + 1
        lines.extend(["", f"{path.name}:{number}", code])
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, help="use the full upstream spec.html at the pinned revision")
    parser.add_argument("--inventory", action="store_true",
                        help="count non-example steps and check the design guide table (update it with --write)")
    parser.add_argument("--show", metavar="RULE", help="show source steps and generated code for e.g. '??' or Object.is")
    parser.add_argument("--source-map", action="store_true", help="print the JSON index of steps, calls and definitions")
    parser.add_argument("--uses", metavar="NAME", help="show every call to an operation and its input refinements")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true", help="verify the checked-in files (default)")
    mode.add_argument("--write", action="store_true", help="regenerate files instead of checking them")
    args = parser.parse_args()
    if args.source_map and (args.show is not None or args.uses is not None or args.inventory):
        parser.error("--source-map writes JSON and cannot be combined with other reports")
    if args.source:
        raw = args.source.read_bytes()
        snapshot = extract(raw)
    else:
        snapshot = pinned_snapshot()
    algorithms = read_algorithms(snapshot)
    generated = generate(algorithms, CORRECTIONS)
    declarations = contracts.capture(raw, algorithms) if args.source else contracts.pinned()
    generated[contracts.PATH] = declarations
    index = source_map.build(snapshot, declarations, algorithms, CORRECTIONS, generated, snippets)
    if args.source:
        source_map.verify_upstream(index, raw.decode("utf-8"))
    generated[catalogue.PATH] = catalogue.render(index)
    generated[width_notes.RELEASE] = width_notes.released(snapshot)
    if args.inventory:
        selected = tally(["\n".join(b) for a in algorithms for b in a.bodies()])
        total = inventory(raw.decode("utf-8") if args.source else snapshot)
        page = catalogue.GUIDE.read_text(encoding="utf-8")
        generated[catalogue.GUIDE] = catalogue.inventory_table(page, selected, total if args.source else None)
    report = explain(args.show, algorithms, CORRECTIONS, generated) if args.show is not None else None
    uses = source_map.uses(index, args.uses) if args.uses is not None else None
    if args.source:
        generated[SNAPSHOT] = snapshot
    if args.write:
        for path, text in generated.items():
            path.write_text(text, encoding="utf-8")
    else:
        verify(generated)
    if args.source_map:
        print(json.dumps(index, indent=2, ensure_ascii=False))
        return
    print(f"ECMA-262 {REVISION[:12]}: {len(algorithms)} algorithms, {len(CORRECTIONS)} corrections")
    counts = index["stats"]
    print(f"{counts['steps']} steps, {counts['tests']} tests, {counts['calls']} calls, "
          f"{counts['captured']} captured, {counts['saved']} saved result reads, "
          f"{counts['refinements']} input refinements ({counts['from_assertions']} using assertions)")
    if uses:
        print(uses)
    if report:
        print(report)
    if args.inventory:
        label = "full source" if args.source else "excerpt"
        print(f"{'source form':<16} {'selected':>8} {label:>12}")
        for tag in ["blocks", "steps", "Let", "If", "Return", "Set", "Perform", "Assert",
                    "Else", "For", "Repeat", "NOTE", "Append", "Remove", "Store", "Throw", "Suspend"]:
            print(f"{tag:<16} {selected[tag]:>8} {total[tag]:>12}")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError) as error:
        sys.exit(str(error))
