"""Offline importer tests. Build the release checker first for the correction test."""
from dataclasses import replace
import argparse
from html import unescape
import json
import re
from pathlib import Path
import shutil
import subprocess
from itertools import product
from tempfile import TemporaryDirectory
import unittest

import catalogue
import collection_probes
import unicode_model
import unicode_tree
import index_format
import memory_model
import memory_probes
import memory_tree
import race_model
import shared_allocation
import safe_notes
from tc39_proposal import HOST, LENGTH, RACES
import predicate_model
import predicate_tree
import receiver_tree
import declarative
import instantiation_grammar
import instantiation_model
import instantiation_tree
import promotion_model
import promotion_tree
from source import PROMOTION, IS_CTOR, PROMOTE
import closure_model
import builtin_model
import arguments_method_tree
import arguments_methods
import arguments_model
import arguments_schema
import arguments_tree
import iterator_schema
import iterator_model
import iterator_tree
import generator_schema
import statement_schema
import declaration_tree
import statement_model
import statement_tree
import export_tree
from source import DECLARATION_STEPS, STATEMENTS, STATEMENT_BLOCKS
import generator_start
import generator_model
import generator_tree
import generator_resume
import generator_resume_tree
import generator_yield
import string_iteration
import string_iteration_tree
from source import GENERATOR_BODY, GENERATOR_METHODS, GENERATOR_START, GENERATOR_YIELD, GENERATORS, ITERATORS, STRING_ITERATOR
import builtin_schema
import builtin_tree
import closure_schema
import closure_tree
from source import ARGUMENT_METHODS, ARGUMENT_OBJECTS, BUILTINS, CLOSURES, FUNCTION_TABLE, rows
import block_model
import block_tree
import binding_access_tree
import declarative_tree
from source import MODULE_BINDINGS, MODULE_HEADERS, MODULE_METHODS, MODULE_VALUE, CREATE_IMPORT
from source import BINDING_ACCESS, BLOCK_CODE, BLOCK_INIT, DECLARATIVE, DECLARATIVE_HEADERS, DECLARATIVE_METHODS, NEW_DECLARATIVE
import visit_model
import unicode_probes
import access_probes
import integer_probes
import bigentry_probes
import number_word_probes
import shell_probes
import radix_draft
import radix_probes
import decimal_probes
import radix_tree
from source import ALPHABET, BIGINT_TEXT, FORMAT_HEADERS, FORMAT, FORMAT_METHOD
import rounding_probes
import rounding_tree
import element_tree
import buffer_model
import shell_tests
import typed_view_probes
import typed_create_probes
import typed_receiver_probes
import reflect_id_probes
import typed_copy_probes
import typed_define_probes
import typed_create_tree
import typed_index_tree
import typed_key_tree
import descriptor_editions
import disposal
import disposal_tree
import draft_steps
import async_context
import async_tree
import module_exit
import module_model
import module_tree
import module_exit_tree
import resource_declaration
import resource_declaration_tree
import disposal_probes
import declaration_probes
import registration
import registration_tree
import resource_tests
import descriptor_tree
import display_tree
import tree_patterns
from source import HAS_OWN, OBJECT_HAS_OWN, PROTO_HAS_OWN, IS_ENUMERABLE, OWN_TESTS
import key_schema
import key_order_tree
import array_tree
import enumeration_tree
import function_tree
import parameter_grammar
import parameter_model
import bound_grammar
import bound_model
import constant_grammar
import expression_grammar
import expression_model
import expression_tree
import constant_model
import constant_tree
import part_grammar
import part_model
import part_tree
import scope_grammar
import scope_model
import scope_steps
import scope_tree
import syntax_families
import syntax_trees
import bound_tree
import identifier_grammar
import identifier_characters
import identifier_checks
import reserved_schema
import reserved_model
import lexical_cases
import lexical_probes
import conflict_cases
import conflict_probes
import lexical_model
import conflict_schema
import conflict_model
import syntax_forms
import lexical_schema
import unicode_id
import unicode_updates
import identifier_editions
import identifier_model
import identifier_tree
import digit_schema
import digit_model
import bound_draft
import parameter_tree
import strict_schema
import strict_model
import asi_schema
import asi_model
import early_schema
import early_model
import strict_tree
import function_model
import entries_tree
import list_tree
import proxy_tree
import proxy_get_tree
import proxy_get_model
from source import PROXY_LOOKUP, PROXY_GET
from source import ARRAY_LIKE, PROXY_OWN, ENUMERATION, FUNCTION_PROPERTIES
from source import ARRAY_FROM_LIST, GET_KEYS, KEY_ARRAYS, OWN_NAMES, OWN_SYMBOLS, PUBLIC_KEYS, REFLECT_KEYS
from source import ARRAY_CREATE, ARRAY_DEFINE, ARRAY_METHODS, ARRAY_OPERATIONS, ARRAY_SET_LENGTH
from source import KEY_HEADERS, KEY_ORDER, LIST_KEYS, SORT_KEYS
from source import ALL_DESCRIPTORS, BATCH, BATCH_ENTRY, COLLECT_DESCRIPTORS, DEFINE_PROPERTIES, GET_DESCRIPTORS, OBJECT_CREATE
from source import LOOKUP_ENTRY, FROM_DESCRIPTOR, LOOKUP_OBJECT, LOOKUP_REFLECT, PUBLIC_LOOKUP
import define_tree
import write_tree
import public_define_probes
import lookup_probes
import selfdefine_probes
import keyorder_probes
import ownkey_probes
import arguments_cases
import arguments_predictions
import arguments_probes
import iterator_probes
import generator_probes
import generator_entry_probes
import string_iterator_probes
import ownership_cases
import ownership_probes
import enumeration_probes
import directive_probes
import parameter_probes
import parameter_cases
import identifier_cases
import identifier_probes
import sweep_probes
import sweep_proofs
import sweep_observations
import clone_probes
import shrink_probes
from source import TO_DESCRIPTOR, DEFINE_OBJECT, DEFINE_REFLECT, DEFINE_THROW, WRITE_ENTRY, PUBLIC_DEFINE
from source import (DESC_ACCESS, DESC_DATA, DESC_GENERIC, DESC_COMPLETE, DESCRIPTORS, DESCRIPTOR_SOURCE,
                    COMPATIBLE_DESC, VALIDATE_DESC, DEFINE_ORDINARY, DEFINE_SOURCE)
import reflect_tree
from source import ORDINARY_OWN, OWN_LOOKUP, INDEX_OWN, INDEX_DEFINE, INDEX_DELETE, TYPED_OWN, REFLECT_DELETE
from source import REFLECT, REFLECT_SET, REFLECT_HAS, REFLECT_GET, REFLECT_METHODS
from source import CANONICAL, CANONICAL_SOURCE, INDEX_GET, INDEX_HAS, INDEX_KEYS, INDEX_SET, TYPED_METHODS
from source import TYPED_ELEMENT_OPS, TYPED_ELEMENTS, TYPED_GET, TYPED_SET, VALID_INDEX
from source import TYPED_CONSTRUCTION, TYPED_CREATION, TYPED_INIT, TYPED_VALIDATE, TYPED_BOUNDS
import view_editions
import view_model
import view_probes
import view_copy_probes
import buffer_tree
import raw_tree
import element_model
import element_table
import element_probes
import endian_examples
import endian_probes
import cast_examples
import cast_probes
from source import (ANY_VIEW_OUT, IS_VIEW, LOCAL_SIZE, SHARED_SIZE, TYPED_BUFFER, TYPED_BYTES, TYPED_COUNT,
                    TYPED_GETTERS, TYPED_LENGTH, TYPED_OFFSET, TYPED_OUT, TYPED_RECORD, TYPED_SIZE, TYPED_WITNESS)
from source import VIEW_BUILTINS, VIEW_IO, VIEW_METHODS, VIEW_READ, VIEW_WRITE
from source import (VIEW_BUFFER, VIEW_GETTERS, VIEW_LENGTH, VIEW_OFFSET, VIEW_OUT, VIEW_RECORD, VIEW_SIZE, VIEW_WITNESS)
from source import BUFFER, ELEMENT_HEADERS, TYPED_ARRAY, RAW_BYTES
import width_probes
import division_probes
import shift_probes
import bitwise_probes
import wrapper_probes
import visit_probes
import contracts
import delete_probes
import draft
import fixed_width
import number_width_tree
import width_notes
import width_tree
import arithmetic_model
import arithmetic_tree
import partial_tree
import shift_tree
import bitwise_model
import bitwise_tree
import key_probes
import equality_probes
import loose
import loose_tree
import loose_unfold
import nonextensible
import numeric_automaton
import numeric_grammar
import numeric_probes
import numeric_semantics
import numeric_tree
import order_tree
import order_probes
import private_probes
import probe_results
import round_probes
import local_probes
import block_cases
import block_probes
import scope_probes
import source_map
import stage_probes
import super_probes
import web
import web_probes
import web_source
import web_strings
import usv_reader
import encoding_probes
import encoding_reader
import text_encoder
import web_steps
import idl_reader
import web_integers
import version_probes
import version_reader
import web_versions
import form_probes
import opaque_model
import opaque_probes
import opaque_reader
import url_sets
import url_methods
import url_reader
from assignment_probes import ASSIGNMENTS, Case, cases, observation
from probe_results import classify
from shell_tests import LOGICAL, WITH, includes, inputs, modes, test_source
from assignment_tree import guard as assignment_guard
from call_sites import calls, compare_calls, coverage
from check_calls import check_rule
from conversions import WRAPPERS, expand_table
from dependencies import Call, Calls, audit, check_header, entry_names, operation_name, plan, scan, signature
from object_tree import object_steps
from reference_tree import reference_steps
from review import (ANNEX, CALL_METHOD, EARLY_ERRORS, INSERTION, NOTE, OLD_SIMPLE, OLD_TARGETS, TYPE_ANNEX,
                    TYPE_INSERTION, TYPE_NOTE, WEB_SCOPE, agreement, web_replacement)
from source import REALMS, REALM_HEADERS, CREATION, CREATION_HEADERS, CONSTRUCTORS, CONSTRUCTOR_HEADERS, BIGINT_CONVERSIONS, BIGINT_HEADERS, BIGINT_ARITHMETIC, BIGINT_PARTIAL, BIGINT_SHIFTS, BIGINT_BITWISE, BIGINT_WIDTH, WIDTH_HEADERS, NUMBER_WIDTH, NUMBER_WIDTH_HEADERS, MATH_ROUND, ROUNDING_HEADERS, UNBOX, UNBOX_HEADERS, PREDICATES, PREDICATE_HEADERS, LENGTHS, SIZE_HEADERS, CODE_POINTS, ENCODING, INDEX_HEADERS, INTEGER_RANGE, POSITION, STRING_ACCESS, UNICODE_HEADERS, WELL_FORMED
from source import (ASSIGNMENT, BINDINGS, COLLECTIONS, VISITS, CONVERSIONS, CORRECTIONS, DATE, DIRECTORY, LOOSE_OPERATIONS, LOOSE_UNFOLD, NUMBER_OPERATIONS, ORDER, ORDINARY, OUTPUT, PRIVATE_ELEMENTS,
                    EXTENSIBILITY, INSTANCES, PRIVATE_LOOKUP, PROPERTY_ACCESS, REFERENCES, ROOT, SUPER, SUPER_ACCESS,
                    TARGET, TRAVERSAL, Correction, Step, clauses, correct, extract, inventory, numbered, pinned_snapshot,
                    read_algorithms, tally)
from structured import witness
from translate import WEB_HOST, destination, emit, explain, generate, snippets, translate, verify
from value_steps import term, value_steps

SNAPSHOT = pinned_snapshot()
# Deliberately broken input, never a difference from the actual edition.
FIX = Correction(
    "sec-binary-logical-operators-runtime-semantics-evaluation",
    "CoalesceExpression : CoalesceExpressionHead `??` BitwiseORExpression",
    "1. If _lVal_ is neither *undefined* nor *+0*<sub>𝔽</sub>, return _lVal_.",
    "1. If _lVal_ is neither *undefined* nor *null*, return _lVal_.",
    "Test mutation. Zero must suppress the right operand.",
)


def change_step(rule, number, text, snapshot=SNAPSHOT):
    """Mutate the intended production, even in the presence of identical siblings."""
    lines = snapshot.splitlines(keepends=True)
    line = rule.line(number - 1) - 1
    original = rule.steps[number - 1]
    assert lines[line].endswith(original + "\n")
    lines[line] = lines[line].replace(original, text)
    return "".join(lines)


BROKEN = change_step(next(a for a in read_algorithms(SNAPSHOT) if a.name == "??"), 3, FIX.before)
EARLIER_BRANCH = SNAPSHOT.replace(
    FIX.after + "\n        1. Let _rRef_ be ? Evaluation of |BitwiseORExpression|.\n"
    "        1. Return ? GetValue(_rRef_).",
    """1. If _lVal_ is either *undefined* or *null*, then
          1. Let _rRef_ be ? Evaluation of |BitwiseORExpression|.
          1. Return ? GetValue(_rRef_).
        1. Else,
          1. Return _lVal_.""",
)


class WebIntegers(unittest.TestCase):
    def test_exact_regeneration(self):
        text = web_integers.snapshot()
        self.assertEqual(web_integers.generate(text), {web_integers.OUTPUT: web_integers.OUTPUT.read_text()})
        with self.assertRaisesRegex(ValueError, "expected unmodified whatwg/webidl"):
            idl_reader.extract({"webidl": b"changed"})
        inputs = json.loads(text)["webidl"]["facts"]
        types, wide, precision = idl_reader.checked(inputs)
        self.assertEqual((wide, precision), (64, 53))
        self.assertEqual(list(types.values()), list(product((8, 16, 32, 64), (True, False))))

    def test_step_addresses_and_superscripts(self):
        read = idl_reader.ordered
        self.assertEqual(read("    1.  2<sup>53</sup>\n        1.  next\n            line\n    1.  end"),
                         {"1": "2^(53)", "1.1": "next line", "2": "end"})
        for case in ("        1.  skipped", "     1.  extra", "    1.  ok\n        2.  skipped",
                     "    1.  ok\n    continued", "    1.  ok\n            1.  skipped"):
            with self.subTest(case=case), self.assertRaises(ValueError):
                read(case)

    def test_review_conversion_changes(self):
        for field, old, new in (
            ("IntegerPart", "floor(abs", "ceil(abs"),
            ("ConvertToInt", "IntegerPart(|x|)", "|x|"),
            ("ConvertToInt", "2^(53)", "2^(52)"),
            ("ConvertToInt", "choosing the even", "choosing the odd"),
            ("ConvertToInt", "ToNumber", "ToNumeric"),
            ("ConvertToInt", "≥", ">"),
            ("attributes", "associated with=] both", "associated with=] either"),
            ("types", "ConvertToInt(|V|, 16,", "ConvertToInt(|V|, 8,"),
            ("types", "an even significand", "an odd significand"),
        ):
            with self.subTest(field=field, old=old):
                data = json.loads(web_integers.snapshot())
                facts = data["webidl"]["facts"]
                before = json.dumps(facts[field], ensure_ascii=False)
                self.assertIn(old, before)
                facts[field] = json.loads(before.replace(old, new, 1))
                with self.assertRaises(ValueError):
                    web_integers.generate(json.dumps(data))

    def test_reordered_steps(self):
        data = json.loads(web_integers.snapshot())
        items = data["webidl"]["facts"]["ConvertToInt"]["steps"]
        items["4"] = items.pop("4")
        with self.assertRaisesRegex(ValueError, "order or nesting"):
            web_integers.generate(json.dumps(data))


class WebVersions(unittest.TestCase):
    def test_regeneration_and_read_order(self):
        text = web_versions.snapshot()
        self.assertEqual(web_versions.generate(text), {web_versions.OUTPUT: web_versions.OUTPUT.read_text()})
        with self.assertRaisesRegex(ValueError, "expected unmodified whatwg/webidl"):
            version_reader.extract({"webidl": b"changed"})
        data = json.loads(text)
        db = data["indexeddb"]["facts"]
        self.assertEqual([m["name"] for m in db["members"]], ["oldVersion", "newVersion"])
        members = version_reader.layout({k: v["facts"] for k, v in data.items()})
        self.assertEqual([m["name"] for m in members],
                         ["bubbles", "cancelable", "composed", "newVersion", "oldVersion"])
        # Declaration order has no effect on dictionary conversion order.
        db["members"].reverse()
        data["dom"]["facts"]["EventInit"]["members"].reverse()
        self.assertEqual(web_versions.generate(json.dumps(data)), web_versions.generate(text))

    def test_review_constructor_and_conversion_changes(self):
        for origin, old, new in (
            ("webidl", "lexicographical order", "declaration order"),
            ("webidl", "least to most derived", "most to least derived"),
            ("webidl", "[=?=] Get(", "[=!=] Get("),
            ("webidl", "is null or undefined", "is undefined"),
            ("dom", "inherits from", "implements"),
            ("dom", "initialize that attribute", "ignore that attribute"),
            ("dom", "values they were initialized to", "default values"),
            ("indexeddb", '"default": "null"', '"default": "0"'),
            ("indexeddb", "unsigned long long?", "unsigned long long"),
            ("indexeddb", '"returns": "oldVersion"', '"returns": "newVersion"'),
            ("indexeddb", '"bubbles": false', '"bubbles": true'),
            ("indexeddb", '"constructingSteps": []', '"constructingSteps": ["reset"]'),
        ):
            with self.subTest(old=old):
                data = json.loads(web_versions.snapshot())
                before = json.dumps(data[origin]["facts"], ensure_ascii=False)
                self.assertIn(old, before)
                data[origin]["facts"] = json.loads(before.replace(old, new, 1))
                with self.assertRaises(ValueError):
                    web_versions.generate(json.dumps(data))
        for invalid in ("[Clamp] unsigned long long oldVersion = 0;", "boolean x;", "required long y;"):
            with self.subTest(declaration=invalid), self.assertRaises(ValueError):
                version_reader.members(invalid)

    def test_detached_event_traces(self):
        v = version_probes
        keys = ["bubbles", "cancelable", "composed", "newVersion", "new:number"]
        self.assertEqual(v.predict_trace(v.Hook("both")),
                         v.trace_output([keys + ["oldVersion", "old:number"], "returned"]))
        self.assertEqual(v.predict_trace(v.Hook("new-bigint")), v.trace_output([keys, "TypeError"]))
        self.assertEqual(v.predict_trace(v.Hook("stop-get")), v.trace_output([keys[:-1], "stop"]))
        flags = [v.Flags(i).values() for i in range(8)]
        self.assertEqual(sum(v.pair(f) != v.pair(flags[0]) for f in flags), 6)
        self.assertEqual(v.pair(flags[6]), v.pair(flags[7]))
        for bad in ([[0, True, False], flags[0]], [flags[0]], [flags[3], [False, False]]):
            with self.subTest(row=bad), self.assertRaises(ValueError):
                v.flags_output(bad)
        for bad in ([[1], "returned"], [keys, "RangeError"], [["new:string"], "returned"]):
            with self.subTest(row=bad), self.assertRaises(ValueError):
                v.trace_output(bad)

    def test_both_version_getters_and_exact_input_bits(self):
        import math
        import struct

        v = version_probes
        cases = list(v.versions())
        self.assertEqual(len({tuple(c.input()) for c in cases}), len(cases))
        for c in cases:
            with self.subTest(case=c):
                n = -float(c.magnitude)
                expected = {"Exact": n, "Next": math.nextafter(n, -math.inf),
                            "Last": math.nextafter(n - 1, math.inf)}[c.side]
                self.assertEqual(c.input()[1:], list(struct.unpack(">II", struct.pack(">d", expected))))
                # Independent comparison with conversion of the mathematical integer.
                first = float((1 << 64) - c.magnitude)
                second = float(int(first) % (1 << 64))
                a, b = (list(struct.unpack(">II", struct.pack(">d", x))) for x in (first, second))
                self.assertEqual(v.numeric_output(c, [c.input()[1:], a, a, b, b]), v.predict_numeric(c))
        c = v.Version(1025, "Exact")
        self.assertEqual(v.predict_numeric(c), "result(from_top(1), from_top(1))")
        self.assertEqual(v.predict_numeric(v.Version(1024, "Last")), "result(from_top(0), 0)")
        self.assertEqual(v.predict_numeric(v.Version(3072, "Exact")), "result(from_top(2), from_top(2))")
        row = [c.input()[1:], [0, 0], None, [0, 0], [0, 0]]
        self.assertIn("None", v.numeric_output(c, row))
        for bad in ([[0, 0], *row[1:]], [row[0], [0, True], *row[2:]], row[:-1], row[:-1] + [[2**32, 0]]):
            with self.subTest(row=bad), self.assertRaises(ValueError):
                v.numeric_output(c, bad)


class Web(unittest.TestCase):
    def test_browser_cases(self):
        probes = web_probes
        cases = probes.assignments()
        self.assertEqual(len(set(cases)), 80)
        self.assertEqual(len(probes.FACTS), 19)
        self.assertEqual(probes.accessor([True, False, True, True]), "Some((true, false, true, true))")
        for invalid in (0, "true", None):
            with self.assertRaises(ValueError):
                probes.named(["image", invalid, True, True])
        data = [["throw", "TypeError"], 1, "image", "collection"]
        for i, invalid in [(0, ["ok", "TypeError"]), (0, ["throw", "undefined"]), (1, True),
                           (2, "Object(10)"), (3, "TypeError")]:
            with self.assertRaises(ValueError):
                probes.observation(data[:i] + [invalid] + data[i + 1:])
        case = probes.Assignment("&&=", "Image", True, False)
        rejection = case, probes.observation(data)
        success = case, probes.observation([["ok", "true"], *data[1:]])
        with TemporaryDirectory(dir=TARGET) as tmp:
            self.assertEqual(classify(probes.WEB, [success, rejection], Path(tmp)), {success})

    def test_exact_regeneration(self):
        self.assertEqual(web.generate(web.snapshot()).encode(), web.OUTPUT.read_bytes())
        self.assertEqual(web.generate_host(web.snapshot()).encode(), web.PRIVATE_HOST.read_bytes())
        with self.assertRaisesRegex(ValueError, "expected unmodified whatwg/html"):
            web_source.extract({"html": b"changed"})
        data = json.loads(web.snapshot())
        data["webidl"]["source"] = "different edition"
        with self.assertRaisesRegex(ValueError, "unexpected pin"):
            web.generate(json.dumps(data))

    def test_private_host_exclusions_and_stability_are_checked(self):
        for field, value in [("stable", 1), ("onlyBrowser", False), ("default", "TypeError"),
                             ("object", "Window"), ("implements", "Document"), ("throw", "other")]:
            with self.subTest(field=field):
                data = json.loads(web.snapshot())
                host = data["ecma"]["facts"]["privateHost"]
                rule = data["html"]["facts"]["HostEnsureCanAddPrivateElement"]
                (host if field in host else rule)[field] = value
                with self.assertRaises(ValueError):
                    web.generate_host(json.dumps(data))
        text = web.snapshot().replace('"throw": "TypeError"', '"throw": "RangeError"')
        self.assertEqual(web.generate_host(text).count("ops.error(RangeError)"), 2)
        # The web write correction does not enter the private-element hook.
        fixed = web.snapshot().replace('"Perform"', '"Return"')
        self.assertEqual(web.generate_host(fixed), web.generate_host(web.snapshot()))

    def test_correction(self):
        text = web.snapshot()
        with self.assertRaisesRegex(ValueError, "without a Boolean result"):
            web.generate(text, None)
        for bad in (replace(web.FORWARD, revision="different"), replace(web.FORWARD, reason=""),
                    replace(web.FORWARD, section="other"), replace(web.FORWARD, after="Perform")):
            with self.assertRaisesRegex(ValueError, "stale or incomplete"):
                web.generate(text, bad)
        fixed = text.replace('"Perform"', '"Return"')
        with self.assertRaisesRegex(ValueError, "stale or incomplete"):
            web.generate(fixed)
        self.assertNotIn(web.FORWARD.reason, web.generate(fixed, None))
        self.assertIn(web.FORWARD.reason, web.generate(text))

    def test_changes_propagate_or_stop(self):
        for name, path, value, expected in (
            ("webidl", "named.writable", True, "DataProperty(Object(id), true, true, true)"),
            ("webidl", "ignoreNamedOnWrite", False, "lookup(own, named, false)"),
            ("webidl", "regular.enumerable", False, "AccessorProperty(Some(getter), None, false, true)"),
            ("webidl", "visible.own", True, "if own { true }"),
            ("webidl", "ignoreNamedOnRead", 0, None),
            ("webidl", "named.extra", True, None),
            ("webidl", "setterExceptions", [], None),
            ("html", "extensions", ["Replaceable"], None),
            ("html", "namedSetter", True, None),
            ("html", "slot", "Different", None),
            ("ecma", "setReturn", "unused", None),
        ):
            with self.subTest(path=path):
                data = json.loads(web.snapshot())
                at = data[name]["facts"]
                *parents, field = path.split(".")
                for part in parents:
                    at = at[part]
                at[field] = value
                if expected is None:
                    with self.assertRaises(ValueError):
                        web.generate(json.dumps(data))
                else:
                    self.assertNotIn(expected, web.generate(web.snapshot()))
                    self.assertIn(expected, web.generate(json.dumps(data)))

    def test_selectors(self):
        doc = 'aa <p id="test">text &amp; <b>more</b>\n  text</p>'
        self.assertEqual(web_source.fragment(doc, '<p id="test">', "</p>"), "text & more text")
        with self.assertRaisesRegex(ValueError, "exactly one"):
            web_source.fragment(doc + doc, '<p id="test">', "</p>")
        with self.assertRaisesRegex(ValueError, "got 2"):
            web_source.one("text", doc, "ambiguous")
        with self.assertRaisesRegex(ValueError, "expected a Boolean"):
            web_source.flag("no")


class Import(unittest.TestCase):
    def test_exact_regeneration(self):
        model = generate(read_algorithms(SNAPSHOT), CORRECTIONS)
        self.assertEqual(model.keys(), {OUTPUT, TRAVERSAL, ORDINARY, REFERENCES, BINDINGS, BINDING_ACCESS, BLOCK_CODE, CLOSURES, BUILTINS, ARGUMENT_OBJECTS, ARGUMENT_METHODS, ITERATORS, GENERATORS, STATEMENTS, STATEMENT_BLOCKS, DECLARATION_STEPS, GENERATOR_BODY, GENERATOR_METHODS, GENERATOR_START, GENERATOR_YIELD, STRING_ITERATOR, PROMOTION, DECLARATIVE, MODULE_BINDINGS, COLLECTIONS, VISITS, CONVERSIONS,
                                        EXTENSIBILITY, INSTANCES, LOOSE_OPERATIONS, LOOSE_UNFOLD, NUMBER_OPERATIONS, ORDER,
                                        PRIVATE_ELEMENTS, PRIVATE_LOOKUP, PROPERTY_ACCESS, SUPER_ACCESS,
                                        CODE_POINTS, ENCODING, WELL_FORMED, POSITION, STRING_ACCESS, LENGTHS, PREDICATES, REALMS, CREATION, CONSTRUCTORS, BIGINT_CONVERSIONS, BIGINT_ARITHMETIC, BIGINT_PARTIAL, BIGINT_SHIFTS, BIGINT_BITWISE, BIGINT_WIDTH, NUMBER_WIDTH, MATH_ROUND, TYPED_ARRAY, RAW_BYTES, BUFFER, VIEW_WITNESS, VIEW_GETTERS, VIEW_IO, VIEW_BUILTINS,
                                        TYPED_WITNESS, TYPED_GETTERS, TYPED_CREATION, TYPED_ELEMENTS,
                                        CANONICAL_SOURCE, TYPED_METHODS, REFLECT, OWN_LOOKUP, TYPED_OWN,
                                        DESCRIPTOR_SOURCE, DEFINE_SOURCE, PUBLIC_DEFINE, PUBLIC_LOOKUP, BATCH, ALL_DESCRIPTORS, KEY_ORDER,
                                        ARRAY_OPERATIONS, KEY_ARRAYS, ARRAY_LIKE, PROXY_OWN, PROXY_LOOKUP, ENUMERATION, FUNCTION_PROPERTIES,
                                        parameter_model.RULES, parameter_model.OUTPUT, bound_model.RULES, bound_model.OUTPUT,
                                        expression_model.RULES, expression_model.OUTPUT,
                                        constant_model.RULES, constant_model.OUTPUT, lexical_model.OUTPUT,
                                        instantiation_model.RULES, instantiation_model.OUTPUT,
                                        part_model.RULES, part_model.OUTPUT,
                                        scope_model.RULES, scope_model.OUTPUT, conflict_model.OUTPUT, syntax_forms.OUTPUT,
                                        identifier_model.RULES, identifier_model.OUTPUT, digit_model.OUTPUT,
                                        identifier_checks.OUTPUT, reserved_model.OUTPUT,
                                        strict_model.MODE, strict_model.RULES, strict_model.OUTPUT, asi_model.OUTPUT, early_model.OUTPUT,
                                        BIGINT_TEXT, UNBOX})
        verify(model)
        with self.assertRaisesRegex(ValueError, "traversal.hthr is stale"):
            verify({**model, TRAVERSAL: model[TRAVERSAL] + "\n"})
        self.assertEqual(len(read_algorithms(SNAPSHOT)), 707)
        self.assertIn("fn Calls::loosely_equal", model[LOOSE_OPERATIONS])

    def test_wrong_revision(self):
        with self.assertRaisesRegex(ValueError, "expected unmodified"):
            extract(BROKEN.encode())

    def test_show_trace_from_a_step_to_the_emitted_definition(self):
        algorithms = read_algorithms(SNAPSHOT)
        code = generate(algorithms)
        for algorithm in algorithms:
            with self.subTest(rule=algorithm.name):
                view = explain(algorithm.name, algorithms, CORRECTIONS, code)
                self.assertIn(algorithm.clause, view)
                for i, step in enumerate(algorithm.steps):
                    number = algorithm.line(i)
                    self.assertTrue(SNAPSHOT.splitlines()[number - 1].endswith(step))
                    self.assertIn(f"{number:3} | {step}", view)
                output = destination(algorithm)
                number, body = view.rsplit(output.name + ":", 1)[1].split("\n", 1)
                self.assertEqual(code[output].splitlines()[int(number) - 1], body.splitlines()[0])
                if algorithm.clause == ASSIGNMENT:
                    self.assertIn("fn RightHand::for_target", view)
                    self.assertNotIn("traversal.hthr:", view)
                elif algorithm.name == "typeof":
                    self.assertIn("fn PropertyOps::type_of", view)
                    self.assertNotIn("traversal.hthr:", view)
                elif algorithm.name == "delete":
                    self.assertIn("fn PropertyOps::delete", view)
                    self.assertNotIn("traversal.hthr:", view)
                elif output in (STATEMENTS, STATEMENT_BLOCKS, DECLARATION_STEPS):
                    self.assertIn(f"fn {statement_model.read(algorithm).name}<", view)
                    self.assertNotIn("traversal.hthr:", view)
                elif output == GENERATOR_BODY:
                    self.assertIn("fn Entry::evaluate_generator_body", view)
                    self.assertNotIn("traversal.hthr:", view)
                elif algorithm.clause == SUPER:
                    self.assertIn("fn SuperContext::", view)
                    self.assertNotIn("traversal.hthr:", view)
                elif output in (PROPERTY_ACCESS, ORDER):
                    self.assertNotIn("traversal.hthr:", view)
                elif output == LOOSE_OPERATIONS:
                    self.assertIn("fn Calls::loose", view)
                    self.assertNotIn("traversal.hthr:", view)
                elif family := syntax_families.BY_CLAUSE.get(algorithm.clause):
                    namespaces = {"identifiers": "Identifiers", "scopes": "Scope", "parts": "Part",
                                  "constants": "Constant", "bindings": "Names", "parameters": "Parameters",
                                  "instantiations": "Instantiate", "expressions": "Expressions"}
                    self.assertEqual(output, family.model.RULES)
                    self.assertIn(f"fn {namespaces[family.key]}::", view)
                    self.assertNotIn("traversal.hthr:", view)
                elif output == strict_model.RULES:
                    self.assertIn("fn Strict::", view)
                    self.assertNotIn("traversal.hthr:", view)
                    if algorithm.name == "IsStrict":
                        self.assertIn("fn mode(code: Code)", view)
                elif algorithm.production:
                    number, proof = view.rsplit("traversal.hthr:", 1)[1].split("\n", 1)
                    self.assertEqual(code[TRAVERSAL].splitlines()[int(number) - 1], proof.splitlines()[0])
        self.assertIn("fn Value::compare(", explain("SameValue", algorithms, (), code))
        with self.assertRaisesRegex(ValueError, "selected operation"):
            explain("instanceof", algorithms, (), code)
        repaired = explain("??", read_algorithms(BROKEN), (*CORRECTIONS, FIX), generate(read_algorithms(BROKEN), (*CORRECTIONS, FIX)))
        self.assertIn(" | " + FIX.before, repaired)
        self.assertIn("    + " + FIX.after, repaired)
        self.assertIn(FIX.reason, repaired)

    def test_inventory_distinguishes_excluded_productions_and_examples(self):
        full = inventory(SNAPSHOT + "<emu-alg example>\n1. Let _x_ be 0.\n</emu-alg>")
        selected = tally(["\n".join(b) for a in read_algorithms(SNAPSHOT) for b in a.bodies()])
        self.assertEqual((full["blocks"], full["steps"]), (721, 3113))
        self.assertEqual((selected["blocks"], selected["steps"], selected["Assert"]), (708, 3054, 136))
        guide = catalogue.GUIDE.read_text(encoding="utf-8")
        self.assertEqual(catalogue.inventory_table(guide, selected), guide)
        # Updating from the excerpt must preserve the second column of counts.
        changed = re.sub(r"\| Set \| [0-9,]+ \| [0-9,]+ \|", "| Set | 0 | 999 |", guide, count=1)
        updated = catalogue.inventory_table(changed, selected)
        self.assertIn(f"| Set | {selected['Set']} | 999 |", updated)
        rebuilt = catalogue.inventory_table(changed, selected, full)
        self.assertIn(f"| Set | {selected['Set']} | {full['Set']} |", rebuilt)
        self.assertIn(f"| For and Repeat | {selected['For'] + selected['Repeat']} |", rebuilt)
        for broken in (guide + catalogue.HEADING, guide.replace("| If | ", "| Unknown | "),
                       guide.replace("| Set | ", "| Set | text | ")):
            with self.assertRaises(ValueError):
                catalogue.inventory_table(broken, selected)

    def test_proxy_validation_trap_and_consistency(self):
        rules = {a.name: a for a in read_algorithms(SNAPSHOT)}
        proxy = "ProxyExoticObject.[[IsExtensible]]"
        for name, n, before, after in [
                ("ValidateNonRevokedProxy", 1, "[[ProxyTarget]]", "[[ProxyHandler]]"),
                ("ValidateNonRevokedProxy", 2, "is not", "is"),
                ("OrdinaryIsExtensible", 1, "[[Extensible]]", "[[Prototype]]"),
                (proxy, 1, "Perform ?", "Perform !"),
                (proxy, 2, "[[ProxyTarget]]", "[[ProxyHandler]]"),
                (proxy, 5, "_handler_", "_target_"),
                (proxy, 7, "_target_", "_handler_"),
                (proxy, 8, "_handler_", "_target_"),
                (proxy, 9, "_target_", "_O_"),
                (proxy, 10, "is not", "is"),
                ("Reflect.isExtensible", 2, 'effects="user-code"', 'effects="other"')]:
            with self.subTest(operation=name, step=n):
                rule = rules[name]
                line = rule.steps[n - 1]
                self.assertIn(before, line)
                changed = change_step(rule, n, line.replace(before, after))
                with self.assertRaisesRegex(ValueError, "step"):
                    generate(read_algorithms(changed))
        old = "a Proxy exotic object _O_</dd>"
        self.assertIn(old, SNAPSHOT)
        with self.assertRaisesRegex(ValueError, "receiver"):
            read_algorithms(SNAPSHOT.replace(old, "an ordinary object _O_</dd>"))

    def test_instance_slots_loops_and_initializer(self):
        for before, after in [
                ("an ECMAScript function object or ~empty~", "an Object or ~empty~"),
                ("a Private Name, a String, or a Symbol", "a String or a Symbol"),
                ("a List of ClassFieldDefinition Records", "a List of PrivateElements"),
                ("_constructor_.[[Fields]]", "_constructor_.[[PrivateMethods]]"),
                ("_fieldRecord_.[[Name]]", "_fieldRecord_.[[Initializer]]"),
                ("? Call(_initializer_, _receiver_)", "? Call(_receiver_, _initializer_)"),
                ("_initValue_ be *undefined*", "_initValue_ be *null*"),
                ("_fieldName_ is a Private Name", "_fieldName_ is not a Private Name"),
                ("PrivateFieldAdd(_receiver_, _fieldName_", "PrivateFieldAdd(_receiver_, _initializer_"),
                ("_method_ of _methods_", "_O_ of _methods_"),
                ("_fieldRecord_ of _fields_", "_fieldRecord_ of _fields_ in reverse List order"),
                ("? DefineField(_O_, _fieldRecord_)", "! DefineField(_O_, _fieldRecord_)"),
                ("? CreateDataProperty(_O_, _P_, _V_)", "? CreateDataProperty(_O_, _P_, _O_)")]:
            with self.subTest(change=after):
                self.assertIn(before, SNAPSHOT)
                with self.assertRaises(ValueError):
                    generate(read_algorithms(SNAPSHOT.replace(before, after)))
        init = next(a for a in read_algorithms(SNAPSHOT) if a.name == "InitializeInstanceElements")
        swapped = init.steps[3:6] + init.steps[:3] + init.steps[6:]
        with self.assertRaisesRegex(ValueError, "step"):
            emit(replace(init, steps=swapped))

    def test_private_elements_check_the_name_kind_owner_and_argument_list(self):
        for before, after in [
                ("_pe_ such that _pe_.[[Key]]", "_pe_ such that _O_.[[Key]]"),
                ("~field~ and ~method~", "~method~"),
                ("a function object or *undefined*", "an Object"),
                ("Perform ? HostEnsureCanAddPrivateElement(_O_)", "Perform ! HostEnsureCanAddPrivateElement(_O_)"),
                ("PrivateElementFind(_O_, _method_.[[Key]])", "PrivateElementFind(_O_, _method_.[[Value]])"),
                ("If _entry_ is not ~empty~", "If _entry_ is ~empty~"),
                ("Append _method_ to _O_", "Append _O_ to _O_"),
                ("If _entry_ is ~empty~", "If _entry_ is *undefined*"),
                ("_entry_.[[Get]]", "_entry_.[[Getter]]"),
                ("_entry_.[[Set]]", "_entry_.[[Get]]"),
                ("? Call(_getter_, _O_)", "? Call(_getter_, _getter_)"),
                ("? Call(_setter_, _O_, « _value_ »)", "? Call(_setter_, _O_, « »)"),
                ("Set _entry_.[[Value]] to _value_", "Set _entry_.[[Key]] to _value_")]:
            with self.subTest(before=before):
                self.assertIn(before, SNAPSHOT)
                with self.assertRaises(ValueError):
                    generate(read_algorithms(SNAPSHOT.replace(before, after)))

    def test_public_and_private_syntax_consume_the_right_operands(self):
        rules = {r.name: r for r in read_algorithms(SNAPSHOT)}
        for name, step, before, after in [
                ("member[]", 4, "|Expression|", "|MemberExpression|"),
                ("member.", 3, "this |MemberExpression|", "this |CallExpression|"),
                ("member.#", 2, "_baseReference_", "_fieldNameString_"),
                ("call[]", 4, "Return ? ", "Return ! "),
                ("call.", 4, "_strict_", "*true*"),
                ("call.#", 3, "|PrivateIdentifier|", "|IdentifierName|"),
                ("in", 6, "_lVal_", "_rVal_"),
                ("in", 6, "? ToPropertyKey", "! ToPropertyKey"),
                ("#in", 8, "_privateName_", "_privateIdentifier_"),
                ("#in", 6, "is not", "is"),
                ("MakePrivateReference", 1, "PrivateEnvironment", "LexicalEnvironment"),
                ("ResolvePrivateIdentifier", 3, "[[Description]]", "[[Key]]"),
                ("ResolvePrivateIdentifier", 7, "_outerPrivateEnv_", "_privateEnv_")]:
            with self.subTest(name=name, step=step):
                rule = rules[name]
                line = rule.steps[step - 1]
                self.assertIn(before, line)
                bad = change_step(rule, step, line.replace(before, after))
                with self.assertRaises(ValueError):
                    generate(read_algorithms(bad))

    def test_this_lookup_requires_a_real_outer_step_and_super_preserves_the_receiver(self):
        for before, after in [
                ("a Function Environment Record _envRec_</dd>", "an Object Environment Record _envRec_</dd>"),
                ("_env_.HasThisBinding()", "_env_.HasSuperBinding()"),
                ("Assert: _outer_ is not *null*.", "Assert: _outer_ is *null*."),
                ("Set _env_ to _outer_.", "Set _env_ to _env_."),
                ("Assert: _envRec_.[[ThisBindingStatus]] is not ~lexical~.", "Assert: _envRec_ is an Object."),
                ("_env_.HasSuperBinding() is *true*", "_env_.HasSuperBinding() is *false*"),
                ("_home_ is an ordinary object", "_home_ is an Object"),
                ("! _home_.[[GetPrototypeOf]]()", "? _home_.[[GetPrototypeOf]]()"),
                ("[[ThisValue]]: _actualThis_", "[[ThisValue]]: _baseValue_"),
                ("_env_.GetThisBinding()", "_env_.HasThisBinding()"),
                ("? GetValue(_propertyNameReference_)", "? GetValue(_actualThis_)"),
                ("MakeSuperPropertyReference(_actualThis_, _propertyKey_", "MakeSuperPropertyReference(_propertyKey_, _actualThis_")]:
            with self.subTest(before=before):
                self.assertIn(before, SNAPSHOT)
                with self.assertRaises(ValueError):
                    generate(read_algorithms(SNAPSHOT.replace(before, after)))
        rules = {a.name: a for a in read_algorithms(SNAPSHOT)}
        rule = rules["super[]"]
        reordered = (rule.steps[0], *rule.steps[2:4], rule.steps[1], *rule.steps[4:])
        with self.assertRaises(ValueError):
            emit(replace(rule, steps=reordered))
        self.assertIn("for a Function Environment Record _envRec_", explain(
            "HasThisBinding", list(rules.values()), (), generate(list(rules.values()))))
        earlier = SNAPSHOT.replace("~lexical~, return *false*.\n            1. Return *true*.",
                                   "~lexical~, return *false*; otherwise, return *true*.")
        self.assertNotEqual(earlier, SNAPSHOT)
        self.assertEqual(generate(read_algorithms(earlier))[BINDINGS], BINDINGS.read_text())

    def test_delete_distinguishes_own_removal_from_reference_and_binding_dispatch(self):
        names = SNAPSHOT.replace("_ref_", "_place_").replace("_deleteStatus_", "_answer_")
        self.assertEqual(generate(read_algorithms(names))[REFERENCES], REFERENCES.read_text())
        for before, after in [
                ("_desc_.[[Configurable]]", "_desc_.[[Writable]]"),
                ("Remove the own property with name _P_", "Remove the own property with name _O_"),
                ("_bindingObject_.[[Delete]](_N_)", "_bindingObject_.[[Delete]](_envRec_)"),
                ("_bindingObject_", "_envRec_"),
                ("Assert: _ref_.[[Strict]] is *false*", "Assert: _ref_.[[Strict]] is *true*"),
                ("IsPrivateReference(_ref_) is *false*", "IsPrivateReference(_ref_) is *true*"),
                ("step-delete-operator-toobject", "step-putvalue-toobject"),
                ("_baseObj_.[[Delete]]", "_ref_.[[Delete]]"),
                ("Return _deleteStatus_.", "Return *true*."),
                ("_base_.DeleteBinding", "_base_.GetBindingValue")]:
            with self.subTest(before=before):
                self.assertIn(before, SNAPSHOT)
                with self.assertRaises(ValueError):
                    generate(read_algorithms(SNAPSHOT.replace(before, after)))

    def test_date_receiver_hint_and_dispatch(self):
        rule = next(a for a in read_algorithms(SNAPSHOT) if a.clause == DATE)
        self.assertEqual(rule.name, "Date.prototype[Symbol.toPrimitive]")
        audit(rule, Calls([Call("OrdinaryToPrimitive", 2, "?")]), {})
        for marker, count in (("", 2), ("!", 2), ("?", 1)):
            with self.assertRaises(ValueError):
                audit(rule, Calls([Call("OrdinaryToPrimitive", count, marker)]), {})
        for before, after in (("the *this* value", "_hint_"), ("If _O_ is not", "If _hint_ is not"),
                              ("Let _tryFirst_", "Let _hint_"), ("_O_, _tryFirst_", "_O_, _hint_"),
                              ("? OrdinaryToPrimitive", "! OrdinaryToPrimitive")):
            steps = tuple(line.replace(before, after) for line in rule.steps)
            self.assertNotEqual(steps, rule.steps)
            with self.assertRaises(ValueError):
                emit(replace(rule, steps=steps))
        changed = tuple(line.replace('*"default"*', '*"another"*') for line in rule.steps)
        self.assertIn('JSString::ascii("another")', emit(replace(rule, steps=changed))[0])

    def test_date_upgrade_requires_the_draft_helper(self):
        excerpt = draft.SNAPSHOT.read_text(encoding="utf-8")
        self.assertEqual(draft.generate(excerpt), draft.OUTPUT.read_text(encoding="utf-8"))
        with self.assertRaises(ValueError):
            draft.generate(excerpt + "\n")
        with self.assertRaises(ValueError):
            draft.extract(excerpt.encode())
        updated = clauses(excerpt, draft.SELECTED)
        candidate = SNAPSHOT.replace(clauses(SNAPSHOT)[DATE], updated[DATE])
        with self.assertRaisesRegex(ValueError, draft.VALIDATE):
            agreement(candidate.encode())
        for before, after in (("? ToString", "! ToString"), ("does not contain", "contains"),
                              ("Return _defaultValue_", "Return _value_")):
            new = updated[draft.VALIDATE].replace(before, after)
            self.assertNotEqual(new, updated[draft.VALIDATE])
            with self.assertRaises(ValueError):
                agreement((candidate + new).encode())

    def test_nested_conversions(self):
        rules = {a.name: a for a in read_algorithms(SNAPSHOT)}
        self.assertEqual(SNAPSHOT.count('<emu-clause id="sec-ordinarytoprimitive"'), 1)
        self.assertNotIn("For each", "\n".join(rules["ToPrimitive"].steps))
        self.assertIn("For each", "\n".join(rules["OrdinaryToPrimitive"].steps))
        with self.assertRaisesRegex(ValueError, "unexpected nested"):
            read_algorithms(SNAPSHOT.replace('id="sec-ordinarytoprimitive"', 'id="sec-another"'))
        first = '« *"toString"*, *"valueOf"* »'
        revision = SNAPSHOT.replace(first, '« *"valueOf"* »')
        code = generate(read_algorithms(revision))[CONVERSIONS]
        self.assertIn('StringHint => [JSString::ascii("valueOf")]', code)
        hint = SNAPSHOT.replace('be *"default"*', 'be *"different"*')
        code = generate(read_algorithms(hint))[CONVERSIONS]
        self.assertIn('None => Str(JSString::ascii("different"))', code)
        for before, after in [
            ("! ToString(_key_)", "? ToString(_key_)"),
            ("_key_ is a Symbol", "_key_ is a String"),
            ("If _result_ is not an Object", "If _method_ is not an Object"),
            ("Get(_O_, _name_)", "Get(_O_, _methodNames_)"),
            ("For each element _name_", "For each element _O_"),
            ("? Call(_method_, _O_)", "? Call(_method_, _name_)"),
            ("? Call(_exoticToPrim_, _input_", "? Call(_exoticToPrim_, _hint_"),
            ("Assert: _preferredType_ is ~number~.", "Assert: _preferredType_ is ~string~."),
            ("? ToString(_primValue_)", "? ToString(_argument_)"),
            ("Number::toString(_argument_, 10)", "Number::toString(_argument_, 16)"),
        ]:
            with self.subTest(before=before):
                self.assertIn(before, SNAPSHOT)
                with self.assertRaises(ValueError):
                    generate(read_algorithms(SNAPSHOT.replace(before, after)))

    def test_bang_is_local_to_the_proved_call(self):
        rule = next(a for a in read_algorithms(SNAPSHOT) if a.name == "ToPropertyKey")
        primitive = Call("ToPrimitive", 2, "?")
        string = Call("ToString", 1, "!")
        audit(rule, Calls([primitive, string], assertions=1), {})
        for bad in (Calls([primitive, string]), Calls([primitive, replace(string, marker="?")]),
                    Calls([primitive, string, string], assertions=2)):
            with self.assertRaises(ValueError):
                audit(rule, bad, {})

    def test_to_object_table(self):
        rule = next(a for a in read_algorithms(SNAPSHOT) if a.name == "ToObject")
        types = {"Object": "Return _argument_.", "Null": "Throw a *TypeError* exception.",
                 "Undefined": "Throw a *TypeError* exception."}
        for ty, step in zip(WRAPPERS, rule.steps[1:-2], strict=True):
            types[ty] = "Return " + step.split(", return ")[1]
        rows = "\n".join(f"<tr> <td> {ty} </td> <td> {answer} </td> </tr>" for ty, answer in types.items())
        table = f"""<emu-xref href="#table-toobject-conversions"></emu-xref>
      <emu-table id="table-toobject-conversions">
        <table> <thead> <tr> <th> Argument Type </th> <th> Result </th> </tr> </thead>
          {rows}
        </table>
      </emu-table>"""
        start = SNAPSHOT.index("<emu-alg>", SNAPSHOT.index('<emu-clause id="sec-toobject"'))
        old = SNAPSHOT[:start] + table + SNAPSHOT[SNAPSHOT.index("</emu-alg>", start) + len("</emu-alg>"):]
        self.assertEqual(generate(read_algorithms(expand_table(old)))[REFERENCES], REFERENCES.read_text())
        for bad in (old.replace("<td> Object", "<td> String"), old.replace("Throw a *TypeError*", "Return 7"),
                    old.replace("[[NumberData]]", "[[BooleanData]]"), old.replace("Argument Type", "Result")):
            with self.assertRaises(ValueError):
                generate(read_algorithms(expand_table(bad)))

    def test_conversion_bindings_markers_and_receivers(self):
        for before, after in [
            ("optional _argumentsList_:", "_argumentsList_:"),
            ("? ToObject(_V_).", "! ToObject(_V_)."),
            ("_O_.[[Get]](_P_, _V_)", "_O_.[[Get]](_P_, _O_)"),
            ("_F_.[[Call]](_V_, _argumentsList_)", "_F_.[[Call]](_F_, _argumentsList_)"),
            ("If IsCallable(_func_) is *false*", "If IsCallable(_func_) is *true*"),
            ("[[SymbolData]] internal slot", "[[StringData]] internal slot"),
            ("? GetV(_V_, _P_)", "? GetV(_P_, _V_)"),
        ]:
            with self.subTest(before=before):
                self.assertIn(before, SNAPSHOT)
                with self.assertRaises(ValueError):
                    generate(read_algorithms(SNAPSHOT.replace(before, after)))
        renamed = SNAPSHOT.replace("_argumentsList_", "_args_").replace("_func_", "_fn_")
        self.assertEqual(generate(read_algorithms(renamed))[CONVERSIONS], CONVERSIONS.read_text())

    def test_reordering_productions_preserves_names_and_corrections(self):
        left = BROKEN.index("\n      <emu-grammar>LogicalANDExpression")
        right = BROKEN.index("\n      <emu-grammar>CoalesceExpression")
        end = BROKEN.index("\n    </emu-clause>", right)
        swapped = BROKEN[:left] + BROKEN[right:end] + BROKEN[left:right] + BROKEN[end:]
        self.assertEqual(generate(read_algorithms(swapped), (*CORRECTIONS, FIX)), generate(read_algorithms(BROKEN), (*CORRECTIONS, FIX)))

    def test_only_paired_evaluation_and_read_can_be_lifted(self):
        # Both variables are in scope and have the right type. Re-reading
        # the left reference cannot be represented by reading each child.
        rule = next(a for a in read_algorithms(SNAPSHOT) if a.name == "===")
        stale = change_step(rule, 4, "1. Let _rVal_ be ? GetValue(_lRef_).")
        with self.assertRaisesRegex(ValueError, "strict_eq step 3: .*GetValue of its result"):
            translate(stale)
        missing = SNAPSHOT.replace("          1. Perform ? GetValue(_expr_).\n", "")
        with self.assertRaisesRegex(ValueError, "discard step 1: .*GetValue of its result"):
            translate(missing)

    def test_formal_parameters_are_bound_by_position(self):
        renamed = SNAPSHOT.replace("_argument_", "_arg_")
        self.assertEqual(translate(renamed), translate(SNAPSHOT))
        arg = next(a for a in read_algorithms(renamed) if a.name == "ToBoolean")
        self.assertIn("_arg_:", arg.header)
        self.assertIn("_arg_", arg.steps[0])
        with self.assertRaisesRegex(ValueError, "undeclared parameter _argument_"):
            translate(SNAPSHOT.replace("_argument_:", "_arg_:"))
        with self.assertRaisesRegex(ValueError, "unexpected signature"):
            translate(SNAPSHOT.replace("_y_:", "_x_:"))

    def test_assignment_binds_both_branches_and_tracks_the_read_reference(self):
        rule = next(a for a in read_algorithms(SNAPSHOT) if a.name == "??=")
        renamed = tuple(step.replace("_lRef_", "_leftRef_").replace("_rVal_", "_rightValue_") for step in rule.steps)
        self.assertEqual(emit(replace(rule, steps=renamed)), emit(rule))
        for i, before, after in [
            (0, "LeftHandSideExpression", "AssignmentExpression"),
            (1, "? GetValue", "! GetValue"),
            (1, "id=", "normative-optional, id="),
            (2, "return _lVal_", "return _lRef_"),
            (3, " and ", " or "),
            (4, "LeftHandSideExpression", "AssignmentExpression"),
            (5, "_lhs_", "_lVal_"),
            (5, "_rVal_", "_other_"),
            (7, "_rRef_", "_lRef_"),
            (8, "GetValue(_rRef_)", "GetValue(_lRef_)"),
            (9, "PutValue(_lRef_, _rVal_)", "PutValue(_rRef_, _rVal_)"),
            (9, "Perform ? PutValue", "Perform ! PutValue"),
            (10, "_rVal_", "_lVal_"),
        ]:
            with self.subTest(step=i + 1, change=after):
                steps = list(rule.steps)
                self.assertIn(before, steps[i])
                steps[i] = steps[i].replace(before, after)
                with self.assertRaisesRegex(ValueError, "sec-assignment-operators"):
                    emit(replace(rule, steps=tuple(steps)))
        with self.assertRaisesRegex(ValueError, "extra step"):
            emit(replace(rule, steps=rule.steps + rule.steps[-1:]))

    def test_simple_assignment_keeps_the_pattern_and_reference_paths_separate(self):
        rule = next(a for a in read_algorithms(SNAPSHOT) if a.name == "=")
        for i, before, after in [
                (0, "ObjectLiteral", "Identifier"),
                (2, "web-compat", "simple"),
                (8, "_rRef_", "_lRef_"),
                (9, "PutValue(_lRef_, _rVal_)", "PutValue(_rVal_, _lRef_)"),
                (11, "AssignmentPattern", "AssignmentTarget"),
                (14, "of _assignmentPattern_", "of _lRef_"),
                (14, "? Destructuring", "! Destructuring"),
                (15, "_rVal_", "_lRef_")]:
            with self.subTest(step=i + 1, change=after):
                steps = list(rule.steps)
                self.assertIn(before, steps[i])
                steps[i] = steps[i].replace(before, after)
                with self.assertRaisesRegex(ValueError, "step"):
                    emit(replace(rule, steps=tuple(steps)))

    def test_reference_steps_require_conversion_on_the_correct_record(self):
        for before, after in [
                ("_V_.[[ReferencedName]] is not a property key", "_V_.[[ReferencedName]] is a property key"),
                ("Set _V_.[[ReferencedName]] to", "Set _V_.[[Base]] to"),
                ("? ToPropertyKey(_V_.[[ReferencedName]])", "? ToPropertyKey(_V_.[[Base]])"),
                ("GetThisValue(_V_)", "_V_.[[Base]]"),
                ("? ToObject(_V_.[[Base]])", "! ToObject(_V_.[[Base]])"),
                ("_V_.[[ReferencedName]], _W_, *false*", "_V_.[[Base]], _W_, *false*"),
                ("_base_.SetMutableBinding", "_globalObj_.SetMutableBinding"),
                ("_baseObj_ be", "_V_ be"),
                ("If IsPrivateReference(_V_)", "If IsSuperReference(_V_)"),
                ("? GetValue(_propertyNameReference_)", "? GetValue(_baseValue_)"),
                ("[[ThisValue]]: ~empty~", "[[ThisValue]]: _baseValue_")]:
            with self.subTest(change=after):
                self.assertIn(before, SNAPSHOT)
                with self.assertRaisesRegex(ValueError, "step"):
                    generate(read_algorithms(SNAPSHOT.replace(before, after)))

    def test_earlier_assignment_domain_needs_a_corresponding_early_error(self):
        rule = next(a for a in read_algorithms(SNAPSHOT) if a.name == "=")
        earlier = SNAPSHOT.replace("        " + rule.steps[2] + "\n", "").replace("~web-compat~", "~invalid~")
        subset = (OLD_TARGETS + f'\n<emu-clause id="{EARLY_ERRORS}"><emu-grammar>{rule.production}</emu-grammar>'
                  + f"<ul><li>{OLD_SIMPLE}</li></ul></emu-clause>\n")
        with self.assertRaisesRegex(ValueError, "missing evidence"):
            agreement(earlier.encode())
        with self.assertRaisesRegex(ValueError, "Syntax Error"):
            agreement((earlier + subset.replace("is not ~simple~", "is ~invalid~")).encode())
        restrictions = []
        text = agreement((earlier + subset).encode(), restrictions=restrictions)
        self.assertEqual(len(restrictions), 1)
        self.assertIn("candidate_PropertyOps_simple_assign_simple_agrees", text)
        self.assertIn("candidate_PropertyOps_simple_assign_pattern_agrees", text)
        self.assertNotIn("candidate_PropertyOps_simple_assign_agrees", text)

    def test_reference_names_and_strictness(self):
        renamed = SNAPSHOT.replace("_V_", "_subject_").replace("_baseObj_", "_wrapper_")
        self.assertEqual(generate(read_algorithms(renamed))[REFERENCES], REFERENCES.read_text())
        changed = renamed.replace("and _subject_.[[Strict]] is *true*", "and _subject_.[[Strict]] is *false*")
        body = generate(read_algorithms(changed))[REFERENCES]
        self.assertIn("! success && ! strict", body)
        before = "1. If _V_.[[ThisValue]] is ~empty~, return *false*.\n          1. Return *true*."
        earlier = "1. If _V_.[[ThisValue]] is not ~empty~, return *true*; otherwise return *false*."
        self.assertIn(before, SNAPSHOT)
        old = read_algorithms(SNAPSHOT.replace(before, earlier))
        self.assertEqual(generate(old)[REFERENCES], REFERENCES.read_text())

    def test_identifier_lookup_checks_the_receiver_scope_and_effects(self):
        renamed = SNAPSHOT.replace("_envRec_", "_record_").replace("_N_", "_identifier_")
        renamed = renamed.replace("_bindingObject_", "_owner_").replace("_exists_", "_present_")
        self.assertEqual(generate(read_algorithms(renamed))[BINDINGS], BINDINGS.read_text())
        for before, after in [
                ("Object Environment Record _envRec_</dd>", "Global Environment Record _envRec_</dd>"),
                ("Object Environment Record _envRec_</dd>", "Object Environment Record _N_</dd>"),
                ("_envRec_.[[BindingObject]]", "_N_.[[BindingObject]]"),
                ("? HasProperty(_bindingObject_", "! HasProperty(_bindingObject_"),
                ("? Get(_unscopables_, _N_)", "? Get(_foundBinding_, _N_)"),
                ("%Symbol.unscopables%", "%Symbol.iterator%"),
                ("_unscopables_ is an Object", "_unscopables_ is *true*"),
                ("_bindingObject_, _N_, _V_, _S_", "_bindingObject_, _N_, _S_, _V_"),
                ("GetIdentifierReference(_outer_", "GetIdentifierReference(_env_"),
                ("_env_.HasBinding(_name_)", "_env_.HasBinding(_strict_)")]:
            with self.subTest(change=after):
                self.assertIn(before, SNAPSHOT)
                with self.assertRaises(ValueError):
                    generate(read_algorithms(SNAPSHOT.replace(before, after)))

    def test_concrete_methods_cannot_match_by_name_alone(self):
        rule = next(a for a in read_algorithms(SNAPSHOT) if a.name == "HasBinding")
        receiver = {"Param": {"name": "envRec", "ty": "an Object Environment Record", "kind": {"Normal": {}}}}
        head = {"ConcreteMethodHead": {"concMethodName": "HasBinding", "receiver": receiver,
                                     "params": [{"Param": {"name": "N", "ty": "a String", "kind": {"Normal": {}}}}],
                                     "retTy": "either a normal completion containing a Boolean or a throw completion"}}
        self.assertEqual(signature(head, rule.receiver), rule.header)
        self.assertEqual(operation_name(head), "ObjectEnvironmentRecord.HasBinding")
        receiver["Param"]["ty"] = "a Global Environment Record"
        self.assertEqual(operation_name(head), "GlobalEnvironmentRecord.HasBinding")
        with self.assertRaisesRegex(ValueError, "receiver"):
            signature(head, rule.receiver)

    def test_descriptor_refinement_requires_the_right_evidence_and_effects(self):
        for before, after in [
                ("If _desc_ is *undefined*", "If _desc_ is *null*"),
                ("IsDataDescriptor(_desc_)", "IsAccessorDescriptor(_desc_)"),
                ("Assert: IsAccessorDescriptor(_desc_)", "Assert: IsAccessorDescriptor(_parent_)"),
                ("If _getter_ is *undefined*", "If _getter_ is not *undefined*"),
                ("? Call(_getter_", "! Call(_getter_"),
                ("? Call(_setter_", "Call(_setter_"),
                ("_parent_.[[Get]](_P_, _Receiver_)", "_parent_.[[Get]](_Receiver_, _P_)"),
                ("_Receiver_.[[GetOwnProperty]](_P_)", "_O_.[[GetOwnProperty]](_P_)"),
                ("_Receiver_ does not currently", "_O_ does not currently"),
                ("Set _ownDesc_ to", "Set _parent_ to"),
                ("[[Writable]]: *true*", "[[Writable]]: _V_"),
                ("[[Enumerable]]: *true*", "[[Writable]]: *false*"),
                ("_P_, _valueDesc_)", "_P_, _existingDescriptor_)"),
                ('effects="user-code"', 'effects="unknown"')]:
            with self.subTest(before=before):
                self.assertIn(before, SNAPSHOT)
                with self.assertRaisesRegex(ValueError, "step"):
                    generate(read_algorithms(SNAPSHOT.replace(before, after)))

    def test_intervening_effect_invalidates_an_earlier_lookup(self):
        rule = next(a for a in read_algorithms(SNAPSHOT) if a.name == "OrdinarySetWithOwnDescriptor")
        edit = "  1. Perform ? CreateDataProperty(_Receiver_, _P_, _V_)."
        for i in (8, 9):
            with self.assertRaisesRegex(ValueError, "unjustified assertion"):
                steps = rule.steps[:i] + ("  " * (i - 8) + edit,) + rule.steps[i:]
                emit(replace(rule, steps=steps))

    def test_descriptor_literals_and_call_arguments_come_from_the_source(self):
        renamed = SNAPSHOT.replace("_Receiver_", "_thisValue_").replace("_desc_", "_propertyDesc_")
        self.assertEqual(generate(read_algorithms(renamed))[ORDINARY], ORDINARY.read_text())
        changed = renamed.replace("[[Enumerable]]: *true*", "[[Enumerable]]: *false*")
        changed = changed.replace("« _V_ »", "« *undefined* »")
        translated = generate(read_algorithms(changed))[ORDINARY]
        self.assertIn("NewData(value, true, false, true)", translated)
        self.assertIn("DataProperty(Undefined, true, false, true)", translated)
        self.assertIn("vm.call(f, receiver, [Undefined])", translated)

    def test_correction_does_not_cross_from_coalesce_to_assignment(self):
        both = SNAPSHOT.replace(FIX.after, FIX.before)
        repaired = translate(both, (*CORRECTIONS, FIX))
        self.assertIn("l_val == Null", repaired)
        self.assertIn("read.value == Number(JSNumber::zero(false))", repaired)
        self.assertEqual(repaired.count(FIX.reason), 1)

    def test_a_pair_of_boolean_guards_must_describe_equality(self):
        joint = "If _x_ and _y_ are both *true* or both *false*, return *true*."
        first = "If _x_ is *true* and _y_ is *true*, return *true*."
        second = "If _x_ is *false* and _y_ is *false*, return *true*."
        split = SNAPSHOT.replace(joint, first + "\n          1. " + second)
        self.assertIn(second, split)
        self.assertEqual(translate(split), translate(SNAPSHOT))
        with self.assertRaisesRegex(ValueError, "do not describe equality"):
            translate(split.replace(second, second.replace("_y_ is *false*", "_y_ is *true*")))

    def test_earlier_returns_and_else_require_terminal_paths(self):
        rule = next(a for a in read_algorithms(SNAPSHOT) if a.name == "BigInt::equal")
        for separator in ["; otherwise ", "; otherwise, ", ". Otherwise, "]:
            compact = "1. If ℝ(_x_) = ℝ(_y_), return *true*" + separator + "return *false*."
            self.assertEqual(emit(replace(rule, steps=(compact,))), emit(rule))
        removed = EARLIER_BRANCH.replace("          1. Return ? GetValue(_rRef_).\n        1. Else,", "        1. Else,")
        with self.assertRaisesRegex(ValueError, "two terminal branches"):
            translate(removed)

    def test_earlier_host_rule_needs_the_linked_normative_replacement(self):
        rule = next(a for a in read_algorithms(SNAPSHOT) if a.name == "ToBoolean")
        earlier = replace(rule, steps=(*rule.steps[:2], NOTE, rule.steps[-1]))
        text = f"""<emu-annex id="sec-additional-ecmascript-features-for-web-browsers" namespace="annexB" normative>
  <p>{WEB_SCOPE}</p>
  <emu-annex id="{ANNEX}">
    <h1>Changes to ToBoolean</h1>
    <p>The following step replaces step <emu-xref href="#{INSERTION}"></emu-xref> of ToBoolean:</p>
    <emu-alg replaces-step="{INSERTION}">
      {rule.steps[3]}
    </emu-alg>
  </emu-annex>
</emu-annex>"""
        self.assertEqual(web_replacement(earlier, text), rule)
        changed = web_replacement(earlier, text.replace("return *false*", "return *true*"))
        self.assertNotEqual(emit(changed), emit(rule))
        for bad in ["", text * 2, text.replace(WEB_SCOPE, "Informative."), text.replace("Changes to", "Other")]:
            with self.assertRaises(ValueError):
                web_replacement(earlier, bad)

    def test_typeof_internal_method_correction_is_scoped_to_the_older_step(self):
        rule = next(a for a in read_algorithms(SNAPSHOT) if a.name == "typeof")
        older = replace(rule, steps=(*rule.steps[:-4], TYPE_NOTE, CALL_METHOD.before, rule.steps[-1]))
        annex = f"""<emu-annex id="sec-additional-ecmascript-features-for-web-browsers" namespace="annexB" normative>
  <p>{WEB_SCOPE}</p>
  <emu-annex id="{TYPE_ANNEX}">
    <h1>Changes to the `typeof` Operator</h1>
    <p>The following step replaces step <emu-xref href="#{TYPE_INSERTION}"></emu-xref> of <emu-xref href="#{rule.clause}">the evaluation semantics for `typeof`</emu-xref>:</p>
    <emu-alg replaces-step="{TYPE_INSERTION}">
      {rule.steps[-3]}
    </emu-alg>
  </emu-annex>
</emu-annex>"""
        with self.assertRaisesRegex(ValueError, "internal method"):
            emit(web_replacement(older, annex))
        repaired, = correct([older], [CALL_METHOD])
        self.assertEqual(web_replacement(repaired, annex), rule)
        with self.assertRaisesRegex(ValueError, "unrecognized typeof"):
            web_replacement(repaired, annex.replace(rule.clause, "another-rule"))
        with self.assertRaisesRegex(ValueError, "stale"):
            correct([rule], [CALL_METHOD])
        # A change to arbitrary candidate bytes must never enable the overlay.
        candidate = SNAPSHOT.replace(CALL_METHOD.after, CALL_METHOD.before)
        with self.assertRaisesRegex(ValueError, "internal method"):
            agreement(candidate.encode())

    def test_typeof_checks_the_read_and_discharges_the_object_assertion(self):
        rule = next(a for a in read_algorithms(SNAPSHOT) if a.name == "typeof")
        renamed = replace(rule, steps=tuple(s.replace("_val_", "_argument_") for s in rule.steps))
        self.assertEqual(emit(rule), emit(renamed))
        for old, bad in [
                ("? Evaluation", "! Evaluation"), ("IsUnresolvableReference", "IsPropertyReference"),
                ("? GetValue(_val_)", "! GetValue(_val_)"), ("is a Boolean", "is a BigInt"),
                ("an Object.", "a Number."), ("[[IsHTMLDDA]]", "[[Call]]"),
                ('*"undefined"*', '*"unrecognized"*')]:
            with self.subTest(old=old), self.assertRaises(ValueError):
                emit(replace(rule, steps=tuple(s.replace(old, bad) for s in rule.steps)))
        with self.assertRaisesRegex(ValueError, "unjustified"):
            emit(replace(rule, steps=rule.steps[:4] + rule.steps[5:]))

    def test_missing_or_duplicate_clause(self):
        with self.assertRaisesRegex(ValueError, "missing clauses: sec-toboolean"):
            read_algorithms(SNAPSHOT.replace('id="sec-toboolean"', 'id="other"'))
        section = clauses(SNAPSHOT, ["sec-toboolean"])["sec-toboolean"]
        with self.assertRaisesRegex(ValueError, "sec-toboolean: duplicate"):
            read_algorithms(SNAPSHOT + "\n" + section)
        with self.assertRaisesRegex(ValueError, "missing arguments"):
            read_algorithms(SNAPSHOT + SNAPSHOT)

    def test_read_only_rules_reject_an_unbound_name_or_a_value_as_a_reference(self):
        rule = next(r for r in read_algorithms(SNAPSHOT) if r.name == "===")
        for step, name, reason in [(4, "_missing_", "unsupported term '_missing_'"),
                                   (4, "_lVal_", "expected reference or value"),
                                   (3, "_lRef_", "duplicate binding")]:
            with self.subTest(name=name):
                bad = change_step(rule, step, rule.steps[step - 1].replace("_rRef_", name))
                with self.assertRaisesRegex(ValueError, reason):
                    translate(bad)

    def test_reject_unrecognized_source(self):
        cases = [
            ("_x_: a Number,", "_x_: a BigInt,", "unexpected signature"),
            ("`&amp;&amp;`", "`&amp;`", "unexpected or duplicate production"),
            ("1. Perform ? GetValue(_expr_).", "1. Suspend.", "sec-void-operator.*step 2: unsupported step"),
            ("1. Perform ? GetValue(_expr_).", "1. Perform ! GetValue(_expr_).", "unsupported expression"),
            ("_expr_ be ? Evaluation", "_expr_ be Evaluation", "unsupported expression"),
            ("the first |AssignmentExpression|", "|AssignmentExpression|", "unsupported term"),
            ("SameValueNonNumber(_x_, _y_)", "Other(_x_, _y_)", "expected the SameType"),
            ("Assert: SameType(_x_, _y_)", "Assert: SameType(_x_, _x_)", "expected the SameType assertion"),
            ("1. NOTE: All other ECMAScript language values are compared by identity.",
             "1. If NOTE: All other ECMAScript language values are compared by identity, return *false*.",
             "expected the identity rule"),
            ("the same code units", "the same code points", "expected Boolean test"),
            ("ℝ(_x_) = ℝ(_y_)", "ℝ(_x_) < ℝ(_y_)", "expected Boolean test"),
            ("[[IsHTMLDDA]]", "[[OtherSlot]]", "unknown normative-optional"),
        ]
        for before, after, reason in cases:
            with self.subTest(change=after):
                self.assertIn(before, SNAPSHOT)
                with self.assertRaisesRegex(ValueError, reason):
                    translate(SNAPSHOT.replace(before, after))

    def test_corrections_are_local_and_unambiguous(self):
        for source, fixes, reason in [
            (SNAPSHOT, [FIX], "stale"),
            (BROKEN, [replace(FIX, production="other")], "stale"),
            (BROKEN, [FIX, FIX], "conflicting"),
            (BROKEN, [replace(FIX, reason="")], "need a reason"),
            (BROKEN, [replace(FIX, after=FIX.after + "\n1. Return _lVal_.")], "single changed step"),
            (BROKEN, [replace(FIX, after="  " + FIX.after)], "single changed step"),
            (BROKEN, [replace(FIX, after="1. Unsupported.")], "unsupported step"),
        ]:
            with self.subTest(reason=reason), self.assertRaisesRegex(ValueError, reason):
                translate(source, (*CORRECTIONS, *fixes))
        algorithms = read_algorithms(BROKEN)
        rule = next(a for a in algorithms if a.production == FIX.production)
        with self.assertRaisesRegex(ValueError, "ambiguous"):
            correct([replace(rule, steps=rule.steps * 2)], [FIX])


class SourceMap(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rules = read_algorithms(SNAPSHOT)
        cls.named = {rule.name: rule for rule in cls.rules}
        cls.effective = {rule.name: rule for rule in correct(cls.rules, CORRECTIONS)}
        cls.declarations = contracts.pinned()
        cls.interfaces = contracts.catalog(cls.declarations, cls.rules)
        cls.generated = generate(cls.rules)
        cls.index = source_map.build(SNAPSHOT, cls.declarations, cls.rules, CORRECTIONS, cls.generated, snippets)

    def test_instantiation_receivers_parameters_and_chains(self):
        g = instantiation_grammar
        family = syntax_families.BY_METHOD[g.CREATE]
        rules = [r for r in self.rules if r.clause in g.METHOD]
        rows = family.routes()
        self.assertEqual((len(rows), len(rules), len(g.EXPLICIT), sum(len(r.steps) for r in rules)), (12, 12, 16, 50))
        self.assertEqual(sum("delegate" in edge for _, sites in rows for edge in sites.values()), 4)
        self.assertEqual(self.generated[instantiation_model.OUTPUT].split("import self::instantiation_rules;\n\n")[1],
                         instantiation_model.dispatch(rules[::-1]) + "\n")
        for alt, sites in rows:
            name = sites[g.CREATE]["target"]
            body = explain(name, self.rules, CORRECTIONS, self.generated)
            if alt.node == g.HOIST:
                self.assertIn(f"Implicit delegation to |{alt.children[0]}|", body)
            else:
                self.assertIn(f"Return {g.IMPLEMENT[alt.node]} of |{alt.node}|", body)
        writes = []
        for r in rules:
            decl = self.interfaces[g.METHOD[r.clause]]
            self.assertEqual((decl.receiver, decl.inputs, decl.result, decl.required, decl.completion),
                             ("Node", ("Environment", "PrivateEnvironment|Null"), "PlainFunction", 2, False))
            for _, sites in check_rule(r, self.interfaces).values():
                for call, data in sites:
                    self.assertFalse(any(a["refine"] for a in data["arguments"]))
                    if call.name == "OrdinaryFunctionCreate":
                        args = [a["inferred"] for a in data["arguments"]]
                        self.assertEqual(args, ["Object", "List<CodePoint>", "FormalParameters",
                                                instantiation_model.KINDS[r.production.split()[0]][1],
                                                "ThisKind", *decl.inputs])
                    if call.marker:
                        self.assertEqual((call.marker, call.name), ("!", "DefinePropertyOrThrow"))
                        self.assertIn("Instantiate::generator_write", data["normal"])
                        writes.append(data["normal_from"])
        self.assertEqual(writes, [[(3,)], [(2,)], [(3,)], [(2,)]])

    def test_instantiation_binds_source_body_name_and_brand(self):
        g = instantiation_grammar
        r = self.named["GeneratorDeclaration[0,0].InstantiateGeneratorFunctionObject"]
        def edit(r, a, b):
            lines = tuple(s.replace(a, b) for s in r.steps)
            self.assertNotEqual(lines, r.steps)
            return replace(r, steps=lines)

        for a, b in (("StringValue", "BoundNames"), ("|GeneratorDeclaration|", "|GeneratorBody|"),
                     ("%GeneratorFunction.prototype%", "%Function.prototype%"),
                     ("|FormalParameters|, |GeneratorBody|", "|GeneratorBody|, |FormalParameters|"),
                     ("~non-lexical-this~", "~lexical-this~"), ("_env_, _privateEnv_", "_privateEnv_, _env_"),
                     ("_name_)", "_sourceText_)"), ("%GeneratorPrototype%", "%GeneratorFunction.prototype%"),
                     ("_F_, *\"prototype\"*", "_prototype_, *\"prototype\"*"),
                     ("! DefinePropertyOrThrow", "? DefinePropertyOrThrow"), ("[[Value]]: _prototype_", "[[Value]]: _F_"),
                     ("Return _F_", "Return _prototype_"), ("_name_", "_env_")):
            with self.subTest(step=a), self.assertRaises(ValueError):
                check_rule(edit(r, a, b), self.interfaces)
        self.assertIn("GeneratorPrototype, false, false, false", emit(edit(r, "*true*", "*false*"))[0])
        default = self.named["GeneratorDeclaration[1,0].InstantiateGeneratorFunctionObject"]
        with self.assertRaises(ValueError):
            emit(edit(default, '"default"', '"*default*"'))
        dispatch = self.named["GeneratorDeclaration[0,0].InstantiateFunctionObject"]
        with self.assertRaises(ValueError):
            emit(edit(dispatch, "InstantiateGenerator", "InstantiateAsyncGenerator"))
        for method in (g.CREATE, g.IMPLEMENT["GeneratorDeclaration"], "OrdinaryFunctionCreate"):
            changed = replace(self.interfaces[method], result="Object")
            with self.assertRaises(ValueError):
                check_rule(dispatch if method in g.OPS else r, {**self.interfaces, method: changed})

    def test_instantiation_aliases_are_scoped_to_whole_clauses(self):
        g = instantiation_grammar
        sections = clauses(SNAPSHOT, g.HEADERS)
        draft = SNAPSHOT
        for key, name in g.ALIASES.items():
            moved = re.sub(r'<emu-clause [^>]*>', f'<emu-clause id="{name}" oldids="{key}" type="sdo">',
                           sections[key], count=1)
            for op, alias in g.RENAME.items():
                moved = moved.replace(op, alias)
            draft = draft.replace(sections[key], moved)
        aligned = g.align(draft)
        self.assertEqual(clauses(aligned, {BLOCK_INIT: None}), clauses(SNAPSHOT, {BLOCK_INIT: None}))
        rows = read_algorithms(aligned, headers={}, productions=g.PRODUCTIONS)
        for rule in rows:
            self.assertEqual(emit(rule), emit(self.named[rule.name]))
        for text in (draft.replace("oldids=", "obsolete="),
                     draft.replace("Return InstantiateGeneratorDeclaration", "Return InstantiateGeneratorFunctionObject"),
                     draft + "\n" + sections[next(iter(g.METHOD))]):
            with self.assertRaises(ValueError):
                g.align(text)

    def test_instantiation_tree_requires_both_handles_and_exact_descriptors(self):
        g, tree = instantiation_grammar, instantiation_tree
        for clause, op in g.METHOD.items():
            for prod, group in g.GROUPS[op].items():
                r = self.named[g.PRODUCTIONS[clause][prod]]
                for alt in group:
                    head = tree.heading(alt)
                    raw = json.dumps(tree.pattern(alt), default=lambda c: c.cases[int(c.label != "w")][0])
                    obj = {"head": head, "body": json.loads(raw)}
                    found = {}
                    tree.collect(found, alt.target, head, obj)
                    self.assertIs(found[alt.target], obj)
                    self.assertIn(alt.target, tree.witness(r, alt, obj))
                    for a, b in (('"isStatic": false', '"isStatic": true'), ('"name": "env"', '"name": "privateEnv"'),
                                 ('"subIdx": 0', '"subIdx": 1'), ('"idx": 0', '"idx": false')):
                        if a in json.dumps(head):
                            with self.assertRaises(ValueError):
                                tree.collect({}, alt.target, json.loads(json.dumps(head).replace(a, b)), obj)
                    for a, b in (('"name": "env"', '"name": "privateEnv"'), ('"s": "default"', '"s": "*default*"'),
                                 ('"name": "FormalParameters"', '"name": "GeneratorBody"'),
                                 ('"check": false', '"check": true'), ('"name": "Value"', '"name": "Get"'),
                                 ('"base": "GeneratorPrototype"', '"base": "Object"')):
                        if a in raw:
                            with self.assertRaises(ValueError):
                                tree.witness(r, alt, {"body": json.loads(raw.replace(a, b, 1))})

    def test_constructor_kind_and_prototype_definitions(self):
        from check_calls import argument
        test, make = self.named["IsConstructor"], self.named["MakeConstructor"]
        self.assertEqual((test.clause, make.clause), (IS_CTOR, PROMOTE))
        self.assertEqual([destination(r) for r in (test, make)], [PROMOTION, PROMOTION])
        verify({PROMOTION: self.generated[PROMOTION]})
        self.assertEqual(self.interfaces[make.name].required, 1)
        self.assertEqual(self.interfaces[make.name].inputs, ("Function", "Boolean", "Object"))
        kind = emit(test)[0]
        self.assertIn("has_construct(id)", kind)
        self.assertNotIn("has_call(id)", kind)
        query = tuple(s.replace("[[Construct]]", "[[Call]]") for s in test.steps)
        with self.assertRaises(ValueError):
            emit(replace(test, steps=query))
        changed = replace(test, steps=tuple(s.replace("*true*", "*false*") for s in test.steps))
        self.assertIn("if has_construct(id) { false }", emit(changed)[0])
        plan = promotion_model.read(make)
        self.assertEqual((plan.ordinary, plan.builtin, plan.kind),
                         ("ECMAScriptConstruct", "BuiltinConstruct", "BaseConstructor"))
        self.assertEqual((plan.prior, plan.default), ("false", "true"))
        self.assertEqual((plan.back, plan.forward), (("false", "true"), ("false", "false")))
        checked = check_rule(make, self.interfaces)
        sites = [call for _, xs in checked.values() for _, call in xs]
        self.assertEqual([d["name"] for d in sites],
                         ["IsConstructor", "OrdinaryObjectCreate", "DefinePropertyOrThrow", "DefinePropertyOrThrow"])
        self.assertEqual([d["arguments"][0]["text"] for d in sites[2:]], ["_prototype_", "_F_"])
        self.assertEqual(sites[2]["normal_from"], [(5, 1)])
        self.assertIn("Promotion::possible", sites[3]["normal"])
        desc = sites[3]["arguments"][2]["text"]
        for name, ty in (("_writablePrototype_", "String"), ("_prototype_", "Boolean")):
            variables = {"_writablePrototype_": "Boolean", "_prototype_": "Object", name: ty}
            with self.assertRaises(ValueError):
                argument(desc, "Descriptor", variables, self.interfaces)

    def test_constructor_step_order_and_choices(self):
        rule = self.named["MakeConstructor"]

        def edit(i, old, new):
            steps = list(rule.steps)
            self.assertIn(old, steps[i - 1])
            steps[i - 1] = steps[i - 1].replace(old, new)
            return replace(rule, steps=tuple(steps))

        for i, old, bad in (
            (1, "an ECMAScript", "a built-in"), (2, "IsConstructor", "IsCallable"),
            (3, "does not have", "has"), (4, "[[Construct]]", "[[Call]]"),
            (5, "Else", "Otherwise"), (6, "_F_", "_other_"), (7, "~base~", "~other~"),
            (8, "is not present", "is *false*"), (9, "not present", "present"),
            (10, "%Object.prototype%", "%Function.prototype%"),
            (11, "*\"constructor\"*", "*\"prototype\"*"), (11, "_F_", "_prototype_"),
            (11, "_writablePrototype_", "*true*"), (12, "!", "?"), (12, "_prototype_", "_F_"),
            (12, "[[Configurable]]", "[[Enumerable]]"), (13, "~unused~", "_F_"),
        ):
            wrong = edit(i, old, bad)
            with self.subTest(step=i, old=old):
                with self.assertRaises(ValueError):
                    emit(wrong)
                with self.assertRaises(ValueError):
                    check_rule(wrong, self.interfaces)
        for i, old, new, expected in (
            (2, "*false*", "*true*", "t.construct.is_some()) = true"),
            (4, "sec-ecmascript", "sec-built-in", "ECMAScriptCall => BuiltinConstruct"),
            (6, "sec-built-in", "sec-ecmascript", "BuiltinCall => ECMAScriptConstruct"),
            (7, "~base~", "~derived~", "method, DerivedConstructor"),
            (8, "*true*", "*false*", "None => false"),
            (11, "*true*", "*false*", "Object(t.id), writable, false, false"),
            (12, "*false*", "*true*", "Object(id), writable, true, true"),
        ):
            self.assertIn(expected, promotion_model.emit(edit(i, old, new)))
        renamed = SNAPSHOT.replace("_F_", "_fun_").replace("_prototype_", "_p_").replace("_writablePrototype_", "_w_")
        (same,) = read_algorithms(renamed, headers={PROMOTE: rule.header}, productions={})
        check_rule(same, self.interfaces)
        self.assertEqual(emit(same), emit(rule))

    def test_constructor_tree_positions_and_flags(self):
        r = self.named["MakeConstructor"]
        pattern, assertion = promotion_tree.pattern(r)

        def sample(choice):
            second = {"builtin", "prior", "prototype_enumerable", "prototype_configurable", "constructor_enumerable"}
            return choice.cases[int(choice.label in second)][0]

        raw = json.dumps(pattern, default=sample)
        proof = promotion_tree.witness(r, json.loads(raw), [assertion])
        self.assertIn("Object(t.id), w, false, true", proof)
        self.assertIn("Object(chosen), w, false, false", proof)
        self.assertIn("BuiltinCall => BuiltinConstruct", proof)
        with self.assertRaises(ValueError):
            promotion_tree.witness(r, json.loads(raw), [])
        for old, wrong in (('"check": false', '"check": true'), ('"s": "constructor"', '"s": "prototype"'),
                           ('"props": ["prototype"]', '"props": []'),
                           ('"name": "Writable"', '"name": "Enumerable"')):
            self.assertIn(old, raw)
            changed = json.loads(raw.replace(old, wrong, 1))
            with self.assertRaises(ValueError):
                promotion_tree.witness(r, changed, [assertion])

    def test_string_iterator_reads_the_captured_loop(self):
        r = self.named["String.prototype[Symbol.iterator]"]
        self.assertEqual(destination(r), STRING_ITERATOR)
        verify({STRING_ITERATOR: self.generated[STRING_ITERATOR]})
        sites = check_rule(r, self.interfaces)
        (cp, args), = sites[(4, 3, 1)][1]
        self.assertEqual((cp.name, [x["inferred"] for x in args["arguments"]]), ("CodePointAt", ["String", "Index"]))
        (_, resume), (_, result) = sites[(4, 3, 5)][1]
        self.assertEqual((resume["declared_result"], resume["result"]), ("Value", "Value|Empty"))
        self.assertEqual(result["arguments"][0]["inferred"], "String")
        self.assertEqual(sites[(4, 4)][1][0][1]["arguments"][0]["inferred"], "Unused")
        for i in range(len(r.steps)):
            with self.subTest(missing=i + 1), self.assertRaises(ValueError):
                emit(replace(r, steps=r.steps[:i] + r.steps[i + 1:]))
        for i, old, new in (
            (2, "? Require", "! Require"), (3, "_O_", "_s_"), (4, "captures _s_", "captures _O_"),
            (5, "_len_", "_s_"), (6, "0", "1"), (7, "&lt;", "&le;"), (8, "_position_", "_len_"),
            (9, "_cp_.[[CodeUnitCount]]", "1"), (10, "to _nextIndex_", "to _len_"),
            (11, "_nextIndex_", "_position_"), (12, "_resultString_", "_s_"),
            (12, "? GeneratorYield", "! GeneratorYield"), (13, "~unused~", "*undefined*"),
            (14, "_closure_", "_s_"), (14, "StringIteratorPrototype", "MapIteratorPrototype"),
        ):
            steps = list(r.steps)
            self.assertIn(old, steps[i - 1])
            steps[i - 1] = steps[i - 1].replace(old, new)
            with self.subTest(step=i, old=old), self.assertRaises(ValueError):
                emit(replace(r, steps=tuple(steps)))
        renamed = replace(r, steps=tuple(s.replace("_position_", "_offset_") for s in r.steps))
        self.assertEqual(generator_model.read(renamed).code, generator_model.read(r).code)
        changed = replace(r, steps=tuple(s.replace("*false*", "*true*") for s in r.steps))
        self.assertIn("YieldValue(Str(item), true", generator_model.read(changed).code)
        self.assertIn("YieldValue(Str(item), true", string_iteration.compare(changed))

    def test_string_iterator_tree_checks_the_substring_and_effects(self):
        rule = self.named["String.prototype[Symbol.iterator]"]
        raw = json.dumps(string_iteration_tree.pattern(), default=lambda c: c.cases[-1][0])
        audit(rule, scan(json.loads(raw)), {})
        for flag, expected in (("FalseLiteral", "false"), ("TrueLiteral", "true")):
            proof = generator_tree.witness(rule, json.loads(raw.replace("FalseLiteral", flag)), [])
            self.assertIn("YieldValue(Str(substring(text, i, j)), " + expected, proof)
        for old, new in (("captured", "params"), ("LessThan", "LessThanOrEqual"), ("CodeUnitCount", "CodePoint"),
                         ("from", "to"), ('"check": true', '"check": false'), ("unused", "empty"),
                         ("StringIteratorPrototype", "IteratorPrototype")):
            self.assertIn(old, raw)
            with self.subTest(changed=old), self.assertRaises(ValueError):
                generator_tree.witness(rule, json.loads(raw.replace(old, new, 1)), [])

    def test_module_items_propagate_and_publish_to_the_environment_after_evaluation(self):
        def checked(name):
            calls = check_rule(self.named[name], self.interfaces)
            return [(s, data) for _, pairs in calls.values() for s, data in pairs]

        self.assertEqual(source_map.saved_uses(self.named["module_body"])[3]["origins"], [(1,)])
        self.assertEqual([(s.base, s.marker, s.captured) for s, _ in checked("module_sequence") if s.kind == "syntax"],
                         [("|ModuleItemList|", "?", False), ("|ModuleItem|", "", True)])
        self.assertEqual(checked("export_names"), [])
        for label, symbol in statement_schema.FORWARD.items():
            self.assertEqual([(s.name, s.base, s.marker) for s, _ in checked(label)], [("Evaluation", f"|{symbol}|", "?")])
        sites = checked("export_default")
        self.assertEqual([s.name for s, _ in sites],
                         ["IsAnonymousFunctionDefinition", "NamedEvaluation", "Evaluation", "GetValue", "InitializeBoundName"])
        self.assertEqual(sites[1][0].args, ('*"default"*',))
        self.assertEqual(sites[-1][0].args, (r'*"\*default\*"*', "_value_", "_env_"))
        self.assertEqual([a["inferred"] for a in sites[-1][1]["arguments"]], ["String", "Value", "Environment"])
        self.assertEqual([s.name for s, _ in checked("export_class")],
                         ["BindingClassDeclarationEvaluation", "BoundNames", "InitializeBoundName"])
        init = checked("InitializeBoundName")
        self.assertEqual([(s.name, s.marker) for s, _ in init],
                         [("InitializeBinding", "!"), ("ResolveBinding", "?"), ("PutValue", "?")])
        self.assertEqual(init[0][1]["normal_from"], [(1,)])
        self.assertEqual(init[0][1]["receiver"]["inferred"], "Environment")
        self.assertIn("LocalRecord::bound_name", init[0][1]["normal"])
        for name, operation in (("InitializeBoundName", "InitializeBinding"), ("InitializeBoundName", "PutValue"),
                                ("export_class", "BoundNames"), ("export_class", "BindingClassDeclarationEvaluation"),
                                ("export_default", "NamedEvaluation"), ("export_default", "InitializeBoundName")):
            changed = {**self.interfaces, operation: replace(self.interfaces[operation], result="Boolean")}
            with self.subTest(operation=operation), self.assertRaises(ValueError):
                check_rule(self.named[name], changed)

    def test_module_source_tracks_names_branches_and_markers(self):
        for name, step, old, new in (
            ("empty_module", 1, "*undefined*", "~empty~"), ("module_body", 2, "normal", "abrupt"),
            ("module_body", 2, "and", "or"), ("module_body", 4, "?", "!"),
            ("module_sequence", 1, "?", "!"), ("module_sequence", 2, "|ModuleItem|", "|ModuleItemList|"),
            ("module_sequence", 3, "_s_, _sl_", "_sl_, _s_"), ("import_declaration", 1, "~empty~", "~unused~"),
            ("export_names", 1, "~empty~", "*undefined*"), ("export_class", 2, "sole", "first"),
            ("export_class", 3, "is", "is not"), ("export_class", 5, "_env_", "*undefined*"),
            ("export_default", 2, '"default"', '"Default"'), ("export_default", 5, "_value_", "_other_"),
            ("export_default", 6, "LexicalEnvironment", "VariableEnvironment"),
            ("export_default", 7, r"\*default\*", "default"), ("export_default", 7, "?", "!"),
            ("InitializeBoundName", 1, "is not", "is"), ("InitializeBoundName", 2, "!", "?"),
            ("InitializeBoundName", 4, "_name_", "_value_"), ("InitializeBoundName", 5, "_lhs_", "_name_"),
        ):
            rule = self.named[name]
            steps = list(rule.steps)
            self.assertIn(old, steps[step - 1])
            steps[step - 1] = steps[step - 1].replace(old, new)
            with self.subTest(name=name, step=step), self.assertRaises(ValueError):
                emit(replace(rule, steps=tuple(steps)))
        bound = self.named["InitializeBoundName"]
        early = replace(bound, steps=bound.steps[:3] + ("1. Else,",) + tuple("  " + s for s in bound.steps[3:]))
        self.assertEqual(statement_model.compare(bound), statement_model.compare(early, earlier=True))
        with self.assertRaises(ValueError):
            emit(early)
        for name in ("module_sequence", "module_body", "export_class", "export_default"):
            r = self.named[name]
            renamed = replace(r, steps=tuple(re.sub(r"_([a-zA-Z]+)_", r"_new\1_", s) for s in r.steps))
            self.assertEqual(emit(r), emit(renamed))
            check_rule(renamed, self.interfaces)

    def test_module_tree_checks_optional_and_grouped_targets(self):
        t = tree_patterns
        grammar = "Module :\n  ModuleBody?\n\nModuleBody :\n  ModuleItemList\n"

        def header(lhs, i=0, sub=0):
            target = t.node("Target", lhsName=lhs, idx=i, subIdx=sub)
            return t.node("SyntaxDirectedOperationHead", target=target, methodName="Evaluation", isStatic=False,
                          withParams=[], retTy="unknown")

        empty = self.named["empty_module"]
        obj = {"head": header("Module"), "body": t.steps(t.returns(t.node("UndefinedLiteral")))}
        self.assertIn("tree_empty_module", statement_tree.witness(empty, obj, grammar, []))
        with self.assertRaises(ValueError):
            statement_tree.witness(empty, {**obj, "head": header("Module", sub=1)}, grammar, [])
        body = self.named["module_body"]
        obj = {"head": header("ModuleBody"), "body": statement_tree.module_body()}
        self.assertIn("tree_module_body", statement_tree.witness(body, obj, grammar, []))
        self.assertEqual(len(export_tree.HEADS), 8)
        rule = self.named["export_names"]
        targets = export_tree.GROUPS[rule.production]
        self.assertEqual([(a.index, a.sub) for a in targets], [(0, 0), (0, 1), (1, 0)])
        found = {}
        for alt in targets:
            bundle = {"head": header(alt.node, alt.index, alt.sub), "body": t.steps(t.returns(t.node("EnumLiteral", name="empty")))}
            export_tree.collect(found, alt.target, bundle)
            self.assertIn("tree_export_names", export_tree.witness(rule, alt, bundle["body"], []))
            with self.assertRaises(ValueError):
                export_tree.collect(found, alt.target, bundle)
            with self.assertRaises(ValueError):
                export_tree.collect({}, alt.target, {"head": header(alt.node, alt.index, False)})
            with self.assertRaises(ValueError):
                export_tree.collect({}, alt.target, {"head": header(alt.node, alt.index, 1 - alt.sub)})
        self.assertEqual(len(found), 3)
        self.assertIn("tree_initialize_given", export_tree.initialize(export_tree.initialization()))
        for old, new in (("InitializeBinding", "SetMutableBinding"), ('"check": false', '"check": true'),
                         ('"lhs"', '"value"'), ("ResolveBinding", "GetValue")):
            raw = json.dumps(export_tree.initialization())
            self.assertIn(old, raw)
            with self.subTest(change=old), self.assertRaises(ValueError):
                export_tree.initialize(json.loads(raw.replace(old, new, 1)))
        for label, make, bad in (
            ("export_default", export_tree.default, (("GetValue", "PutValue"), ('"default"', '"*default*"'),
                                                     ("LexicalEnvironment", "VariableEnvironment"))),
            ("export_class", export_tree.class_export, (("SoleElementExpression", "FirstElementExpression"),
                                                       ("*default*", "default"), ("BoundNames", "StringValue"))),
        ):
            rule = self.named[label]
            alt, = export_tree.GROUPS[rule.production]
            self.assertIn("tree_" + label, export_tree.witness(rule, alt, make(), []))
            for old, new in bad:
                raw = json.dumps(make())
                self.assertIn(old, raw)
                with self.subTest(change=old), self.assertRaises(ValueError):
                    export_tree.witness(rule, alt, json.loads(raw.replace(old, new, 1)), [])

    def test_sequence_propagates_prefix_captures_item_and_refuses_transposition(self):
        r = self.named["sequence"]
        checked = check_rule(r, self.interfaces)
        sites = [(s, data) for _, pairs in checked.values() for s, data in pairs]
        self.assertEqual([(s.base, s.marker, s.captured) for s, _ in sites if s.name == "Evaluation"],
                         [("|StatementList|", "?", False), ("|StatementListItem|", "", True)])
        self.assertEqual([d["result"] for s, d in sites if s.name == "Evaluation"], ["Value|Empty"] * 2)
        end, = [d for s, d in sites if s.name == "UpdateEmpty"]
        self.assertEqual([a["inferred"] for a in end["arguments"]], ["Completion", "Value|Empty"])
        renamed = replace(r, steps=tuple(s.replace("_sl_", "_prefix_").replace("_s_", "_item_") for s in r.steps))
        self.assertEqual(emit(renamed), emit(r))
        self.assertEqual(statement_model.compare(r), statement_model.compare(renamed))
        check_rule(renamed, self.interfaces)
        for i, old, wrong in ((0, "?", "!"), (0, "|StatementList|", "|StatementListItem|"),
                              (1, "Completion(", "? "), (1, "|StatementListItem|", "|StatementList|"),
                              (2, "? UpdateEmpty", "UpdateEmpty"), (2, "_s_, _sl_", "_sl_, _s_"),
                              (2, "_sl_", "*undefined*")):
            steps = list(r.steps)
            self.assertIn(old, steps[i])
            steps[i] = steps[i].replace(old, wrong)
            with self.subTest(step=i, before=old), self.assertRaises(ValueError):
                emit(replace(r, steps=tuple(steps)))
        for name in ("empty_block", "empty_statement"):
            with self.subTest(name=name), self.assertRaises(ValueError):
                emit(replace(self.named[name], steps=("1. Return *undefined*.",)))

    def test_nonempty_block_preserves_the_original_and_publishes_the_child(self):
        r = self.named["block"]
        self.assertEqual(r.production, statement_schema.NONEMPTY)
        self.assertEqual(destination(r), STATEMENT_BLOCKS)
        checked = check_rule(r, self.interfaces)
        sites = [(p, s.name, s.captured, data["result"]) for p, (_, row) in checked.items() for s, data in row]
        self.assertEqual(sites, [
            ((2,), "NewDeclarativeEnvironment", False, "DeclarativeEnvironment"),
            ((3,), "BlockDeclarationInstantiation", False, "Unused"),
            ((5,), "Completion", False, "Completion"), ((5,), "Evaluation", True, "Completion"),
        ])
        self.assertEqual(source_map.saved_uses(r)[6]["origins"], [(5,)])
        self.assertIn("StatementList", source_map.uses(self.index, "BlockDeclarationInstantiation"))
        renamed = tuple(s.replace("_oldEnv_", "_out_").replace("_blockEnv_", "_new_")
                        .replace("_blockValue_", "_res_") for s in r.steps)
        copy = replace(r, steps=renamed)
        self.assertEqual(emit(r), emit(copy))
        self.assertEqual(statement_model.compare(r), statement_model.compare(copy))
        check_rule(copy, self.interfaces)
        for i, old, wrong in ((0, "LexicalEnvironment", "VariableEnvironment"), (1, "_oldEnv_", "_blockEnv_"),
                              (2, "_blockEnv_", "_oldEnv_"), (2, "StatementList", "StatementListItem"),
                              (3, "_blockEnv_", "_oldEnv_"), (4, "Completion(", "? "),
                              (4, "StatementList", "Block"), (5, "_oldEnv_", "_blockEnv_"),
                              (6, "?", "!"), (6, "_blockValue_", "_blockEnv_")):
            lines = list(r.steps)
            self.assertIn(old, lines[i])
            lines[i] = lines[i].replace(old, wrong)
            with self.subTest(step=i), self.assertRaises(ValueError):
                emit(replace(r, steps=tuple(lines)))
        for name in ("NewDeclarativeEnvironment", "BlockDeclarationInstantiation", "Evaluation"):
            catalog = dict(self.interfaces)
            catalog[name] = replace(catalog[name], result="Boolean")
            with self.subTest(name=name), self.assertRaises(ValueError):
                check_rule(r, catalog)

    def test_empty_block_is_the_absent_optional_statement_list(self):
        tree, t = statement_tree, tree_patterns
        grammar = ("Block[Yield, Await] :\n  `{` StatementList[?Yield, ?Await]? `}`\n\n"
                   "EmptyStatement :\n  `;`\n\nStatementList :\n  StatementListItem\n  StatementList StatementListItem\n")

        def parsed(lhs, alt, sub, body):
            target = t.node("Target", lhsName=lhs, idx=alt, subIdx=sub)
            head = t.node("SyntaxDirectedOperationHead", target=target, methodName="Evaluation", isStatic=False,
                          withParams=[], retTy="unknown")
            return {"head": head, "body": body}

        body = t.steps(t.returns(t.node("EnumLiteral", name="empty")))
        block = parsed("Block", 0, 0, body)
        semi = parsed("EmptyStatement", 0, 0, body)
        r = self.named["empty_block"]
        self.assertIn("tree_empty_block", tree.witness(r, block, grammar, []))
        self.assertEqual(tree.matches(r, [("a", semi), ("b", block)], grammar), [("b", block)])
        for sub in (1, 2, False, -1):
            with self.subTest(sub=sub), self.assertRaises(ValueError):
                tree.witness(r, parsed("Block", 0, sub, body), grammar, [])
        for wrong in (grammar.replace("StatementList[?Yield, ?Await]?", "StatementList"),
                      grammar.replace("StatementList[?Yield, ?Await]?", "First? Second?")):
            with self.assertRaises(ValueError):
                tree.witness(r, block, wrong, [])
        full = self.named["block"]
        obj = parsed("Block", 0, 1, tree.block())
        self.assertEqual(tree.matches(full, [("a", obj), ("b", block)], grammar), [("a", obj)])
        self.assertIn("tree_block", tree.witness(full, obj, grammar, []))
        raw = json.dumps(obj)
        for old, wrong in (("LexicalEnvironment", "VariableEnvironment"), ("oldEnv", "blockEnv"),
                           ("NewDeclarativeEnvironment", "NewObjectEnvironment"), ("StatementList", "Block"),
                           ("Completion", "NormalCompletion"), ('"check": true', '"check": false')):
            self.assertIn(old, raw)
            with self.subTest(before=old), self.assertRaises(ValueError):
                tree.witness(full, json.loads(raw.replace(old, wrong, 1)), grammar, [])
        seq = self.named["sequence"]
        obj = parsed("StatementList", 1, 0, tree.sequence())
        self.assertIn("tree_sequence", tree.witness(seq, obj, grammar, []))
        raw = json.dumps(obj)
        for old, wrong in (('"check": true', '"check": false'), ('"Completion"', '"UpdateEmpty"'),
                           ('"StatementListItem"', '"StatementList"'), ('"sl"', '"s"')):
            self.assertIn(old, raw)
            with self.subTest(before=old), self.assertRaises(ValueError):
                tree.witness(seq, json.loads(raw.replace(old, wrong, 1)), grammar, [])

    declaration_rules = {
        "reference_name", "reference_yield", "reference_await", "lexical_declaration", "comma_binding",
        "bare_binding", "value_binding", "pattern_binding", "InitializeBoundName",
        "export_names", "export_variable", "export_declaration", "export_hoistable", "export_class", "export_default",
    }

    def test_declarations_bind_the_same_name_and_keep_both_markers(self):
        rules = {r.name: r for r in self.rules if destination(r) == DECLARATION_STEPS}
        self.assertEqual(rules.keys(), self.declaration_rules)
        bare, value, pattern = (rules[n + "_binding"] for n in ("bare", "value", "pattern"))
        sites = check_rule(value, self.interfaces)
        name, = sites[3, 1][1]
        self.assertEqual((name[0].name, name[1]["arguments"][0]["inferred"]), ("NamedEvaluation", "String"))
        get, = sites[4, 2][1]
        self.assertEqual(get[1]["arguments"][0]["inferred"], "Reference|Value")
        write, = sites[5,][1]
        self.assertEqual((write[0].args, write[1]["normal_from"]), (("_lhs_", "_value_"), [(2,)]))
        self.assertIn("LocalRecord::initialized", write[1]["normal"])
        for n in ("lexical_declaration", "comma_binding"):
            calls = check_rule(rules[n], self.interfaces)[1,][1]
            self.assertEqual(calls[0][1]["result"], "Unused|Empty")
        for n in ("reference_name", "reference_yield", "reference_await"):
            calls = check_rule(rules[n], self.interfaces)[1,][1]
            self.assertEqual((calls[0][0].name, calls[0][0].marker), ("ResolveBinding", "?"))
        for rule, i, a, b in (
            (rules["reference_yield"], 1, '"yield"', '"await"'),
            (rules["reference_name"], 1, "Identifier", "IdentifierReference"),
            (rules["comma_binding"], 1, "|BindingList|", "|LexicalBinding|"),
            (bare, 1, "!", "?"), (bare, 2, "*undefined*", "*null*"), (bare, 3, "~empty~", "~unused~"),
            (value, 2, "_bindingId_", "_lhs_"), (value, 3, "*true*", "*false*"),
            (value, 4, "_bindingId_", "_lhs_"), (value, 6, "_rhs_", "_bindingId_"),
            (value, 7, "_value_", "_other_"), (value, 7, "_rhs_", "_lhs_"),
            (value, 8, "_lhs_, _value_", "_value_, _lhs_"), (value, 8, "!", "?"),
            (pattern, 2, "?", "!"), (pattern, 3, "LexicalEnvironment", "VariableEnvironment"),
            (pattern, 4, "_value_ and _env_", "_env_ and _value_"),
        ):
            lines = list(rule.steps)
            self.assertIn(a, lines[i - 1])
            lines[i - 1] = lines[i - 1].replace(a, b)
            wrong = replace(rule, steps=tuple(lines))
            with self.subTest(name=rule.name, step=i, changed=b):
                with self.assertRaises(ValueError):
                    emit(wrong)
                with self.assertRaises(ValueError):
                    check_rule(wrong, self.interfaces)
        renamed = value
        for name in ("bindingId", "lhs", "rhs", "value"):
            renamed = replace(renamed, steps=tuple(s.replace(f"_{name}_", f"_{name}2_") for s in renamed.steps))
        self.assertEqual(emit(value), emit(renamed))
        check_rule(renamed, self.interfaces)

    def test_declaration_contracts_include_the_normal_result_and_arity(self):
        for rule, name, changes in (
            ("reference_name", "ResolveBinding", {"required": 0}),
            ("reference_name", "StringValue", {"result": "Value"}),
            ("lexical_declaration", "Evaluation", {"completion": False}),
            ("bare_binding", "InitializeReferencedBinding", {"result": "Empty"}),
            ("value_binding", "NamedEvaluation", {"inputs": ("Value",)}),
            ("value_binding", "GetValue", {"result": "Reference"}),
            ("value_binding", "IsAnonymousFunctionDefinition", {"completion": True}),
            ("pattern_binding", "BindingInitialization", {"inputs": ("Value", "Environment")}),
        ):
            bad = {**self.interfaces, name: replace(self.interfaces[name], **changes)}
            with self.subTest(name=name), self.assertRaises(ValueError):
                check_rule(self.named[rule], bad)

    def test_declaration_targets_resolve_optionals_and_keyword_guards(self):
        tree, t = statement_tree, tree_patterns
        grammar = ("LexicalBinding[In, Yield, Await] :\n"
                   "  BindingIdentifier[?Yield, ?Await] Initializer[?In, ?Yield, ?Await]?\n"
                   "  BindingPattern[?Yield, ?Await] Initializer[?In, ?Yield, ?Await]\n\n"
                   "IdentifierReference[Yield, Await] :\n  Identifier\n  [~Yield] `yield`\n  [~Await] `await`\n")

        def parsed(lhs, idx, sub, *steps):
            target = t.node("Target", lhsName=lhs, idx=idx, subIdx=sub)
            head = t.node("SyntaxDirectedOperationHead", target=target, methodName="Evaluation", isStatic=False,
                          withParams=[], retTy="unknown")
            return {"head": head, "body": t.steps(*steps)}

        empty = t.returns(t.node("EnumLiteral", name="empty"))
        call = t.op("! InitializeReferencedBinding", t.read("lhs"), t.read("value"))
        bare = parsed("LexicalBinding", 0, 0, *declaration_tree.bare(), empty)
        init = parsed("LexicalBinding", 0, 1, *declaration_tree.operand("bindingId"), declaration_tree.perform(call), empty)
        pattern = parsed("LexicalBinding", 1, 0, *declaration_tree.pattern("env"))
        choices = [("bare_binding", bare), ("value_binding", init), ("pattern_binding", pattern)]
        for name, obj in choices:
            rule = self.named[name]
            self.assertEqual(tree.matches(rule, choices, grammar), [(name, obj)])
            self.assertIn("theorem tree_", tree.witness(rule, obj, grammar, []))
        for obj, a, b in (
            (init, '"subIdx": 1', '"subIdx": 0'), (pattern, '"subIdx": 0', '"subIdx": 1'),
            (init, "NamedEvaluation", "Evaluation"), (init, '"check": false', '"check": true'),
            (pattern, "LexicalEnvironment", "VariableEnvironment"), (pattern, "BindingInitialization", "NamedEvaluation"),
        ):
            data = json.dumps(obj)
            self.assertIn(a, data)
            name = "value_binding" if obj is init else "pattern_binding"
            with self.subTest(change=a), self.assertRaises(ValueError):
                tree.witness(self.named[name], json.loads(data.replace(a, b, 1)), grammar, [])
        word = t.node("StringLiteral", s="yield", form=t.node("SyntaxLiteral"))
        ref = parsed("IdentifierReference", 1, 0, t.returns(t.op("? ResolveBinding", word)))
        rule = self.named["reference_yield"]
        self.assertIn("tree_reference_yield", tree.witness(rule, ref, grammar, []))
        with self.assertRaises(ValueError):
            tree.witness(rule, ref, grammar.replace("~Yield", "+Yield"), [])
        with self.assertRaises(ValueError):
            tree.witness(rule, json.loads(json.dumps(ref).replace('"yield"', '"await"')), grammar, [])

    def test_handlers_capture_only_their_own_completions(self):
        rules = [r for r in self.rules if r.clause in statement_schema.HEADERS]
        self.assertEqual({r.name for r in rules}, {
            "UpdateEmpty", "empty_block", "block", "sequence", "empty_statement", "try_catch", "try_finally", "try_catch_finally",
            "empty_module", "module_body", "module_sequence", "import_declaration",
            *self.declaration_rules,
        })
        files = {STATEMENTS, STATEMENT_BLOCKS, DECLARATION_STEPS}
        self.assertEqual({destination(r) for r in rules}, files)
        verify({p: self.generated[p] for p in files})
        saved = source_map.saved_uses(self.named["UpdateEmpty"])
        self.assertEqual(saved[1]["text"], "? _completionRecord_")
        self.assertTrue(saved[1]["parameter"])
        for r in rules:
            for i in range(len(r.steps)):
                with self.subTest(rule=r.name, step=i + 1), self.assertRaises(ValueError):
                    emit(replace(r, steps=r.steps[:i] + r.steps[i + 1:]))
        rule = self.named["try_catch_finally"]
        checked = check_rule(rule, self.interfaces)
        sites = [(s, data) for _, pairs in checked.values() for s, data in pairs]
        self.assertEqual([s.base for s, data in sites if data.get("captured")], ["|Block|", "|Catch|", "|Finally|"])
        caught, = [(s, data) for s, data in sites if s.name == "CatchClauseEvaluation"]
        self.assertEqual(caught[0].args, ("_B_.[[Value]]",))
        self.assertEqual(caught[1]["arguments"][0]["inferred"], "Value")
        self.assertEqual([(s.name, s.marker) for s, _ in sites if s.marker], [("UpdateEmpty", "?")])
        for op, edit in (("Evaluation", {"completion": False}), ("Completion", {"result": "Value"}),
                         ("CatchClauseEvaluation", {"inputs": ("Completion",)}),
                         ("UpdateEmpty", {"completion": False})):
            catalog = {**self.interfaces, op: replace(self.interfaces[op], **edit)}
            with self.subTest(op=op), self.assertRaises(ValueError):
                check_rule(rule, catalog)

    def test_try_statement_tracks_the_reaching_result_and_the_label(self):
        r = self.named["try_catch_finally"]
        renamed = replace(r, steps=tuple(line.replace("_B_", "_block_").replace("_C_", "_caught_") for line in r.steps))
        self.assertEqual(emit(renamed), emit(r))
        self.assertEqual(statement_model.compare(renamed), statement_model.compare(r))
        check_rule(renamed, self.interfaces)
        for name, step, old, new in (
            ("UpdateEmpty", 1, "a return", "a normal"), ("UpdateEmpty", 2, "return ?", "return !"),
            ("UpdateEmpty", 3, "_value_", "*undefined*"), ("UpdateEmpty", 3, "_completionRecord_.[[Target]]", "~empty~"),
            ("try_catch", 2, "[[Value]]", "[[Target]]"), ("try_catch", 3, "_C_", "_B_"),
            ("try_finally", 3, "normal", "abrupt"), ("try_finally", 4, "_F_", "_B_"),
            ("try_catch_finally", 2, "throw", "return"), ("try_catch_finally", 2, "_B_.", "_C_."),
            ("try_catch_finally", 4, "|Finally|", "|Block|"), ("try_catch_finally", 5, "_C_", "_B_"),
            ("try_catch_finally", 6, "*undefined*", "~empty~"), ("try_catch_finally", 6, "? ", ""),
        ):
            rule = self.named[name]
            lines = list(rule.steps)
            self.assertIn(old, lines[step - 1])
            lines[step - 1] = lines[step - 1].replace(old, new)
            with self.subTest(name=name, step=step, old=old), self.assertRaises(ValueError):
                emit(replace(rule, steps=tuple(lines)))

    def test_statement_tree_checks_handler_arguments_and_production(self):
        tree, t = statement_tree, tree_patterns
        grammar = "TryStatement :\n  `try` Block Catch\n  `try` Block Finally\n  `try` Block Catch Finally\n"
        target = t.node("Target", lhsName="TryStatement", idx=2, subIdx=0)
        head = t.node("SyntaxDirectedOperationHead", target=target, methodName="Evaluation", isStatic=False,
                      withParams=[], retTy="unknown")
        rule = self.named["try_catch_finally"]
        obj = {"head": head, "body": tree.attempt(True, True)}
        audit(rule, scan(obj["body"]), {"Completion": 1})
        self.assertIn("tree_try_catch_finally", tree.witness(rule, obj, grammar, []))
        with self.assertRaises(ValueError):
            tree.witness(rule, obj, grammar, ["unparsed"])
        raw = json.dumps(obj)
        for a, b in (('"idx": 2', '"idx": 0'), ('"subIdx": 0', '"subIdx": false'), ('"withParams": []', '"withParams": null'),
                     ("Throw", "Return"), ("CatchClauseEvaluation", "Evaluation"),
                     ('"Value"', '"Target"'), ('"C"', '"B"'), ("Normal", "Throw"), ("UndefinedLiteral", "NullLiteral")):
            self.assertIn(a, raw)
            with self.subTest(a=a), self.assertRaises(ValueError):
                tree.witness(rule, json.loads(raw.replace(a, b, 1)), grammar, [])
        op = self.named["UpdateEmpty"]
        raw = json.dumps({"body": tree.update()})
        self.assertIn("tree_update", tree.witness(op, json.loads(raw), grammar, []))
        for a, b in (("Imply", "And"), ("empty", "unused"), ("Target", "Value"), ('"check": true', '"check": false')):
            self.assertIn(a, raw)
            with self.subTest(a=a), self.assertRaises(ValueError):
                tree.witness(op, json.loads(raw.replace(a, b, 1)), grammar, [])

    def test_generator_body_links_the_parameters_call_and_child(self):
        r = self.named["EvaluateGeneratorBody"]
        self.assertEqual(r.production, "GeneratorBody : FunctionBody")
        self.assertEqual(destination(r), GENERATOR_BODY)
        verify({GENERATOR_BODY: self.generated[GENERATOR_BODY]})
        paths = check_rule(r, self.interfaces)
        sites = [site for _, pairs in paths.values() for _, site in pairs]
        self.assertEqual([(s["name"], s["marker"], s["result"]) for s in sites], [
            ("FunctionDeclarationInstantiation", "?", "Unused"),
            ("OrdinaryCreateFromConstructor", "?", "Object"),
            ("GeneratorStart", "", "Unused"),
            ("ReturnCompletion", "", "ReturnCompletion"),
        ])
        self.assertEqual([[a["inferred"] for a in s["arguments"]] for s in sites],
                         [["PlainFunction", "List<Value>"], ["PlainFunction", "String", "List<SlotName>"],
                          ["Generator", "FunctionBody"], ["Generator"]])
        for i in range(len(r.steps)):
            with self.subTest(missing=i), self.assertRaises(ValueError):
                emit(replace(r, steps=r.steps[:i] + r.steps[i + 1:]))
        for i, old, new in (
            (1, "? ", "! "), (1, "_argumentsList_", "« »"), (2, "? ", ""), (2, "_functionObject_", "_G_"),
            (2, "%GeneratorPrototype%", "%IteratorPrototype%"), (2, "GeneratorContext", "GeneratorState"),
            (3, "~empty~", "*undefined*"), (4, "~suspended-start~", "~suspended-yield~"),
            (5, "_G_", "_functionObject_"), (5, "|FunctionBody|", "|GeneratorBody|"),
            (6, "ReturnCompletion", "NormalCompletion"), (6, "_G_", "_functionObject_"),
        ):
            lines = list(r.steps)
            self.assertIn(old, lines[i - 1])
            lines[i - 1] = lines[i - 1].replace(old, new)
            with self.subTest(step=i, old=old), self.assertRaises(ValueError):
                emit(replace(r, steps=tuple(lines)))
        with self.assertRaises(ValueError):
            emit(replace(r, production="AsyncGeneratorBody : FunctionBody"))
        renamed = replace(r, steps=tuple(s.replace("_G_", "_gen_") for s in r.steps))
        self.assertEqual(emit(renamed), emit(r))
        for name, edit in (("EvaluateGeneratorBody", {"inputs": ("Function", "List<Value>")}),
                           ("FunctionDeclarationInstantiation", {"completion": False}),
                           ("OrdinaryCreateFromConstructor", {"result": "Function"}),
                           ("GeneratorStart", {"inputs": ("Generator", "Closure0")})):
            altered = {**self.interfaces, name: replace(self.interfaces[name], **edit)}
            with self.subTest(name=name), self.assertRaises(ValueError):
                check_rule(r, altered)

    def test_generator_body_tree_preserves_target_order_and_markers(self):
        r = self.named["EvaluateGeneratorBody"]
        name = "GeneratorBody[0,0].EvaluateGeneratorBody"
        tree = generator_tree
        obj = {"head": tree.body_head(), "body": tree.body()}
        audit(r, scan(obj["body"]), {})
        self.assertIn("esmeta_generator_body", tree.body_witness(r, name, obj, []))
        with self.assertRaises(ValueError):
            tree.body_witness(r, name, obj, ["uncertain"])
        with self.assertRaises(ValueError):
            tree.body_witness(r, "AsyncGeneratorBody[0,0].EvaluateGeneratorBody", obj, [])
        raw = json.dumps(obj)
        for old, new in (('"isStatic": false', '"isStatic": true'), ('"idx": 0', '"idx": false'),
                         ("GeneratorBody", "FunctionBody"), ("return completion", "normal completion"),
                         ("FunctionDeclarationInstantiation", "BlockDeclarationInstantiation"),
                         ('"check": true', '"check": false'), ("GeneratorContext", "GeneratorState"),
                         ("%GeneratorPrototype%", "%Object.prototype%"), ("empty", "unused"),
                         ("suspended-start", "completed"), ("FunctionBody", "GeneratorBody"),
                         ("ReturnCompletion", "NormalCompletion")):
            self.assertIn(old, raw)
            with self.subTest(change=old), self.assertRaises(ValueError):
                tree.body_witness(r, name, json.loads(raw.replace(old, new, 1)), [])

    def test_start_preserves_both_sources_of_the_body_completion(self):
        r = self.named["GeneratorStart"]
        self.assertEqual(destination(r), GENERATOR_START)
        verify({GENERATOR_START: self.generated[GENERATOR_START]})
        sites = check_rule(r, self.interfaces)
        for key, name in (((4, 3, 1), "Evaluation"), ((4, 4, 2), "_generatorBody_")):
            (_, capture), (call, record) = sites[key][1]
            self.assertEqual(capture["name"], "Completion")
            self.assertEqual((call.name, call.args, call.marker), (name, (), ""))
            self.assertEqual((record["captured"], record["result"]), (True, "Completion"))
        receiver = sites[(4, 3, 1)][1][1][1]["receiver"]
        self.assertEqual((receiver["text"], receiver["inferred"], receiver["refine"]),
                         ("_generatorBody_", "FunctionBody", False))
        self.assertEqual(sites[(4, 4, 2)][1][1][1]["kind"], "closure")
        link, = source_map.saved_uses(r).values()
        self.assertEqual(link["origins"], [(4, 3, 1), (4, 4, 2)])
        self.assertEqual(link["marker"], "?")
        for i in range(len(r.steps)):
            with self.subTest(missing=i + 1), self.assertRaises(ValueError):
                emit(replace(r, steps=r.steps[:i] + r.steps[i + 1:]))
        for i, old, new in (
            (1, "~suspended-start~", "~suspended-yield~"), (3, "_generator_", "_generatorBody_"),
            (4, "captures _generatorBody_", "captures _generator_"), (6, "_acGenContext_", "_genContext_"),
            (7, "Parse Node", "Function Object"), (8, "Completion(Evaluation", "Completion(? Evaluation"),
            (10, "no parameters", "a parameter"), (11, "_result_", "_other_"),
            (11, "_generatorBody_()", "_generatorBody_(_generator_)"),
            (12, "implicit", "explicit"), (13, "_acGenContext_", "_genContext_"),
            (14, "_acGenerator_", "_generator_"), (14, "~completed~", "~executing~"),
            (16, "normal", "throw"), (17, "*undefined*", "*null*"), (18, "return", "normal"),
            (19, "[[Value]]", "[[Target]]"), (20, "Else", "Otherwise"), (21, "throw", "return"),
            (22, "? _result_", "! _result_"), (23, "_resultValue_", "_result_"),
            (24, "_closure_", "_generatorBody_"), (25, "_genContext_", "_acGenContext_"),
            (26, "~unused~", "*undefined*"),
        ):
            lines = list(r.steps)
            self.assertIn(old, lines[i - 1])
            lines[i - 1] = lines[i - 1].replace(old, new)
            with self.subTest(step=i, old=old), self.assertRaises(ValueError):
                emit(replace(r, steps=tuple(lines)))
        renamed = replace(r, steps=tuple(s.replace("_result_", "_outcome_") for s in r.steps))
        self.assertEqual(generator_model.read(renamed).code, generator_model.read(r).code)
        edited = replace(r, steps=tuple(s.replace("*true*", "*false*") for s in r.steps))
        self.assertEqual(generator_model.read(edited).code.count(", false).map(Object)"), 2)
        for name, edit in (("Evaluation", {"completion": False}), ("Evaluation", {"required": 1}),
                           ("GeneratorStart", {"inputs": ("Generator", "Node")}),
                           ("GeneratorStart", {"clause": generator_schema.CREATE})):
            altered = {**self.interfaces, name: replace(self.interfaces[name], **edit)}
            with self.assertRaises(ValueError):
                check_rule(r, altered)

    def test_start_edition_checks_keep_the_completion_and_restored_caller(self):
        r = self.named["GeneratorStart"]
        lines = list(r.steps)
        lines[0] = lines[0].replace("Assert: ", "Assert: The value of ")
        lines[10] = "    1. Let _result_ be _generatorBody_()."
        lines[22] = "  1. Return CreateIteratorResultObject(_resultValue_, *true*)."
        old = replace(r, steps=tuple(lines))
        baseline = generator_start.read(r).code
        self.assertEqual(generator_start.read(old, earlier=True).code, baseline)
        self.assertIn("candidate_finish_body", generator_start.compare(old, earlier=True))
        with self.assertRaises(ValueError):
            generator_start.read(old)
        transfer = (
            "  1. If _result_ is a throw completion, then",
            "    1. Let _resumption_ be _result_.",
            "  1. Else,",
            *("  " + line for line in r.steps[15:19]),
            "    1. Let _resumption_ be NormalCompletion(CreateIteratorResultObject(_resultValue_, *true*)).",
            "  1. Let _callerContext_ be the running execution context.",
            "  1. Resume _callerContext_, passing _resumption_.",
            "  1. Assert: This step is never reached.",
        )
        draft = replace(r, steps=r.steps[:15] + transfer + r.steps[23:])
        candidate = generator_start.compare(draft)
        self.assertIn("resumption.run(caller)", candidate)
        self.assertLess(candidate.index("Err(Raised(e))"), candidate.index("Ok(_)"))
        for i, before, after in (
            (16, "throw", "normal"), (17, "_result_.", "_result_.[[Value]]."),
            (22, "[[Value]]", "[[Target]]"), (23, "NormalCompletion", "ThrowCompletion"),
            (24, "running", "suspended"), (25, "_callerContext_", "_genContext_"),
            (25, "_resumption_", "_result_"), (26, "never ", ""),
        ):
            lines = list(draft.steps)
            self.assertIn(before, lines[i - 1])
            lines[i - 1] = lines[i - 1].replace(before, after)
            with self.subTest(step=i, change=after), self.assertRaises(ValueError):
                generator_start.compare(replace(draft, steps=tuple(lines)))

    def test_start_tree_checks_the_continuation_and_its_transfer(self):
        r = self.named["GeneratorStart"]
        tree = generator_tree
        prose = [tree.START_ASSERT]
        raw = json.dumps(tree.starting(), default=lambda c: c.cases[0][0])
        audit(r, scan(json.loads(raw)), {})
        self.assertIn("c.result(x, true)", tree.witness(r, json.loads(raw), prose))
        changed = raw.replace("TrueLiteral", "FalseLiteral")
        self.assertIn("c.result(x, false)", tree.witness(r, json.loads(changed), prose))
        with self.assertRaises(ValueError):
            tree.witness(r, json.loads(raw), [])
        for old, new in (("SetEvaluationStateStep", "ResumeStep"), ("StackTop", "GeneratorContext"),
                         ("acGenerator", "generator"), ("completed", "executing"), ("generatorBody", "closure"),
                         ("suspended-start", "suspended-yield"), ("Completion", "NormalCompletion"),
                         ("InvokeAbstractClosureExpression", "ReferenceExpression"), ("Value", "Target")):
            self.assertIn(old, raw)
            with self.subTest(change=old), self.assertRaises(ValueError):
                tree.witness(r, json.loads(raw.replace(old, new, 1)), prose)
        broad = r.header.replace(" with no parameters", "")
        self.assertIn("nullary", check_header(r, broad))
        with self.assertRaises(ValueError):
            check_header(r, broad, strict=True)

    def test_generator_yield_returns_the_resumed_record(self):
        r = self.named["GeneratorYield"]
        self.assertEqual(destination(r), GENERATOR_YIELD)
        verify({GENERATOR_YIELD: self.generated[GENERATOR_YIELD]})
        for i in range(len(r.steps)):
            with self.subTest(missing=i + 1), self.assertRaises(ValueError):
                emit(replace(r, steps=r.steps[:i] + r.steps[i + 1:]))
        for i, old, new in (
            (3, "Generator component", "Function component"),
            (4, "~sync~", "~async~"),
            (5, "~suspended-yield~", "~completed~"),
            (6, "_genContext_", "_generator_"),
            (8, "NormalCompletion(_iteratorResult_)", "_iteratorResult_"),
            (8, "_resumptionValue_", "_callerContext_"),
            (9, "_genContext_", "_callerContext_"),
            (10, "_resumptionValue_", "_iteratorResult_"),
        ):
            lines = list(r.steps)
            self.assertIn(old, lines[i - 1])
            lines[i - 1] = lines[i - 1].replace(old, new)
            with self.subTest(changed=i, old=old), self.assertRaises(ValueError):
                emit(replace(r, steps=tuple(lines)))
        tree = generator_tree
        model, comments = tree.yielding(), [tree.YIELD_CONTEXT, tree.YIELD_RESTORED]
        audit(r, scan(model), {})
        self.assertIn("esmeta_yield_reply", tree.witness(r, model, comments))
        with self.assertRaises(ValueError):
            tree.witness(r, model, comments[::-1])
        raw = json.dumps(model)
        for old, new in (("StackTop", "Caller"), ("suspended-yield", "executing"),
                         ("NormalCompletion", "Completion"), ("resumptionValue", "iteratorResult"),
                         ("genContext", "callerContext")):
            self.assertIn(old, raw)
            with self.assertRaises(ValueError):
                tree.witness(r, json.loads(raw.replace(old, new)), comments)
        record = self.named["CreateListIteratorRecord"]
        sites = check_rule(record, self.interfaces)
        data, = [data for _, rows in sites.values() for site, data in rows if site.name == "GeneratorYield"]
        self.assertEqual((data["declared_result"], data["result"]), ("Value", "Value|Empty"))
        self.assertIn("Generator::outside_signature", source_map.uses(self.index, "GeneratorYield"))
        changed = dict(self.interfaces, GeneratorYield=replace(self.interfaces["GeneratorYield"], result="Value"))
        with self.assertRaisesRegex(ValueError, "unexpected iterator contract"):
            check_rule(record, changed)

    def test_branded_next_requires_the_internal_empty_value(self):
        self.assertEqual(set(generator_schema.BRANDED.values()), {"String", "Map", "Set"})
        for kind in generator_schema.BRANDED.values():
            brand = f"%{kind}IteratorPrototype%"
            r = self.named[brand + ".next"]
            (site, data), = check_rule(r, self.interfaces)[(1,)][1]
            self.assertEqual((site.marker, site.args), ("?", ("*this* value", "~empty~", f'*"{brand}"*')))
            self.assertEqual(data["brand"], brand)
            self.assertIn("Client::quiet", data["no_user_code"])
            for old, new in ((brand, "%IteratorPrototype%"), ("~empty~", "*undefined*"),
                             ("suppress-effects", "effects"), ("? ", "! ")):
                line, = r.steps
                self.assertIn(old, line)
                with self.subTest(old=old), self.assertRaises(ValueError):
                    check_rule(replace(r, steps=(line.replace(old, new),)), self.interfaces)
            t = generator_resume_tree
            model = t.branded(kind)
            audit(r, scan(model), {})
            self.assertIn(f"esmeta_{kind.lower()}_next", t.witness(r, model, []))
            raw = json.dumps(model)
            for old, new in ((brand, "%IteratorPrototype%"), ("empty", "undefined"),
                             ("suppress-effects", "effects"), ("true", "false")):
                self.assertIn(old, raw)
                with self.subTest(old=old), self.assertRaises(ValueError):
                    t.witness(r, json.loads(raw.replace(old, new)), [])
        self.assertEqual(source_map.uses(self.index, "GeneratorResume").count("Client::quiet"), 3)

    def test_yield_review_checks_the_draft_caller(self):
        text = f"""<emu-clause id="{generator_yield.CALLER}" type="abstract operation">
  <h1>{generator_yield.HEADER}</h1>
  <emu-alg>
    1. Let _gen_ be the running execution context.
    1. Remove _gen_ from the execution context stack and restore the execution context that is at the top of the execution context stack as the running execution context.
    1. Let _caller_ be the running execution context.
    1. Resume _caller_, passing NormalCompletion(_value_).
    1. NOTE: The above step transfers control to _caller_ and pauses. The only way for it to un-pause and have control proceed to the subsequent steps in this algorithm is for _gen_ to be resumed again, which might never happen.
    1. Assert: _gen_ is the running execution context.
    1. Let _result_ be the Completion Record with which _gen_ was just resumed.
    1. Return Completion(_result_).
  </emu-alg>
</emu-clause>"""
        r = self.named["GeneratorYield"]
        draft = replace(r, steps=r.steps[:5] + ("1. Return ? RunCallerContext(_iteratorResult_).",))
        self.assertEqual(generator_yield.read(draft, text).code, generator_yield.read(r).code)
        for old, new in (("Remove _gen_", "Remove _caller_"), ("Resume _caller_", "Resume _gen_"),
                         ("NormalCompletion(_value_)", "NormalCompletion(~empty~)"),
                         ("Completion(_result_)", "Completion(_value_)")):
            with self.subTest(old=old), self.assertRaises(ValueError):
                generator_yield.read(draft, text.replace(old, new))
        with self.assertRaises(ValueError):
            generator_yield.read(draft)

    def test_generator_resume_sources_and_messages(self):
        g = generator_schema
        rules = {r.clause: r for r in self.rules if r.clause in g.METHODS}
        self.assertEqual(rules.keys(), g.METHODS.keys())
        verify({GENERATOR_METHODS: self.generated[GENERATOR_METHODS]})
        for rule in rules.values():
            self.assertEqual(destination(rule), GENERATOR_METHODS)
            check_rule(rule, self.interfaces)
            for i in range(len(rule.steps)):
                with self.subTest(op=rule.name, missing=i + 1), self.assertRaises(ValueError):
                    emit(replace(rule, steps=rule.steps[:i] + rule.steps[i + 1:]))

        def change(key, i, old, new):
            r = rules[key]
            lines = list(r.steps)
            self.assertIn(old, lines[i - 1])
            lines[i - 1] = lines[i - 1].replace(old, new)
            return replace(r, steps=tuple(lines))

        for key, i, old, new in (
            (g.RESUME, 1, "? GeneratorValidate", "! GeneratorValidate"),
            (g.RESUME, 3, "suspended-yield", "completed"),
            (g.RESUME, 6, "_methodContext_", "_genContext_"),
            (g.RESUME, 7, "~executing~", "~completed~"),
            (g.RESUME, 8, "Push _genContext_", "Push _methodContext_"),
            (g.RESUME, 9, "NormalCompletion(_value_)", "_value_"),
            (g.RESUME, 9, "_result_", "_state_"),
            (g.RESUME, 10, "_methodContext_", "_genContext_"),
            (g.RESUME, 11, "? _result_", "! _result_"),
            (g.ABRUPT, 3, "~completed~", "~executing~"),
            (g.ABRUPT, 5, "_state_", "_generator_"),
            (g.ABRUPT, 7, "return completion", "throw completion"),
            (g.ABRUPT, 8, "[[Value]]", "[[Target]]"),
            (g.ABRUPT, 9, "? _abruptCompletion_", "? _result_"),
            (g.ABRUPT, 16, "_abruptCompletion_", "_generator_"),
            (g.ABRUPT, 18, "_result_", "_abruptCompletion_"),
            (g.RETURN_COMPLETION, 1, "~return~", "~throw~"),
            (g.THROW_COMPLETION, 1, "~empty~", "*undefined*"),
            (g.NEXT, 1, "~empty~", '*""*'),
            (g.NEXT, 1, "*this* value", "_value_"),
            (g.RETURN, 2, "ReturnCompletion", "ThrowCompletion"),
            (g.THROW, 3, "? GeneratorResumeAbrupt", "GeneratorResumeAbrupt"),
        ):
            with self.subTest(clause=key, step=i, old=old), self.assertRaises(ValueError):
                emit(change(key, i, old, new))
        for key, i, value in ((g.RESUME, 2, "Undefined"), (g.ABRUPT, 8, "v")):
            altered = change(key, i, "*true*", "*false*")
            self.assertIn(f"c.result({value}, false)", generator_resume.read(altered).code)
        normal = source_map.saved_uses(rules[g.RESUME])
        abrupt = source_map.saved_uses(rules[g.ABRUPT])
        self.assertEqual((normal[10]["origins"], abrupt[17]["origins"]), ([(9,)], [(10,)]))
        self.assertTrue(abrupt[8]["parameter"])
        self.assertFalse(abrupt[8]["origins"])
        self.assertEqual(abrupt[8]["name"], "_abruptCompletion_")
        self.assertEqual(abrupt[17]["name"], "_result_")
        self.assertFalse(abrupt[17]["parameter"])

    def test_generator_resume_trees(self):
        tree, t, g = generator_resume_tree, tree_patterns, generator_schema
        rules = {r.clause: r for r in self.rules if r.clause in g.METHODS}
        for key, model, old, new in (
            (g.NEXT, tree.normal_method(), "empty", "undefined"),
            (g.RETURN, tree.method("ReturnCompletion", "value"), "ReturnCompletion", "ThrowCompletion"),
            (g.THROW, tree.method("ThrowCompletion", "exception"), "exception", "value"),
            (g.RETURN_COMPLETION, tree.record("return"), "return", "throw"),
            (g.THROW_COMPLETION, tree.record("throw"), "Target", "Value"),
        ):
            audit(rules[key], scan(model), {})
            self.assertIn("esmeta_", tree.witness(rules[key], model, []))
            raw = json.dumps(model)
            self.assertIn(old, raw)
            with self.subTest(key=key), self.assertRaises(ValueError):
                tree.witness(rules[key], json.loads(raw.replace(old, new)), [])
        for normal, key, value in ((True, g.RESUME, "Undefined"), (False, g.ABRUPT, "v")):
            model = tree.resumption(normal, t.TRUE)
            rule = rules[key]
            audit(rule, scan(model), {})
            self.assertIn(f"c.result({value}, true)", tree.witness(rule, model, [tree.RESTORED]))
            self.assertIn(f"c.result({value}, false)", tree.witness(rule, tree.resumption(normal, t.FALSE),
                                                                  [tree.RESTORED]))
            with self.assertRaises(ValueError):
                tree.witness(rule, model, [])
            raw = json.dumps(model)
            for old, new in (("GeneratorContext", "GeneratorState"), ("suspended-yield", "suspended-start"),
                             ('"remove": false', '"remove": true'), ("genContext", "methodContext"),
                             ('"check": true', '"check": false'), ('"result"', '"generator"')):
                self.assertIn(old, raw)
                with self.subTest(key=key, old=old), self.assertRaises(ValueError):
                    tree.witness(rule, json.loads(raw.replace(old, new, 1)), [tree.RESTORED])

    def test_generator_draft_helper_must_preserve_the_context_switch(self):
        text = f"""<emu-clause id="{generator_resume.DRAFT_ID}" type="abstract operation">
  <h1>{generator_resume.DRAFT_HEADER}</h1>
  <emu-alg>
    1. Let _caller_ be the running execution context.
    1. Suspend _caller_.
    1. Push _context_ onto the execution context stack; _context_ is now the running execution context.
    1. <emu-meta effects="user-code">Resume the suspended evaluation of _context_</emu-meta> passing _completionRecord_ as the result of the operation that suspended it. Let _result_ be the Completion Record passed by the resumed computation.
    1. Assert: When we reach this step, _context_ has already been removed from the execution context stack and _caller_ is the running execution context again.
    1. Return Completion(_result_).
  </emu-alg>
</emu-clause>"""
        normal = self.named["GeneratorResume"]
        steps = normal.steps[:4] + (normal.steps[6],
                                   "1. Return ? RunSuspendedContext(_genContext_, NormalCompletion(_value_)).")
        draft = replace(normal, steps=steps)
        self.assertEqual(generator_resume.read(draft, text).code, generator_resume.read(normal).code)
        for old, new in (("Suspend _caller_", "Suspend _context_"), ("Push _context_", "Push _caller_"),
                         ("passing _completionRecord_", "passing _caller_"), ("_result_", "_context_"),
                         ("Completion(_result_)", "Completion(_completionRecord_)")):
            with self.subTest(old=old), self.assertRaises(ValueError):
                generator_resume.read(draft, text.replace(old, new))
        with self.assertRaises(ValueError):
            generator_resume.read(draft)

    def test_generator_validation_tracks_both_slots_and_context(self):
        tree, t = generator_tree, tree_patterns
        validate = self.named["GeneratorValidate"]
        kind = self.named["GetGeneratorKind"]
        self.assertEqual([(c.name, c.marker, c.args[-1]) for line in validate.steps for c in calls(line)],
                         [("RequireInternalSlot", "?", "[[GeneratorState]]"),
                          ("RequireInternalSlot", "?", "[[GeneratorBrand]]")])
        for r in (validate, kind):
            check_rule(r, self.interfaces)
            for i in range(len(r.steps)):
                with self.subTest(op=r.name, missing=i + 1), self.assertRaises(ValueError):
                    emit(replace(r, steps=r.steps[:i] + r.steps[i + 1:]))
        for r, i, old, new in (
            (validate, 1, "[[GeneratorState]]", "[[GeneratorBrand]]"),
            (validate, 2, "? RequireInternalSlot", "! RequireInternalSlot"),
            (validate, 3, "is not", "is"),
            (validate, 4, "GeneratorContext", "GeneratorState"),
            (validate, 5, "GeneratorState", "GeneratorContext"),
            (validate, 6, "~executing~", "~completed~"),
            (validate, 7, "_state_", "_generator_"),
            (kind, 2, "does not have", "has"),
            (kind, 4, "AsyncGeneratorState", "GeneratorState"),
            (kind, 5, "~sync~", "~async~"),
        ):
            lines = list(r.steps)
            self.assertIn(old, lines[i - 1])
            lines[i - 1] = lines[i - 1].replace(old, new)
            with self.subTest(op=r.name, changed=i), self.assertRaises(ValueError):
                emit(replace(r, steps=tuple(lines)))
        def check(key):
            return t.node("PerformStep", expr=t.op("? RequireInternalSlot", t.read("generator"), t.field(key)))
        error = t.node("ThrowStep", name="TypeError")
        body = t.steps(check("GeneratorState"), check("GeneratorBrand"),
                       t.guard(t.pair(t.read("generator", "GeneratorBrand"), t.read("generatorBrand"), True), error),
                       t.node("AssertStep", cond=tree.internal_slot("generator", "GeneratorContext")),
                       t.let("state", t.read("generator", "GeneratorState")),
                       t.guard(t.pair(t.read("state"), t.node("EnumLiteral", name="executing")), error),
                       t.returns(t.read("state")))
        audit(validate, scan(body), {})
        self.assertIn("esmeta_validate", tree.witness(validate, body, []))
        raw = json.dumps(body)
        swapped = raw.replace("TypeError", "RangeError", 1)
        self.assertEqual(tree.witness(validate, json.loads(swapped), []).count("error(RangeError)"), 1)
        for old, new in (("GeneratorBrand", "GeneratorState"), ('"negation": true', '"negation": false'),
                         ("GeneratorContext", "GeneratorState"), ("executing", "suspended-yield")):
            self.assertIn(old, raw)
            with self.assertRaises(ValueError):
                tree.witness(validate, json.loads(raw.replace(old, new)), [])
        self.assertIn("esmeta_kind", tree.witness(kind, tree.kind(), [tree.NO_GENERATOR]))
        with self.assertRaises(ValueError):
            tree.witness(kind, tree.kind(), [])
        with self.assertRaises(ValueError):
            tree.witness(kind, json.loads(json.dumps(tree.kind()).replace("AsyncGeneratorState", "GeneratorState")),
                         [tree.NO_GENERATOR])

    def test_generator_closure_scope_and_calls(self):
        create, record = (self.named[n] for n in ("CreateIteratorFromClosure", "CreateListIteratorRecord"))
        verify({GENERATORS: self.generated[GENERATORS]})
        for rule in (create, record):
            self.assertEqual(destination(rule), GENERATORS)
            check_rule(rule, self.interfaces)
            for i in range(len(rule.steps)):
                with self.subTest(op=rule.name, missing=i + 1), self.assertRaises(ValueError):
                    emit(replace(rule, steps=rule.steps[:i] + rule.steps[i + 1:]))
        for name in ("Function", "Realm", "ScriptOrModule"):
            expr = f"Set the {name} of _ctx_ to ? Get(_o_, _key_)."
            self.assertEqual([(c.name, c.marker) for c in calls(expr)], [("Get", "?")])
            self.assertEqual([c.name for c in calls(f"Let _v_ be the {name} of _ctx_.")], [name])
        broad = create.header.replace(" with no parameters", "")
        self.assertIn("nullary", check_header(create, broad))
        with self.assertRaises(ValueError):
            check_header(create, broad, strict=True)
        with self.assertRaises(ValueError):
            check_header(create, broad.replace("an Abstract Closure", "an Object"))
        for rule, i, old, new in (
            (record, 1, "captures _list_", "captures _iterator_"),
            (record, 1, "_closure_", "_list_"),
            (record, 2, "_E_", "_closure_"),
            (record, 3, "_E_", "_list_"),
            (record, 3, "? GeneratorYield", "! GeneratorYield"),
            (record, 4, "*undefined*", "*null*"),
            (record, 5, "~empty~", "*undefined*"),
            (record, 5, "Iterator.prototype", "Object.prototype"),
            (record, 6, "GeneratorPrototype.next", "Iterator.prototype.next"),
            (create, 3, "[[GeneratorContext]]", "[[GeneratorBrand]]"),
            (create, 4, "_internalSlotsList_", "_extraSlots_"),
            (create, 6, "~suspended-start~", "~completed~"),
            (create, 11, "_callerContext_", "_calleeContext_"),
            (create, 14, "_closure_", "_generator_"),
            (create, 15, "restore _callerContext_", "restore _calleeContext_"),
        ):
            steps = list(rule.steps)
            self.assertIn(old, steps[i - 1])
            steps[i - 1] = steps[i - 1].replace(old, new)
            with self.subTest(rule=rule.name, step=i, change=old), self.assertRaises(ValueError):
                emit(replace(rule, steps=tuple(steps)))
        renamed = replace(record, steps=tuple(s.replace("_E_", "_value_") for s in record.steps))
        self.assertEqual(generator_model.read(renamed).code, generator_model.read(record).code)
        for i, line in ((3, "YieldValue(v, true"), (6, "Object(rt.next_method), true")):
            steps = list(record.steps)
            steps[i - 1] = steps[i - 1].replace("*false*", "*true*")
            self.assertIn(line, generator_model.read(replace(record, steps=tuple(steps))).code)

    def test_generator_tree_tracks_suspension_and_capture(self):
        t, tree = tree_patterns, generator_tree
        rule = self.named["CreateIteratorFromClosure"]
        body = tree.create()
        self.assertIn("esmeta_create", tree.witness(rule, body, [tree.SUSPEND]))
        audit(rule, scan(body), {})
        for prose in ([], [tree.SUSPEND + " Resume."]):
            with self.assertRaises(ValueError):
                tree.witness(rule, body, prose)
        raw = json.dumps(body)
        for old, new in (("GeneratorStart", "GeneratorResume"), ("GeneratorContext", "GeneratorBrand"),
                         ("callerContext", "calleeContext"), ("suspended-start", "executing")):
            self.assertIn(old, raw)
            with self.assertRaises(ValueError):
                tree.witness(rule, json.loads(raw.replace(old, new)), [tree.SUSPEND])

        rule = self.named["CreateListIteratorRecord"]
        result = t.op("CreateIteratorResultObject", t.read("E"), t.FALSE)
        call = t.node("PerformStep", expr=t.op("? GeneratorYield", result))
        loop = t.node("ForEachStep", ty=None, variable=t.variable("E"), expr=t.read("list"), forward=True,
                      body=t.steps(call))
        closure = t.node("AbstractClosureExpression", params=[], captured=[t.variable("list")],
                         body=t.steps(loop, t.returns(t.op("NormalCompletion", t.node("UndefinedLiteral")))))
        create = t.op("CreateIteratorFromClosure", t.read("closure"), t.node("EnumLiteral", name="empty"),
                      tree.intrinsic("Iterator", "prototype"))
        fields = [[t.field("Iterator"), t.read("iterator")],
                  [t.field("NextMethod"), tree.intrinsic("GeneratorPrototype", "next")], [t.field("Done"), t.FALSE]]
        record = t.node("RecordExpression", tname="Iterator Record", fields=fields,
                        form=t.node("SyntaxLiteral", prefix="the"))
        body = t.steps(t.let("closure", closure), t.let("iterator", create), t.returns(record))
        audit(rule, scan(body), {})
        self.assertIn("YieldValue(item, false", tree.witness(rule, body, []))
        raw = json.dumps(body)
        for old, new in (('"forward": true', '"forward": false'), ('"check": true', '"check": false'),
                         ('"params": []', '"params": [1]'), ('"captured": [', '"captured": [1, '),
                         ("UndefinedLiteral", "NullLiteral"), ("NextMethod", "Done")):
            self.assertIn(old, raw)
            with self.assertRaises(ValueError):
                tree.witness(rule, json.loads(raw.replace(old, new)), [])
        both = tree.witness(rule, json.loads(raw.replace("FalseLiteral", "TrueLiteral")), [])
        self.assertIn("YieldValue(item, true", both)
        self.assertIn("Object(rt.next_method), true", both)

    def test_iterator_captured_calls_and_saved_locals(self):
        rules = [r for r in self.rules if r.clause in iterator_schema.HEADERS]
        self.assertEqual({r.clause for r in rules}, iterator_schema.HEADERS.keys())
        self.assertEqual({destination(r) for r in rules}, {ITERATORS})
        verify({ITERATORS: self.generated[ITERATORS]})
        saved = []
        for r in rules:
            for _, sites in check_rule(r, self.interfaces).values():
                for site, data in sites:
                    self.assertEqual(site.captured, data.get("captured", False))
                    if site.captured:
                        self.assertEqual(site.marker, "")
                        saved.append((r.name, site.name, len(site.args)))
            for i in range(len(r.steps)):
                with self.subTest(op=r.name, missing=i + 1), self.assertRaises(ValueError):
                    emit(replace(r, steps=r.steps[:i] + r.steps[i + 1:]))
        self.assertCountEqual(saved, [
            ("IteratorNext", "Call", 2), ("IteratorNext", "Call", 3),
            ("IteratorStep", "IteratorComplete", 1), ("IteratorStepValue", "IteratorValue", 1),
            ("IteratorClose", "GetMethod", 2), ("IteratorClose", "Call", 2),
            ("IteratorCloseAll", "IteratorClose", 2),
        ])
        nested = calls("Completion(Call(_fn_, _it_, « ? Get(_o_, _k_) »))")
        self.assertEqual([(s.name, s.marker, s.captured) for s in nested], [
            ("Completion", "", False), ("Call", "", True), ("Get", "?", False)])
        self.assertFalse(any(c.captured for c in calls("NormalCompletion(Call(_fn_, _it_))")))
        bad = dict(self.interfaces)
        bad["Call"] = replace(bad["Call"], completion=False)
        with self.assertRaises(ValueError):
            check_rule(self.named["IteratorNext"], bad)
        bad = dict(self.interfaces)
        bad["IteratorStep"] = replace(bad["IteratorStep"], result="Object")
        with self.assertRaises(ValueError):
            check_rule(self.named["IteratorStepValue"], bad)

    def test_iterator_binding_order_and_throw_priority(self):
        def change(name, i, old, new):
            rule = self.named[name]
            lines = list(rule.steps)
            self.assertIn(old, lines[i - 1])
            lines[i - 1] = lines[i - 1].replace(old, new)
            return replace(rule, steps=tuple(lines))

        for name, i, old, bad in (
            ("Completion", 2, "_completionRecord_", "_other_"),
            ("GetIteratorDirect", 2, "_nextMethod_", "_obj_"),
            ("GetIteratorFromMethod", 1, "_method_, _obj_", "_obj_, _method_"),
            ("IteratorNext", 1, "not present", "*undefined*"),
            ("IteratorNext", 2, "Completion(Call(", "Completion(? Call("),
            ("IteratorNext", 2, "[[NextMethod]]", "[[Iterator]]"),
            ("IteratorNext", 4, "« _value_ »", "« »"),
            ("IteratorNext", 5, "throw", "normal"),
            ("IteratorNext", 7, "? _result_", "! _result_"),
            ("IteratorNext", 8, "! _result_", "? _result_"),
            ("IteratorNext", 10, "[[Done]]", "[[Iterator]]"),
            ("IteratorComplete", 1, "? Get", "! Get"),
            ("IteratorStep", 2, "IteratorComplete", "IteratorValue"),
            ("IteratorStep", 6, "! _done_", "! _result_"),
            ("IteratorStep", 9, "~done~", "*undefined*"),
            ("IteratorStepValue", 5, "throw", "normal"),
            ("IteratorStepValue", 7, "? _value_", "? _result_"),
            ("IteratorClose", 3, '"return"', '"next"'),
            ("IteratorClose", 5, "[[Value]]", "[[Type]]"),
            ("IteratorClose", 6, "*undefined*", "*null*"),
            ("IteratorClose", 7, "_return_, _iterator_", "_iterator_, _return_"),
            ("IteratorClose", 8, "_completion_", "_innerResult_"),
            ("IteratorClose", 9, "_innerResult_", "_completion_"),
            ("IteratorClose", 10, "not an Object", "an Object"),
            ("CreateIteratorResultObject", 1, "%Object.prototype%", "%Iterator.prototype%"),
            ("CreateIteratorResultObject", 2, "! CreateData", "? CreateData"),
            ("CreateIteratorResultObject", 2, "_obj_", "_value_"),
            ("CreateIteratorResultObject", 3, "_done_", "_value_"),
            ("CreateIteratorResultObject", 4, "_obj_", "_value_"),
            ("IteratorToList", 1, "empty", "non-empty"),
            ("IteratorToList", 2, "Repeat,", "Repeat, while *true*,"),
            ("IteratorToList", 3, "? IteratorStepValue", "! IteratorStepValue"),
            ("IteratorToList", 4, "~done~", "*undefined*"),
            ("IteratorToList", 5, "_values_", "_next_"),
            ("IteratorToList", 6, "_next_ to _values_", "_values_ to _next_"),
            ("IteratorCloseAll", 1, "reverse", "forward"),
            ("IteratorCloseAll", 2, "_iter_, _completion_", "_completion_, _iter_"),
        ):
            with self.subTest(op=name, step=i, old=old):
                wrong = change(name, i, old, bad)
                with self.assertRaises(ValueError):
                    emit(wrong)
                with self.assertRaises(ValueError):
                    check_rule(wrong, self.interfaces)
        renamed = SNAPSHOT
        for n in ("obj", "nextMethod", "iteratorRecord", "iterator", "method", "result", "iteratorResult",
                  "value", "done", "completionRecord", "innerResult", "return", "iter", "iters", "completion",
                  "values", "next"):
            renamed = renamed.replace(f"_{n}_", f"_new{n}_")
        for rule in read_algorithms(renamed, headers=iterator_schema.HEADERS, productions={}):
            self.assertEqual(emit(rule), emit(self.named[rule.name]))
            check_rule(rule, self.interfaces)
        for name, i, before, after, text in (
            ("GetIteratorDirect", 2, "*false*", "*true*", "mk(obj, method, true)"),
            ("IteratorComplete", 1, '"done"', '"value"', 'ascii("value")'),
            ("IteratorValue", 1, '"value"', '"done"', 'ascii("done")'),
            ("CreateIteratorResultObject", 2, '"value"', '"other"', 'ascii("other")'),
            ("CreateIteratorResultObject", 3, '"done"', '"other"', 'ascii("other")'),
            ("IteratorNext", 6, "*true*", "*false*", "Err(e) => { <- mark(false)"),
            ("IteratorNext", 10, "*true*", "*false*", "Ok(_) => { <- mark(false)"),
            ("IteratorStep", 4, "*true*", "*false*", "Err(e) => { <- mark(false)"),
            ("IteratorStep", 8, "*true*", "*false*", "Ok(true) => { <- mark(false)"),
            ("IteratorStepValue", 6, "*true*", "*false*", "Err(e) => { <- mark(false)"),
        ):
            self.assertIn(text, iterator_model.compare(change(name, i, before, after)))

    def test_iterator_result_links_explain_the_two_calls(self):
        by_name = {r["name"]: r["steps"] for r in self.index["rules"]}
        saved = [s["unwrap"] for s in by_name["IteratorNext"] if "unwrap" in s]
        self.assertEqual([s["marker"] for s in saved], ["?", "!"])
        self.assertEqual(saved[0]["origins"], [(1, 1), (2, 1)])
        self.assertEqual(saved[1]["normal_from"], [(3,), (3, 2)])
        close = by_name["IteratorCloseAll"][-1]["unwrap"]
        self.assertTrue(close["parameter"])
        self.assertEqual(close["origins"], [(1, 1)])
        self.assertEqual(by_name["IteratorClose"][8]["unwrap"]["origins"], [(3,), (4, 3)])
        lines = SNAPSHOT.splitlines()
        for steps in by_name.values():
            for row in steps:
                if item := row.get("unwrap"):
                    a, b = item["columns"]
                    self.assertEqual(lines[row["line"] - 1][a - 1:b - 1], item["text"])
        uses = source_map.uses(self.index, "Call")
        self.assertEqual(uses.count("saved by Completion"), 3)
        self.assertEqual(uses.count("! _result_ at step 4"), 2)
        text = explain("IteratorNext", self.rules, CORRECTIONS, self.generated)
        self.assertIn("read _result_ from step 1.1 or step 2.1 (step 3 tests for a throw, 3.2 returns it)", text)
        rule = self.named["IteratorNext"]
        plan = iterator_model.read(rule)
        for change in ({"name": "_other_"}, {"origins": (1,)}, {"origins": (0,)}, {"normal_from": (5, 6)}):
            altered = replace(plan.unwrap[8], **change)
            with self.assertRaises(ValueError):
                iterator_model.check_links(rule, replace(plan, unwrap={**plan.unwrap, 8: altered}))

    def test_iterator_tree_and_reverse_order(self):
        tree = iterator_tree
        t = tree_patterns
        rec, inner = t.read("iteratorRecord"), t.read("result")
        end = t.node("EnumLiteral", name="done")
        body = t.steps(t.let("result", t.op("? IteratorStep", rec)),
                       t.guard(t.pair(inner, end), t.steps(t.returns(end))),
                       t.let("value", t.op("Completion", t.op("IteratorValue", inner))),
                       t.guard(t.predicate(t.read("value"), "Throw"),
                               t.steps(t.assign("iteratorRecord", t.TRUE, "Done"))),
                       t.returns(t.abrupt("?", t.read("value"))))
        rule = self.named["IteratorStepValue"]
        self.assertIn("mark(true)", tree.witness(rule, body, []))
        audit(rule, scan(body), {})
        raw = json.dumps(body)
        self.assertIn("mark(false)", tree.witness(rule, json.loads(raw.replace("TrueLiteral", "FalseLiteral")), []))
        with self.assertRaises(ValueError):
            tree.witness(rule, body, ["unhandled condition"])
        for a, b in (("Done", "NextMethod"), ('"result"', '"other"'), ("Throw", "Normal"),
                     ("IteratorStep", "IteratorNext"), ('"check": true', '"check": false')):
            self.assertIn(a, raw)
            with self.assertRaises(ValueError):
                tree.witness(rule, json.loads(raw.replace(a, b)), [])
        for a, b in (("Completion", "NormalCompletion"), ("IteratorValue", "IteratorComplete")):
            with self.assertRaises(ValueError):
                audit(rule, scan(json.loads(raw.replace(a, b))), {})
        result = self.named["CreateIteratorResultObject"]
        obj = t.read("obj")
        def write(k, name):
            return t.node("PerformStep", expr=t.op("! CreateDataPropertyOrThrow", obj, tree.literal(k), t.read(name)))
        allocate = t.let("obj", t.op("OrdinaryObjectCreate", tree.intrinsic("Object", "prototype")))
        body = t.steps(allocate, write("value", "value"), write("done", "done"), t.returns(obj))
        self.assertIn("esmeta_result", tree.witness(result, body, []))
        audit(result, scan(body), {})
        order = t.steps(allocate, write("done", "done"), write("value", "value"), t.returns(obj))
        with self.assertRaises(ValueError):
            tree.witness(result, order, [])
        with self.assertRaises(ValueError):
            tree.witness(result, json.loads(json.dumps(body).replace('"check": false', '"check": true')), [])
        collect = self.named["IteratorToList"]
        body = tree.pattern(collect.clause)
        self.assertIn("esmeta_collect_step", tree.witness(collect, body, []))
        audit(collect, scan(body), {})
        raw = json.dumps(body)
        for old, new in (("AppendStep", "PrependStep"), ("NoCondition", "ExprCondition"),
                         ("EmptyList", "ListItems"), ('"next"', '"values"'), ('"check": true', '"check": false')):
            self.assertIn(old, raw)
            with self.assertRaises(ValueError):
                tree.witness(collect, json.loads(raw.replace(old, new)), [])
        closing = self.named["IteratorCloseAll"]
        body = tree.pattern(closing.clause)
        self.assertIn("esmeta_close_all", tree.witness(closing, body, []))
        body["BlockStep"]["block"]["StepBlock"]["steps"][0]["SubStep"]["step"]["ForEachStep"]["forward"] = True
        with self.assertRaises(ValueError):
            tree.witness(closing, body, [])
        get = self.named["IteratorValue"]
        body = t.steps(t.returns(t.op("? Get", t.read("iteratorResult"), tree.literal("done"))))
        self.assertIn('ascii("done")', tree.witness(get, body, []))

    def test_arguments_internal_calls_and_assertions(self):
        rules = [r for r in self.rules if r.clause in arguments_schema.INTERNAL]
        self.assertEqual([len(r.steps) for r in rules], [7, 19, 5, 9, 6])
        self.assertEqual({destination(r) for r in rules}, {ARGUMENT_METHODS})
        self.assertEqual([r.name for r in rules],
                         [f"ArgumentsExoticObject.[[{name}]]" for name in arguments_schema.METHODS])
        verify({ARGUMENT_METHODS: self.generated[ARGUMENT_METHODS]})
        for rule, count in zip(rules, (2, 6, 2, 2, 2)):
            self.assertEqual(self.interfaces[rule.name].receiver, "Arguments")
            sites = [c for _, calls in check_rule(rule, self.interfaces).values() for _, c in calls]
            normal = [c for c in sites if c["marker"] == "!"]
            self.assertEqual(len(normal), count)
            for c in normal:
                self.assertTrue(c["normal_from"])
                self.assertEqual(c["normal"], arguments_methods.NORMAL[c["name"]])
                if c["name"] == "Set":
                    expected = (7, 2, 1, 1) if rule.clause == arguments_schema.DEFINE else (3, 1)
                    self.assertEqual(c["normal_from"][-1], expected)
                if c["name"] == "[[Delete]]":
                    self.assertEqual(c["receiver"]["text"], "_map_")
            for i in range(len(rule.steps)):
                with self.subTest(method=rule.name, missing=i + 1), self.assertRaises(ValueError):
                    emit(replace(rule, steps=rule.steps[:i] + rule.steps[i + 1:]))
        for before, after in (("an arguments exotic object _args_", "an ordinary object _args_"),
                              ("an arguments exotic object _args_", "an arguments exotic object _P_")):
            with self.assertRaises(ValueError):
                read_algorithms(SNAPSHOT.replace(before, after), headers=arguments_schema.INTERNAL, productions={})

    def test_arguments_method_dispatch_and_copy(self):
        own, define, get, put, delete = [r for r in self.rules if r.clause in arguments_schema.INTERNAL]

        def change(rule, i, old, new):
            steps = list(rule.steps)
            self.assertIn(old, steps[i - 1])
            steps[i - 1] = steps[i - 1].replace(old, new)
            return replace(rule, steps=tuple(steps))

        for r, i, old, bad in (
            (own, 1, "_args_", "_map_"), (own, 2, "*undefined*", "*null*"), (own, 3, "ParameterMap", "Prototype"),
            (own, 4, "! HasOwnProperty", "? HasOwnProperty"), (own, 6, "[[Value]]", "[[Get]]"),
            (own, 6, "_map_", "_args_"), (own, 7, "_desc_", "_isMapped_"),
            (define, 2, "_map_", "_args_"), (define, 3, "_Desc_", "_args_"),
            (define, 4, " and ", " or "), (define, 5, "does not have", "has"),
            (define, 6, "a copy of ", ""), (define, 7, "_newArgDesc_", "_Desc_"),
            (define, 8, "_newArgDesc_", "_Desc_"), (define, 9, "_allowed_", "_isMapped_"),
            (define, 11, "_Desc_", "_newArgDesc_"), (define, 12, "_map_", "_args_"),
            (define, 14, "_Desc_", "_newArgDesc_"), (define, 15, "writable", "configurable"),
            (define, 16, "_Desc_", "_newArgDesc_"), (define, 17, " and ", " or "),
            (define, 18, "! ", "? "), (get, 1, "_args_", "_Receiver_"),
            (get, 3, "_Receiver_", "_args_"), (get, 4, "_map_", "_args_"), (get, 5, "! ", "? "),
            (put, 1, "_Receiver_", "_V_"), (put, 2, "*false*", "*true*"), (put, 4, "_args_", "_Receiver_"),
            (put, 5, "_isMapped_", "_other_"), (put, 8, "_V_", "_Receiver_"), (put, 9, "? ", "! "),
            (delete, 3, "_args_", "_map_"), (delete, 4, " and ", " or "), (delete, 5, "_map_", "_args_"),
            (delete, 6, "_result_", "_isMapped_"),
        ):
            with self.subTest(method=r.name, step=i):
                wrong = change(r, i, old, bad)
                with self.assertRaises(ValueError):
                    emit(wrong)
                with self.assertRaises(ValueError):
                    check_rule(wrong, self.interfaces)
        for r, i, before, after, text in (
            (define, 5, "*false*", "*true*", "d.writable() == Some(true)"),
            (define, 16, "*false*", "*true*", "v, true)"),
            (define, 17, "*false*", "*true*", "if d.writable() == Some(true)"),
            (put, 8, "*false*", "*true*", "v, true)"),
        ):
            self.assertIn(text, arguments_methods.read(change(r, i, before, after)).code)
        renamed = SNAPSHOT
        for name in ("P", "args", "Receiver", "isMapped", "newArgDesc", "map", "Desc", "desc", "V"):
            renamed = renamed.replace(f"_{name}_", f"_new{name}_")
        for rule in read_algorithms(renamed, headers=arguments_schema.INTERNAL, productions={}):
            self.assertEqual(emit(rule), emit(self.named[rule.name]))
            check_rule(rule, self.interfaces)

        old = replace(get, steps=(*get.steps[:2], "1. If _isMapped_ is *false*, then",
                                  "  1. Return ? OrdinaryGet(_args_, _P_, _Receiver_).", "1. Else,",
                                  "  " + get.steps[3], "  " + get.steps[4]))
        self.assertEqual(arguments_methods.compare(get), arguments_methods.compare(old, earlier=True))
        with self.assertRaises(ValueError):
            emit(old)
        with self.assertRaises(ValueError):
            arguments_methods.read(get, earlier=True)

    def test_arguments_method_tree_distinguishes_the_map_receiver(self):
        tree = arguments_method_tree
        rule = self.named["ArgumentsExoticObject.[[Get]]"]
        table, obj, k, r, hit = [declarative_tree.var(x) for x in ("t", "args", "P", "Receiver", "present")]
        ref, field, op = declarative_tree.ref, declarative_tree.field, closure_tree.op
        text = "_t_ contains a formal parameter mapping for _P_"
        steps = [
            {"LetStep": {"variable": table, "expr": ref(field(obj, "ParameterMap"))}},
            {"LetStep": {"variable": hit, "expr": tree.normal(op("HasOwnProperty", ref(table), ref(k)))}},
            {"IfStep": {"cond": tree.test(ref(hit), tree.NO), "elseStep": None, "thenStep": {"ReturnStep": {
                "expr": tree.thrown("OrdinaryGet", ref(obj), ref(k), ref(r))}}}},
            {"AssertStep": {"cond": {"ExpressionCondition": {"expr": {"YetExpression": {"str": text, "block": None}}}}}},
            {"ReturnStep": {"expr": tree.normal(op("Get", ref(table), ref(k)))}},
        ]
        body = {"BlockStep": {"block": {"StepBlock": {"steps": [
            {"SubStep": {"step": step, "directive": None}} for step in steps]}}}}
        self.assertIn("esmeta_arguments_get", tree.witness(rule, body, [text]))
        parsed = scan(body)
        audit(rule, parsed, {})
        parsed.assertions -= 1
        with self.assertRaises(ValueError):
            audit(rule, parsed, {})
        for before, after in (("ParameterMap", "Prototype"), ("Receiver", "args"), ("FalseLiteral", "TrueLiteral"),
                              ('"t"', '"args"'), ('"check": false', '"check": true'), ("_P_", "_Receiver_")):
            raw = json.dumps(body)
            self.assertIn(before, raw)
            with self.assertRaises(ValueError):
                tree.witness(rule, json.loads(raw.replace(before, after)), [text])

    def test_arguments_allocations_and_definition_origins(self):
        rules = [r for r in self.rules if r.clause in arguments_schema.HEADERS]
        self.assertEqual([len(r.steps) for r in rules], [12, 33])
        self.assertEqual({destination(r) for r in rules}, {ARGUMENT_OBJECTS})
        verify({ARGUMENT_OBJECTS: self.generated[ARGUMENT_OBJECTS]})
        for rule, expected in zip(rules, ([2, 2, 5, 2, 2], [8, 14, 8, 10, 19, 8, 8])):
            calls = [c for _, sites in check_rule(rule, self.interfaces).values() for _, c in sites]
            normal = [c for c in calls if c["marker"] == "!"]
            self.assertEqual([c["normal_from"] for c in normal], [[(i,)] for i in expected])
            self.assertTrue(all("Arguments::" in c["normal"] for c in normal))
            for i in range(len(rule.steps)):
                with self.subTest(rule=rule.name, removed=i + 1), self.assertRaises(ValueError):
                    emit(replace(rule, steps=rule.steps[:i] + rule.steps[i + 1:]))
        self.assertEqual([c["arguments"][0]["inferred"] for c in calls if c["name"].startswith("DefineProperty")],
                         ["Arguments"] * 3)
        get, put, define = calls[-6:-3]
        self.assertEqual([c["name"] for c in (get, put, define)],
                         ["MakeArgGetter", "MakeArgSetter", "[[DefineOwnProperty]]"])
        self.assertEqual([a["inferred"] for a in get["arguments"]], ["String", "Environment"])
        self.assertEqual(define["receiver"]["text"], "_map_")
        self.assertIn("private_writes", define["normal"])

    def test_arguments_loop_order_bindings_and_descriptors(self):
        plain, mapped = [r for r in self.rules if r.clause in arguments_schema.HEADERS]

        def change(rule, i, old, new):
            steps = list(rule.steps)
            self.assertIn(old, steps[i - 1])
            steps[i - 1] = steps[i - 1].replace(old, new)
            return replace(rule, steps=tuple(steps))

        for r, i, old, bad in (
            (plain, 2, "Object.prototype", "Array.prototype"), (plain, 3, "*undefined*", "*null*"),
            (plain, 4, "𝔽(_len_)", "_len_"), (plain, 7, "_index_", "_len_"),
            (plain, 8, "! ToString", "? ToString"), (plain, 9, "+ 1", "- 1"),
            (plain, 10, "iterator", "match"), (plain, 11, "ThrowTypeError", "TypeError"),
            (mapped, 1, "may contain", "must contain"), (mapped, 3, "[[ParameterMap]]", "[[Call]]"),
            (mapped, 4, "getownproperty", "delete"), (mapped, 8, "Delete", "Get"),
            (mapped, 10, "*null*", "*undefined*"), (mapped, 11, "_map_", "_obj_"),
            (mapped, 12, "_formals_", "_argumentsList_"), (mapped, 13, "_parameterNames_", "_formals_"),
            (mapped, 15, "_len_", "_numberOfParameters_"), (mapped, 17, "_val_", "_index_"),
            (mapped, 19, "length", "name"), (mapped, 21, "_numberOfParameters_", "_len_"),
            (mapped, 22, "≥", ">"), (mapped, 23, "_parameterNames_", "_argumentsList_"),
            (mapped, 24, "does not contain", "contains"), (mapped, 25, "_mappedNames_", "_parameterNames_"),
            (mapped, 26, "_len_", "_numberOfParameters_"), (mapped, 27, "_env_", "_func_"),
            (mapped, 28, "_name_", "_val_"), (mapped, 29, "_map_", "_obj_"),
            (mapped, 29, "[[Get]]: _g_", "[[Get]]: _p_"), (mapped, 30, "- 1", "+ 1"),
            (mapped, 31, "values", "keys"), (mapped, 32, "_func_", "_env_"), (mapped, 33, "_obj_", "_map_"),
        ):
            wrong = change(r, i, old, bad)
            with self.subTest(rule=r.name, step=i, old=old):
                with self.assertRaises(ValueError):
                    emit(wrong)
                with self.assertRaises(ValueError):
                    check_rule(wrong, self.interfaces)
        for r, i, old, new, part, flags in (
            (plain, 4, "*true*", "*false*", "length", ("false", "false", "false")),
            (plain, 11, "*false*", "*true*", "callee", ("true", "true")),
            (mapped, 29, "*false*", "*true*", "link", ("true", "true")),
            (mapped, 31, "*false*", "*true*", "iterator", ("true", "true", "true")),
            (mapped, 32, "*true*", "*false*", "callee", ("false", "false", "false")),
        ):
            edited = change(r, i, old, new)
            self.assertEqual(getattr(arguments_model.read(edited), part), flags)
            self.assertNotEqual(emit(r), emit(edited))
        renamed = SNAPSHOT
        for old, new in (("_index_", "_position_"), ("_map_", "_table_"), ("_len_", "_size_"),
                         ("_formals_", "_params_"), ("_name_", "_key_"), ("_env_", "_parent_")):
            renamed = renamed.replace(old, new)
        for rule in read_algorithms(renamed, headers=arguments_schema.HEADERS, productions={}):
            self.assertEqual(emit(rule), emit(self.named[rule.name]))
            check_rule(rule, self.interfaces)

    def test_arguments_tree_checks_both_private_accessors(self):
        read, write = [arguments_tree.ref(arguments_tree.var(x)) for x in ("g", "p")]
        prefix = [("Set", write), ("Get", read)]
        fields = [[{"FieldLiteral": {"name": n}}, expr] for n, expr in
                  prefix + [("Enumerable", {"FalseLiteral": {}}), ("Configurable", {"TrueLiteral": {}})]]
        desc = {"RecordExpression": {"tname": "PropertyDescriptor", "fields": fields,
                                     "form": {"SyntaxLiteral": {"prefix": None}}}}
        self.assertEqual(arguments_tree.flags(desc, prefix, data=False), "false, true")
        for bad in (prefix[::-1], [("Set", read), ("Get", write)], [("Set", write), ("Get", write)]):
            with self.assertRaises(ValueError):
                arguments_tree.flags(desc, bad, data=False)
        with self.assertRaises(ValueError):
            arguments_tree.flags(desc, prefix, data=True)

    def test_builtin_layout_and_captured_call_interfaces(self):
        rules = [r for r in self.rules if r.clause in builtin_schema.HEADERS]
        self.assertEqual([len(r.steps) for r in rules], [1, 17, 5, 5])
        self.assertEqual({destination(r) for r in rules}, {BUILTINS})
        verify({BUILTINS: self.generated[BUILTINS]})
        calls = {r.name: [data for _, sites in check_rule(r, self.interfaces).values() for _, data in sites]
                 for r in rules}
        self.assertEqual([(site["name"], len(site["arguments"])) for site in calls["CreateBuiltinFunction"]],
                         [("SetFunctionLength", 2), ("SetFunctionName", 2), ("SetFunctionName", 3)])
        for op, method, output, lemma in (("MakeArgGetter", "GetBindingValue", "Value", "read"),
                                          ("MakeArgSetter", "SetMutableBinding", "Unused", "write")):
            outer, inner, create = calls[op]
            self.assertEqual((outer["name"], outer["arguments"][0]["inferred"]), ("NormalCompletion", output))
            self.assertEqual((inner["name"], inner["marker"], inner["receiver"]["text"]), (method, "!", "_env_"))
            self.assertIn("Arg::" + lemma, inner["normal"])
            self.assertEqual([a["inferred"] for a in create["arguments"]],
                             ["BuiltinBehaviour", "Index", "String", "List<SlotName>"])
            self.assertEqual(create["result"], "BuiltinFunction")
        for paragraph in builtin_schema.requirements(SNAPSHOT):
            with self.assertRaisesRegex(ValueError, "slot requirements"):
                read_algorithms(SNAPSHOT.replace(paragraph, ""), headers=builtin_schema.HEADERS, productions={})
            with self.assertRaisesRegex(ValueError, "slot requirements"):
                read_algorithms(SNAPSHOT + "\n" + paragraph, headers=builtin_schema.HEADERS, productions={})
        for rule in rules:
            for i in range(len(rule.steps)):
                with self.subTest(rule=rule.name, removed=i + 1), self.assertRaises(ValueError):
                    emit(replace(rule, steps=rule.steps[:i] + rule.steps[i + 1:]))

    def test_builtin_creation_tracks_the_actual_bindings_and_choices(self):
        normal, create, get, put = [r for r in self.rules if r.clause in builtin_schema.HEADERS]

        def change(rule, step, old, new):
            lines = list(rule.steps)
            self.assertIn(old, lines[step - 1])
            lines[step - 1] = lines[step - 1].replace(old, new)
            return replace(rule, steps=tuple(lines))

        for r, i, old, bad in (
            (normal, 1, "~normal~", "~throw~"), (normal, 1, "~empty~", "_value_"),
            (create, 1, "current", "initial"), (create, 2, "_realm_", "_outer_"),
            (create, 4, "built-in-function-objects", "ordinary-objects"),
            (create, 5, "_additionalInternalSlotsList_", "_internalSlotsList_"),
            (create, 6, "_behaviour_", "_other_"), (create, 7, "[[Async]]", "[[Prototype]]"),
            (create, 8, "_prototype_", "_realm_"), (create, 10, "_func_", "_realm_"),
            (create, 11, "*null*", "*undefined*"), (create, 12, "_length_", "_name_"),
            (create, 13, " is not ", " is "), (create, 14, "_name_", "_prefix_"),
            (create, 16, ", _prefix_", ""), (create, 17, "_func_", "_realm_"),
            (get, 1, "_name_ and _env_", "_env_ and _name_"), (get, 2, "! ", "? "),
            (get, 3, "_getterClosure_", "_name_"), (get, 4, "_getter_", "_other_"),
            (put, 1, "_value_", "_env_"), (put, 2, "_value_", "_name_"),
            (put, 2, "NormalCompletion", "ThrowCompletion"), (put, 3, "« »", "« [[Realm]] »"),
            (put, 5, "_setter_", "_setterClosure_"),
        ):
            wrong = change(r, i, old, bad)
            with self.subTest(rule=r.name, step=i, old=old):
                with self.assertRaises(ValueError):
                    emit(wrong)
                with self.assertRaises(ValueError):
                    check_rule(wrong, self.interfaces)
        for r, i, old, new, expected in (
            (create, 3, "*false*", "*true*", "None => true"),
            (create, 9, "*true*", "*false*", "realm, proto, false"),
            (put, 2, "*false*", "*true*", "f.name, v, true"),
            (get, 3, ", 0,", ", 1,", "Arity(1)"),
        ):
            self.assertIn(expected, builtin_model.read(change(r, i, old, new)).code)
        renamed = SNAPSHOT
        for old, new in (("_env_", "_envRecord_"), ("_func_", "_builtIn_"), ("_getterClosure_", "_read_"),
                         ("_setterClosure_", "_write_"), ("_prototype_", "_proto_"), ("_value_", "_item_")):
            renamed = renamed.replace(old, new)
        for rule in read_algorithms(renamed, headers=builtin_schema.HEADERS, productions={}):
            self.assertEqual(emit(rule), emit(self.named[rule.name]))
            check_rule(rule, self.interfaces)

    def test_builtin_tree_rechecks_the_record_and_optional_calls(self):
        normal = self.named["NormalCompletion"]
        fields = [[{"FieldLiteral": {"name": name}}, value] for name, value in (
            ("Type", {"EnumLiteral": {"name": "normal"}}),
            ("Value", declarative_tree.ref(declarative_tree.var("value"))),
            ("Target", {"EnumLiteral": {"name": "empty"}}))]
        record = {"RecordExpression": {"tname": "Completion Record", "fields": fields,
                                        "form": {"SyntaxLiteral": {"prefix": None}}}}
        step = {"ReturnStep": {"expr": record}}
        body = {"BlockStep": {"block": {"StepBlock": {"steps": [{"SubStep": {"step": step, "directive": None}}]}}}}
        self.assertIn("esmeta_normal", builtin_tree.witness(normal, body, []))
        for old, wrong in (("Target", "Value"), ("normal", "return"), ("value", "other"), ("empty", "normal")):
            with self.assertRaises(ValueError):
                builtin_tree.witness(normal, json.loads(json.dumps(body).replace(old, wrong)), [])
        create = self.named["CreateBuiltinFunction"]
        sites = [Call("SetFunctionLength", 2, ""), Call("SetFunctionName", 2, ""), Call("SetFunctionName", 3, "")]
        audit(create, Calls(named=sites), {})
        for bad in (sites[::-1], sites[:2], sites[:2] + sites[1:2]):
            with self.assertRaises(ValueError):
                audit(create, Calls(named=bad), {})
        header = create.header.replace("a non-negative integer or +&infin;", "a math value")
        self.assertIn("positive infinity", check_header(create, header))
        with self.assertRaises(ValueError):
            check_header(create, header, strict=True)

    def test_ordinary_function_slots_and_typed_calls(self):
        active = self.named["GetActiveScriptOrModule"]
        create = self.named["OrdinaryFunctionCreate"]
        self.assertEqual(len(active.steps) + len(create.steps), 27)
        self.assertEqual(destination(active), CLOSURES)
        self.assertEqual(destination(create), CLOSURES)
        verify({CLOSURES: self.generated[CLOSURES]})
        checked = check_rule(create, self.interfaces)
        found = {site.name: data for _, these in checked.values() for site, data in these}
        self.assertEqual(len(found), 5)
        args = found["SetFunctionLength"]["arguments"]
        self.assertEqual([(x["inferred"], x["expected"], x["refine"]) for x in args],
                         [("PlainFunction", "Function", False), ("Index", "FunctionLength", False)])
        self.assertEqual(found["ExpectedArgumentCount"]["receiver"]["text"], "_ParameterList_")
        for name, result in (("ExpectedArgumentCount", "String"), ("IsStrict", "Index"),
                             ("OrdinaryObjectCreate", "Value"), ("GetActiveScriptOrModule", "Script")):
            wrong = replace(self.interfaces[name], result=result)
            with self.subTest(name=name), self.assertRaises(ValueError):
                check_rule(create, {**self.interfaces, name: wrong})
        table = rows(SNAPSHOT, FUNCTION_TABLE, 3)
        self.assertEqual(len(table), 15)
        self.assertEqual(create.layout, closure_schema.layout(table))
        self.assertFalse(create.layout.optional_home)
        for bad in (table[:-1], [*table, table[0]], [[table[0][0], "a String"], *table[1:]]):
            with self.assertRaisesRegex(ValueError, "function slot table"):
                closure_schema.layout(bad)
        changed = [[k, "an Object or *undefined*" if k == "[[HomeObject]]" else t] for k, t in table]
        new = replace(create, layout=closure_schema.layout(changed))
        self.assertTrue(new.layout.optional_home)
        self.assertIn("listed_home(s: Slots) → Bool { true }", closure_model.emit(new))
        self.assertEqual(closure_model.emit(create).replace("s.home.is_some()", "true"), closure_model.emit(new))
        with self.assertRaisesRegex(ValueError, "missing function slot table"):
            emit(replace(new, layout=None))

    def test_ordinary_function_assignments_and_modes(self):
        r = self.named["OrdinaryFunctionCreate"]

        def edit(i, old, new):
            steps = list(r.steps)
            self.assertIn(old, steps[i - 1])
            steps[i - 1] = steps[i - 1].replace(old, new)
            return replace(r, steps=tuple(steps))

        for i, old, bad in (
            (1, FUNCTION_TABLE, "table-other"), (2, "_internalSlotsList_", "_env_"),
            (3, "Call", "Construct"), (3, "argumentslist", "argumentslist-newtarget"),
            (4, "_sourceText_", "_Body_"), (5, "_ParameterList_", "_Body_"),
            (6, "_Body_", "_ParameterList_"), (7, "_Body_", "_ParameterList_"),
            (8, "_Strict_", "_thisMode_"), (9, "_F_", "_Body_"),
            (10, "Else if", "If"), (11, "~global~", "~lexical-this~"), (12, "*false*", "*null*"),
            (13, "_env_", "_privateEnv_"), (14, "PrivateEnvironment", "Environment"),
            (15, "GetActiveScriptOrModule()", "*null*"), (16, "current", "initial"),
            (17, "*undefined*", "*null*"), (18, "Fields", "PrivateMethods"),
            (19, "_F_", "_other_"), (20, "~empty~", "*undefined*"),
            (21, "_ParameterList_", "_Body_"), (22, "_len_", "_Strict_"), (23, "_F_", "_functionPrototype_"),
        ):
            wrong = edit(i, old, bad)
            with self.subTest(step=i, old=old):
                with self.assertRaises(ValueError):
                    emit(wrong)
                with self.assertRaises(ValueError):
                    check_rule(wrong, self.interfaces)
        for i, old, new, text in (
            (9, "~lexical-this~", "~non-lexical-this~", "if ! lexical"),
            (9, "~lexical~", "~strict~", "if lexical {\n            StrictThis"),
            (10, "*true*", "*false*", "if ! strict"),
            (11, "~global~", "~lexical~", "else { LexicalThis }"),
            (12, "*false*", "*true*", "[], [], None, true"),
        ):
            self.assertIn(text, closure_model.emit(edit(i, old, new)))
        for i in range(len(r.steps)):
            with self.subTest(removed=i + 1), self.assertRaises(ValueError):
                emit(replace(r, steps=r.steps[:i] + r.steps[i + 1:]))
        renamed = SNAPSHOT
        for old, new in (("_F_", "_func_"), ("_env_", "_record_"), ("_Body_", "_body_"),
                         ("_Strict_", "_isStrict_"), ("_len_", "_count_")):
            renamed = renamed.replace(old, new)
        _, same = read_algorithms(renamed, headers=closure_schema.HEADERS, productions={})
        self.assertEqual(closure_model.emit(same), closure_model.emit(r))
        check_rule(same, self.interfaces)

    def test_active_script_search_and_projection(self):
        r = self.named["GetActiveScriptOrModule"]
        merged = r.steps[2] + " Otherwise, return " + r.steps[3].removeprefix("1. Return ")
        earlier = replace(r, steps=(*r.steps[:2], merged))
        self.assertEqual(closure_model.active(earlier, earlier=True), closure_model.active(r))
        for rule, old, wrong in ((r, "empty", "nonempty"), (r, "topmost", "bottommost"),
                                 (r, "is not", "is"), (r, "Return _ec_", "Return _other_"),
                                 (earlier, "Otherwise, return", "Return")):
            steps = tuple(s.replace(old, wrong) for s in rule.steps)
            with self.subTest(old=old), self.assertRaises(ValueError):
                closure_model.active(replace(rule, steps=steps), earlier=rule is earlier)
        prose = [s[3:] for s in r.steps[:3]]

        def projection(name="ec", component="ScriptOrModule", texts=prose):
            steps = [{"YetStep": {"expr": {"YetExpression": {"str": t, "block": None}}}} for t in texts]
            access = {"base": declarative_tree.var(name), "name": component,
                      "kind": {"Component": {"hasPostfix": False}}, "form": {"Apo": {"desc": None}}}
            steps.append({"ReturnStep": {"expr": declarative_tree.ref({"Access": access})}})
            subs = [{"SubStep": {"directive": None, "step": step}} for step in steps]
            body = {"BlockStep": {"block": {"StepBlock": {"steps": subs}}}}
            return closure_tree.active(r, body, prose)

        self.assertIn("esmeta_active", projection())
        for changes in ({"name": "other"}, {"component": "Realm"}, {"texts": prose[::-1]}):
            with self.assertRaises(ValueError):
                projection(**changes)
        target = declarative_tree.var("f")
        step = {"SetStep": {"ref": declarative_tree.field(target, "Strict"), "expr": {"TrueLiteral": {}}}}
        self.assertEqual(closure_tree.read(step, target, "Strict"), {"TrueLiteral": {}})
        with self.assertRaises(ValueError):
            closure_tree.read(step, declarative_tree.var("g"), "Strict")
        with self.assertRaises(ValueError):
            closure_tree.read(step, target, "ThisMode")

    def test_block_calls_and_choices(self):
        rule = self.named["BlockDeclarationInstantiation"]
        self.assertEqual(rule.clause, BLOCK_INIT)
        self.assertEqual(destination(rule), BLOCK_CODE)
        verify({BLOCK_CODE: self.generated[BLOCK_CODE]})
        checked = check_rule(rule, self.interfaces)
        self.assertEqual(len(rule.steps), 24)
        sites = [(site, data) for _, these in checked.values() for site, data in these]
        self.assertEqual(len(sites), 12)
        methods = [data for site, data in sites if site.kind == "method"]
        self.assertEqual(len(methods), 7)
        self.assertTrue(all("BlockInit::total" in d["normal"] for d in methods))
        (invoke,) = [s for s, _ in sites if s.name == "InstantiateFunctionObject"]
        self.assertEqual((invoke.base, invoke.args), ("_d_", ("_env_", "_privateEnv_")))
        self.assertTrue(rule.steps[14][invoke.start:invoke.end].endswith("and _privateEnv_"))
        contract = self.interfaces[invoke.name]
        for wrong in (replace(contract, inputs=contract.inputs[::-1]), replace(contract, result="Object")):
            with self.assertRaises(ValueError):
                check_rule(rule, {**self.interfaces, invoke.name: wrong})
        for i, expected in ((5, "if ! constant"), (6, "create_immutable_binding(name, false"),
                            (9, "if env.has_binding(name)"), (10, "create_mutable_binding(name, true"),
                            (12, "create_mutable_binding(name, true"), (21, "set_mutable_binding(name, value, true")):
            steps = list(rule.steps)
            old = "*true*" if i < 9 else "*false*"
            steps[i - 1] = steps[i - 1].replace(old, "*false*" if i < 9 else "*true*")
            changed = replace(rule, steps=tuple(steps))
            check_rule(changed, self.interfaces)
            self.assertIn(expected, block_model.emit(changed))
        substitutions = (("_privateEnv_", "_private_"), ("_declarations_", "_all_"), ("_d_", "_x_"),
                         ("_dn_", "_n_"), ("_fn_", "_k_"), ("_fo_", "_v_"))
        renamed = SNAPSHOT
        for a, b in substitutions:
            renamed = renamed.replace(a, b)
        (new,) = read_algorithms(renamed, headers={BLOCK_INIT: rule.header}, productions={})
        check_rule(new, self.interfaces)
        self.assertEqual(block_model.emit(new), block_model.emit(rule))

    def test_block_scope_receivers_and_markers(self):
        r = self.named["BlockDeclarationInstantiation"]
        for i, old, wrong in (
            (1, "_code_", "_env_"), (2, "PrivateEnvironment", "LexicalEnvironment"),
            (3, "_d_", "_env_"), (4, "_d_", "_code_"), (4, "_dn_", "_d_"),
            (5, "_d_", "_dn_"), (6, "!", "?"), (6, "_dn_", "_fn_"),
            (8, "normative-optional", "legacy"), (9, "_env_", "_privateEnv_"),
            (10, "  1.", "1."), (11, "Else", "Otherwise"), (12, "*false*", "*null*"),
            (13, "AsyncGeneratorDeclaration", "AsyncFunctionDeclaration"),
            (14, "sole", "first"), (14, "_d_", "_code_"),
            (15, "_env_ and _privateEnv_", "_privateEnv_ and _env_"), (15, "_d_", "_dn_"),
            (16, "web browser", "host"), (17, "uninitialized", "immutable"), (18, "_fn_", "_dn_"),
            (19, "  1.", "1."), (20, "FunctionDeclaration", "GeneratorDeclaration"),
            (21, "_fo_", "_fn_"), (22, "Else", "Otherwise"),
            (23, "_env_", "_other_"), (24, "~unused~", "*undefined*"),
        ):
            steps = list(r.steps)
            self.assertIn(old, steps[i - 1])
            steps[i - 1] = steps[i - 1].replace(old, wrong)
            bad = replace(r, steps=tuple(steps))
            with self.subTest(step=i, old=old):
                with self.assertRaises(ValueError):
                    emit(bad)
                with self.assertRaises(ValueError):
                    check_rule(bad, self.interfaces)
        for i in range(len(r.steps)):
            with self.subTest(removed=i + 1), self.assertRaises(ValueError):
                block_model.emit(replace(r, steps=r.steps[:i] + r.steps[i + 1:]))
        for bad in ("_env_ or _privateEnv_", "_env_, _privateEnv_", "_env_",
                    "_env_ and _privateEnv_ and _other_"):
            with self.assertRaisesRegex(ValueError, "argument list"):
                calls(r.steps[14].replace("_env_ and _privateEnv_", bad))

    def test_block_annex_replaces_two_exact_steps(self):
        current = self.named["BlockDeclarationInstantiation"]
        steps = current.steps
        annex = block_model.OLD
        first, second = block_model.CREATE, block_model.FILL

        def old(anchor, ordinary):
            note = f' NOTE: This step is replaced in section <emu-xref href="#{annex}"></emu-xref>.'
            return ordinary[2:].replace("1. ", f'1. [id="{anchor}"] ') + note

        def changes(anchor, replacements):
            return (f'<p>During BlockDeclarationInstantiation the following steps are performed in place of step '
                    f'<emu-xref href="#{anchor}"></emu-xref>:</p>\n'
                    f'<emu-alg replaces-step="{anchor}">\n' + "\n".join(replacements) + "\n</emu-alg>\n")

        body = (f'<emu-annex id="{annex}"><h1>Changes to BlockDeclarationInstantiation</h1>\n'
                + changes(first, [s[8:] for s in steps[8:10]])
                + changes(second, ["1. Perform the following steps:", *(s[4:] for s in steps[16:21])])
                + "</emu-annex>")
        earlier = replace(current, steps=(*steps[:7], old(first, steps[11]), *steps[12:15],
                                          old(second, steps[22]), steps[23]))
        self.assertEqual(len(earlier.steps), 13)
        self.assertEqual(block_model.earlier(body, earlier), current)
        for bad in (body + body, body.replace("<h1>", ""), body.replace(first, second, 1),
                    body.replace("the following steps:", "these steps:"),
                    body.replace("</emu-annex>", "<p>Extra</p></emu-annex>")):
            with self.assertRaises(ValueError):
                block_model.earlier(bad, earlier)
        for anchor in (first, second):
            moved = tuple(s.replace(anchor, "other") for s in earlier.steps)
            with self.assertRaises(ValueError):
                block_model.earlier(body, replace(earlier, steps=moved))
        edited = body.replace("*false*", "*true*", 1)
        newer = block_model.earlier(edited, earlier)
        self.assertIn("if env.has_binding(name)", block_model.emit(newer))
        self.assertEqual(newer.steps[11], current.steps[11])
        self.assertEqual(newer.steps[22], current.steps[22])

    def test_block_tree_checks_loop_order_and_unparsed_guards(self):
        r = self.named["BlockDeclarationInstantiation"]
        name = declarative_tree.var("dn")
        item = declarative_tree.ref(declarative_tree.var("d"))
        names = block_tree.sdo(item, "BoundNames", article=True)
        inner = {"ReturnStep": {}}
        header = {"variable": name, "expr": names, "ty": None, "forward": True, "body": inner}
        tree = block_tree.Tree(r)
        self.assertEqual(tree.loop({"ForEachStep": header}, names), (declarative_tree.ref(name), [inner]))
        for bad in (dict(header, forward=False), dict(header, ty="String"),
                    dict(header, expr=block_tree.sdo(item, "BoundNames")), dict(header, variable=declarative_tree.var("env"))):
            with self.assertRaises(ValueError):
                block_tree.Tree(r).loop({"ForEachStep": bad}, names)
        with self.assertRaisesRegex(ValueError, "duplicate binder"):
            tree.loop({"ForEachStep": header}, names)
        guard = block_tree.expect(r.steps[7])
        step = {"SubStep": {"directive": None, "step": inner}}

        def host(children):
            prose = {"str": guard, "block": {"StepBlock": {"steps": children}}}
            return {"YetStep": {"expr": {"YetExpression": prose}}}

        self.assertEqual(block_tree.unparsed(host([step]), guard), inner)
        with self.assertRaises(ValueError):
            block_tree.unparsed(host([step]), block_tree.expect(r.steps[15]))
        for children in ([], [step, step]):
            with self.assertRaises(ValueError):
                block_tree.unparsed(host(children), guard)
        with self.assertRaisesRegex(ValueError, "five unparsed"):
            block_tree.witness(r, {}, [guard])

    def test_binding_access_esmeta_checks_defaulting_and_dispatch(self):
        t, n = tree_patterns, tree_patterns.node
        resolve = self.named["ResolveBinding"]
        init = self.named["InitializeReferencedBinding"]
        raw = resolve.steps[3].removeprefix("1. ")
        env = t.read("env")
        test = t.compound(t.predicate(env, "Present", negative=True), "Or", t.pair(env, n("UndefinedLiteral")))
        context = n("Access", base=n("RunningExecutionContext"), name="LexicalEnvironment",
                    kind=n("Component", hasPostfix=False), form=n("Apo", desc=None))
        tree = t.steps(
            t.guard(test, t.steps(t.assign("env", n("ReferenceExpression", ref=context)))),
            binding_access_tree.environment("env"),
            n("YetStep", expr=n("YetExpression", str=raw, block=None)),
            t.returns(t.op("? GetIdentifierReference", env, t.read("name"), t.read("strict"))))
        sites = []
        seen = scan(tree, sites=sites)
        self.assertEqual(seen.prose, [raw])
        self.assertIn("Strict::is_strict(node)", binding_access_tree.witness(resolve, tree, seen.prose))
        self.assertEqual(sites, [("operation", "GetIdentifierReference", "?", 3)])
        with self.assertRaisesRegex(ValueError, "call 1"):
            compare_calls(resolve, sites)
        compare_calls(resolve, [calls(raw)[0].identity, *sites])
        with self.assertRaisesRegex(ValueError, "strictness"):
            binding_access_tree.witness(resolve, tree, [])
        for old, new in (("Or", "And"), ("UndefinedLiteral", "NullLiteral"), ("LexicalEnvironment", "VariableEnvironment"),
                         ("IsStrict", "ScriptIsStrict"), ("strict", "env")):
            wrong = json.loads(json.dumps(tree).replace(old, new))
            with self.subTest(change=new), self.assertRaises(ValueError):
                binding_access_tree.witness(resolve, wrong, seen.prose)

        access = n("Access", base=t.variable("base"), name="InitializeBinding",
                   kind=n("Component", hasPostfix=False), form=n("Dot"))
        call = n("InvokeMethodExpression", access=access, args=[t.read("V", "ReferencedName"), t.read("W")], tag=n("None"))
        tree = t.steps(
            n("AssertStep", cond=t.pair(t.op("IsUnresolvableReference", t.read("V")), t.FALSE)),
            t.let("base", t.read("V", "Base")), binding_access_tree.environment("base"), t.returns(t.abrupt("?", call)))
        self.assertIn("base.initialize_binding", binding_access_tree.witness(init, tree, []))
        for old, new in (("FalseLiteral", "TrueLiteral"), ("ReferencedName", "Base"),
                         ("InitializeBinding", "GetBindingValue"), ('"check": true', '"check": false')):
            wrong = json.loads(json.dumps(tree).replace(old, new))
            with self.subTest(change=new), self.assertRaises(ValueError):
                binding_access_tree.witness(init, wrong, [])

    def test_binding_access_uses_the_same_reference(self):
        r = self.named["ResolveBinding"]
        init = self.named["InitializeReferencedBinding"]
        obj = self.named["InitializeBinding"]
        self.assertEqual([destination(a) for a in (r, init, obj)], [BINDING_ACCESS, BINDING_ACCESS, BINDINGS])
        self.assertEqual(self.interfaces[r.name].required, 1)
        self.assertEqual(self.interfaces[r.name].inputs, ("String", "Environment|Undefined"))
        flag, = check_rule(r, self.interfaces)[3,][1]
        self.assertEqual((flag[0].name, flag[1]["arguments"][0]["inferred"]), ("IsStrict", "Node"))
        lookup, = check_rule(r, self.interfaces)[4,][1]
        self.assertEqual(lookup[1]["arguments"][0]["refined"], "Environment")
        (method, detail), = check_rule(init, self.interfaces)[4,][1]
        self.assertEqual(method.identity, ("method", "InitializeBinding", "?", 2))
        for arg, ty in ((detail["receiver"], "Environment"), (detail["arguments"][0], "String")):
            self.assertEqual((arg["refined"], arg["evidence"]), (ty, [(1,), (2,), (3,)]))
        self.assertIn("InitializeReferencedBinding step 4 ", source_map.uses(self.index, "InitializeBinding"))
        self.assertIn("InitializeBinding step 1 ", source_map.uses(self.index, "SetMutableBinding"))
        # Other editions change the parameter names and the extent of the effect annotation.
        for rule, a, b in ((r, "_strict_", "_flag_"), (init, "_base_", "_record_"), (obj, "_envRec_", "_record_")):
            renamed = replace(rule, steps=tuple(x.replace(a, b) for x in rule.steps),
                              receiver=rule.receiver.replace(a, b) if rule.receiver else rule.receiver)
            self.assertEqual(emit(renamed), emit(rule))
            check_rule(renamed, self.interfaces)
        first = obj.steps[0].replace("SetMutableBinding(", "SetMutableBinding</emu-meta>(").replace(")</emu-meta>", ")")
        self.assertEqual(emit(replace(obj, steps=(first, obj.steps[1]))), emit(obj))
        for rule, i, before, after in (
            (r, 1, " or ", " and "), (r, 1, "undefined", "null"), (r, 2, "LexicalEnvironment", "VariableEnvironment"),
            (r, 3, "_env_", "_name_"), (r, 4, "being evaluated", "being parsed"), (r, 5, "_strict_", "*true*"),
            (r, 5, "?", "!"), (init, 1, "*false*", "*true*"), (init, 2, "Base", "ThisValue"),
            (init, 3, "_base_", "_V_"), (init, 4, "ReferencedName", "Base"), (init, 4, "_W_", "_V_"),
            (obj, 1, "?", "!"), (obj, 1, "user-code", "other"), (obj, 1, "*false*", "*true*"),
            (obj, 2, "~unused~", "*undefined*"),
        ):
            lines = list(rule.steps)
            self.assertIn(before, lines[i - 1])
            lines[i - 1] = lines[i - 1].replace(before, after)
            wrong = replace(rule, steps=tuple(lines))
            with self.subTest(name=rule.name, step=i, change=after):
                with self.assertRaises(ValueError):
                    emit(wrong)
                with self.assertRaises(ValueError):
                    check_rule(wrong, self.interfaces)

    def test_reference_name_evidence_stays_with_its_base(self):
        from check_calls import Flow, join

        initial = Flow({"_a_": "Reference", "_b_": "Reference"})
        a, b = initial.copy(), initial.copy()
        for flow, record in ((a, "_a_"), (b, "_b_")):
            flow.assign("_base_", record + ".[[Base]]", self.interfaces, (1,), new=True)
        both = join([a, b])
        for flow in (both, a, b):
            flow.assume("_base_ is an Environment Record", True, (2,), self.interfaces)
        for flow, record in ((a, "_a_"), (b, "_b_")):
            name = record + ".[[ReferencedName]]"
            self.assertEqual(flow.fact(name, self.interfaces), ("String", {(1,), (2,)}))
            self.assertEqual(initial.fact(name, self.interfaces), ("Value|PrivateName", set()))
            self.assertEqual(both.fact(name, self.interfaces), initial.fact(name, self.interfaces))
        self.assertEqual(a.fact("_b_.[[ReferencedName]]", self.interfaces), ("Value|PrivateName", set()))
        for target, expression in (("_a_", "_b_"), ("_a_.[[Base]]", "_b_.[[Base]]"), ("_base_", "_b_.[[Base]]")):
            with self.assertRaisesRegex(ValueError, "related bindings"):
                a.copy().assign(target, expression, self.interfaces, (3,), new=False)

    def test_module_binding_contracts(self):
        rules = [r for r in self.rules if r.clause in MODULE_HEADERS]
        self.assertEqual({r.clause for r in rules}, MODULE_HEADERS.keys())
        self.assertEqual(sum(len(r.steps) for r in rules), 15)
        verify({MODULE_BINDINGS: self.generated[MODULE_BINDINGS]})
        for rule in rules:
            self.assertEqual(destination(rule), MODULE_BINDINGS)
            view = explain(rule.name, self.rules, CORRECTIONS, self.generated)
            self.assertIn(rule.clause, view)
            if rule.clause in MODULE_METHODS:
                self.assertIn("for a Module Environment Record", view)
                self.assertEqual(self.interfaces[rule.name].receiver, "ModuleEnvironment")
        get = self.named["ModuleEnvironmentRecord.GetBindingValue"]
        self.assertEqual(self.interfaces["ModuleEnvironmentRecord.GetThisBinding"].result, "Undefined")
        self.assertEqual(self.interfaces["CreateImportBinding"].inputs, ("ModuleEnvironment", "String", "Module", "String"))
        (_, [(site, data)]) = check_rule(get, self.interfaces)[(3, 4)]
        self.assertEqual((site.marker, site.args), ("?", ("_N2_", "*true*")))
        self.assertEqual(data["receiver"], {"text": "_targetEnv_", "inferred": "ModuleEnvironment",
                                            "expected": "Environment", "refine": False})
        self.assertIn(get.name + " step 3.4 ", source_map.uses(self.index, "GetBindingValue"))
        self.assertIn("a Module Environment Record: " + get.name, source_map.uses(self.index, "GetBindingValue"))
        for old, new in (("an ECMAScript language value", "a String"), ("a throw completion", "an unused token")):
            data = json.loads(self.declarations)
            item = data["interfaces"]["GetThisBinding"]
            self.assertIn(old, item["header"])
            item["header"] = item["header"].replace(old, new)
            with self.assertRaises(ValueError):
                contracts.catalog(json.dumps(data), self.rules)

    def test_module_binding_reader_rejects_changed_links_and_states(self):
        rules = {r.clause: r for r in self.rules if r.clause in MODULE_HEADERS}
        for rule in rules.values():
            for i in range(len(rule.steps)):
                cut = replace(rule, steps=rule.steps[:i] + rule.steps[i + 1:])
                with self.subTest(name=rule.name, removed=i + 1), self.assertRaises(ValueError):
                    emit(cut)
        for clause, number, old, new in (
            (MODULE_VALUE, 1, "*true*", "*false*"),
            (MODULE_VALUE, 2, "_envRec_", "_M_"),
            (MODULE_VALUE, 3, "an indirect binding", "a direct binding"),
            (MODULE_VALUE, 4, "_N2_", "_N_"),
            (MODULE_VALUE, 4, "_M_", "_N2_"),
            (MODULE_VALUE, 5, "_M_", "_envRec_"),
            (MODULE_VALUE, 5, "_targetEnv_", "_N2_"),
            (MODULE_VALUE, 6, "~empty~", "*undefined*"),
            (MODULE_VALUE, 7, "Return ?", "Return !"),
            (MODULE_VALUE, 7, "_targetEnv_", "_envRec_"),
            (MODULE_VALUE, 7, "_N2_", "_N_"),
            (MODULE_VALUE, 7, "*true*", "*false*"),
            (MODULE_VALUE, 8, "an uninitialized", "an initialized"),
            (MODULE_VALUE, 9, "_N_", "_N2_"),
            (CREATE_IMPORT, 1, "does not already have", "has"),
            (CREATE_IMPORT, 2, "direct binding", "indirect binding"),
            (CREATE_IMPORT, 2, "_N2_", "_N_"),
            (CREATE_IMPORT, 3, "immutable", "mutable"),
            (CREATE_IMPORT, 3, "_N2_", "_N_"),
            (CREATE_IMPORT, 3, "is initialized", "is uninitialized"),
        ):
            r = rules[clause]
            lines = list(r.steps)
            self.assertIn(old, lines[number - 1])
            lines[number - 1] = lines[number - 1].replace(old, new)
            wrong = replace(r, steps=tuple(lines))
            with self.subTest(name=r.name, step=number, replacement=new):
                with self.assertRaises(ValueError):
                    emit(wrong)
                with self.assertRaises(ValueError):
                    check_rule(wrong, self.interfaces)
        marker = f'id="{CREATE_IMPORT}" type="abstract operation"'
        self.assertIn(marker, SNAPSHOT)
        with self.assertRaisesRegex(ValueError, "expected CreateImportBinding abstract operation"):
            read_algorithms(SNAPSHOT.replace(marker, f'id="{CREATE_IMPORT}" type="concrete method"'))
        changed = SNAPSHOT.replace("a Module Environment Record _envRec_", "a Function Environment Record _envRec_", 1)
        with self.assertRaisesRegex(ValueError, "expected a Module Environment Record receiver"):
            read_algorithms(changed)

    def test_module_binding_editions(self):
        text = "\n".join(clauses(SNAPSHOT, MODULE_HEADERS).values())
        call = "_targetEnv_.GetBindingValue"
        args = "(_N2_, *true*)"
        start, end = '<emu-meta effects="user-code">', '</emu-meta>'
        current = start + call + args + end
        self.assertEqual(text.count(current), 1)
        for replacement in (start + call + end + args, call + args):
            page = text.replace(current, replacement)
            for old in ("envRec", "N", "S", "M", "N2", "targetEnv"):
                page = page.replace(f"_{old}_", f"_{old}3_")
            rules = read_algorithms(page, headers=MODULE_HEADERS, productions={})
            self.assertEqual(generate(rules, ())[MODULE_BINDINGS], self.generated[MODULE_BINDINGS])
            for rule in rules:
                check_rule(rule, self.interfaces)
        for index, translated in ((5, "Answer(Err(TypeError))"), (7, "None => Err(TypeError)")):
            rule = self.named["ModuleEnvironmentRecord.GetBindingValue"]
            lines = list(rule.steps)
            lines[index] = lines[index].replace("ReferenceError", "TypeError")
            self.assertIn(translated, module_model.emit(replace(rule, steps=tuple(lines))))

    def test_module_method_annotation_keeps_arguments_and_span(self):
        meta = '<emu-meta effects="user-code">'
        call, args = "_targetEnv_.GetBindingValue", "(_N2_, *true*)"
        for fragment in (meta + call + "</emu-meta>" + args, meta + call + args + "</emu-meta>", call + args):
            line = "  1. Return ? " + fragment + "."
            site, = calls(line)
            self.assertEqual(site.identity, ("method", "GetBindingValue", "?", 2))
            self.assertEqual((site.base, site.args), ("_targetEnv_", ("_N2_", "*true*")))
            self.assertEqual(line[site.start:site.end], (fragment.removeprefix(meta)).removesuffix("</emu-meta>"))
        for changed in (call + "</emu-meta>" + args, meta + call + "</emu-meta>" + args + "</emu-meta>",
                        meta + "GetBindingValue</emu-meta>" + args):
            with self.subTest(changed=changed), self.assertRaises(ValueError):
                calls("  1. Return ? " + changed + ".")

    def test_module_environment_tree(self):
        tree = module_tree
        get = self.named["ModuleEnvironmentRecord.GetBindingValue"]
        body = tree.lookup()
        branch = body["BlockStep"]["block"]["StepBlock"]["steps"][2]["SubStep"]["step"]["IfStep"]
        inner = branch["thenStep"]["BlockStep"]["block"]["StepBlock"]["steps"]
        error = inner[2]["SubStep"]["step"]["IfStep"]["thenStep"]["ThrowStep"]
        error["name"] = "ReferenceError"
        structured = []
        checked = scan(body, sites=structured)
        compare_calls(get, structured)
        audit(get, checked, {})
        self.assertEqual(checked.prose, tree.READ)
        self.assertIn("Answer(Err(ReferenceError))", tree.witness(get, body, checked.prose))
        error["name"] = "TypeError"
        self.assertIn("Answer(Err(TypeError))", tree.witness(get, body, checked.prose))
        for rule, obj, prose, edits in (
            (get, body, tree.READ, (
                ("HasBindingCondition", "IsAreCondition"), ("TrueLiteral", "FalseLiteral"),
                ("an indirect binding", "a direct binding"), ('"name": "Environment"', '"name": "Namespace"'),
                ('"name": "empty"', '"name": "unused"'), ("TypeError", "SyntaxError"),
                ('"name": "targetEnv"', '"name": "envRec"'), ('"check": true', '"check": false'),
                ('"name": "N2"', '"name": "N"'), ('"name": "GetBindingValue"', '"name": "SetMutableBinding"'),
                ("AfterCall", "None"), ("an uninitialized binding", "an initialized binding"),
            )),
            (self.named["CreateImportBinding"], tree.create(), tree.CREATE, (
                ('"negation": true', '"negation": false'), ("a direct binding", "an indirect binding"),
                ("_M_ and _N2_", "_M_ and _N_"), ("immutable", "mutable"), ("unused", "empty"),
            )),
        ):
            raw = json.dumps(obj)
            tree.witness(rule, obj, prose)
            with self.assertRaises(ValueError):
                tree.witness(rule, obj, prose[1:])
            for old, wrong in edits:
                self.assertIn(old, raw)
                with self.subTest(edit=old), self.assertRaises(ValueError):
                    tree.witness(rule, json.loads(raw.replace(old, wrong)), prose)

    def test_local_binding_contracts_and_call_sites(self):
        rules = [r for r in self.rules if r.clause in DECLARATIVE_HEADERS]
        self.assertEqual({r.clause for r in rules}, DECLARATIVE_HEADERS.keys())
        self.assertEqual(sum(len(r.steps) for r in rules), 39)
        verify({DECLARATIVE: self.generated[DECLARATIVE]})
        for rule in rules:
            self.assertEqual(destination(rule), DECLARATIVE)
            view = explain(rule.name, self.rules, CORRECTIONS, self.generated)
            self.assertIn(rule.clause, view)
            if rule.clause in DECLARATIVE_METHODS:
                self.assertIn("for a Declarative Environment Record", view)
                self.assertEqual(self.interfaces[rule.name].receiver, "DeclarativeEnvironment")
        owner = "DeclarativeEnvironmentRecord."
        self.assertEqual(self.interfaces[owner + "WithBaseObject"].result, "Undefined")
        self.assertEqual(self.interfaces["WithBaseObject"].result, "Object|Undefined")
        self.assertEqual(self.interfaces["NewDeclarativeEnvironment"].inputs, ("Environment|Null",))
        for method, step, evidence in (("CreateMutableBinding", "1.2", "1, 1.1"), ("InitializeBinding", "1.3", "1, 1.1, 1.2")):
            uses = source_map.uses(self.index, method)
            self.assertIn(owner + "SetMutableBinding step " + step + " ", uses)
            self.assertIn("DeclarativeEnvironment::recreated by " + evidence + "\n", uses)
            self.assertIn("a Declarative Environment Record: " + owner + method, uses)
        self.assertIn("an Object Environment Record: HasBinding", source_map.uses(self.index, "HasBinding"))
        for name, before, after in (("CreateMutableBinding", "a Boolean", "a String"),
                                    ("WithBaseObject", "an Object or *undefined*", "an Object"),
                                    ("HasThisBinding", "a Boolean", "either a normal completion containing a Boolean or a throw completion")):
            data = json.loads(self.declarations)
            item = data["interfaces"][name]
            item["header"] = item["header"].replace(before, after)
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "incompatible .*method declaration"):
                contracts.catalog(json.dumps(data), self.rules)

    def test_local_binding_steps_and_receiver(self):
        rules = {r.header.partition(" (")[0]: r for r in self.rules if r.clause in DECLARATIVE_HEADERS}
        for name, position, old, wrong in (
            ("HasBinding", 1, "has a binding", "has an initialized binding"),
            ("CreateMutableBinding", 1, "does not already have", "has"),
            ("CreateImmutableBinding", 2, "uninitialized", "initialized"),
            ("InitializeBinding", 1, "uninitialized", "immutable"),
            ("InitializeBinding", 2, "_V_", "_N_"),
            ("GetBindingValue", 2, "_envRec_", "_outer_"),
            ("SetMutableBinding", 2, "_S_", "_D_"),
            ("SetMutableBinding", 3, "_envRec_", "_other_"),
            ("SetMutableBinding", 4, "Perform !", "Perform ?"),
            ("SetMutableBinding", 4, "_V_", "_N_"),
            ("SetMutableBinding", 6, "strict binding", "mutable binding"),
            ("SetMutableBinding", 7, "not yet been", "been"),
            ("SetMutableBinding", 10, "  1.", "1."),
            ("SetMutableBinding", 13, "_S_", "_V_"),
            ("DeleteBinding", 3, "_N_", "_S_"),
            ("HasSuperBinding", 1, "*false*", "*true*"),
            ("WithBaseObject", 1, "*undefined*", "*null*"),
            ("NewDeclarativeEnvironment", 1, "no bindings", "the outer bindings"),
            ("NewDeclarativeEnvironment", 2, "_E_", "_env_"),
        ):
            r = rules[name]
            steps = list(r.steps)
            self.assertIn(old, steps[position - 1])
            steps[position - 1] = steps[position - 1].replace(old, wrong)
            bad = replace(r, steps=tuple(steps))
            with self.subTest(name=name, position=position, old=old):
                with self.assertRaisesRegex(ValueError, r.clause):
                    emit(bad)
                with self.assertRaises(ValueError):
                    check_rule(bad, self.interfaces)
        for r in rules.values():
            for i in range(len(r.steps)):
                with self.subTest(name=r.name, removed=i + 1), self.assertRaises(ValueError):
                    emit(replace(r, steps=(*r.steps[:i], *r.steps[i + 1:])))
        for old in ("a Declarative Environment Record _envRec_", "_envRec_.CreateMutableBinding(_N_, *true*)"):
            self.assertIn(old, SNAPSHOT)
        altered = SNAPSHOT.replace("a Declarative Environment Record _envRec_", "a Function Environment Record _envRec_", 1)
        with self.assertRaisesRegex(ValueError, "expected a Declarative Environment Record receiver"):
            read_algorithms(altered)

    def test_local_binding_editions_and_choices(self):
        renamed = SNAPSHOT.replace("_envRec_", "_record_").replace("_N_", "_name_")
        methods = read_algorithms(renamed, headers=DECLARATIVE_HEADERS, productions={})
        self.assertEqual(generate(methods, ())[DECLARATIVE], self.generated[DECLARATIVE])
        write = self.named["DeclarativeEnvironmentRecord.SetMutableBinding"]
        for i, before, after, expected in (
            (3, "*true*", "*false*", "create_mutable_binding(name, false"),
            (6, "*true*", "*false*", "if cell.mode.strict() { false }"),
            (8, "ReferenceError", "TypeError", "None => Err(TypeError)"),
            (13, "TypeError", "ReferenceError", "if checked { Err(ReferenceError)"),
        ):
            steps = list(write.steps)
            steps[i - 1] = steps[i - 1].replace(before, after)
            with self.subTest(step=i):
                self.assertNotIn(expected, emit(write)[0])
                self.assertIn(expected, emit(replace(write, steps=tuple(steps)))[0])
        new = self.named["NewDeclarativeEnvironment"]
        extra = "1. Set _env_.[[DisposableResourceStack]] to a new empty List."
        new = replace(new, steps=(*new.steps[:2], extra, new.steps[2]))
        self.assertIn("candidate_declarative_stack_agrees", declarative.compare_stack(new))
        with self.assertRaises(ValueError):
            emit(new)
        with self.assertRaises(ValueError):
            declarative.compare_stack(replace(new, steps=tuple(s.replace("_env_", "_E_") for s in new.steps)))

    def test_local_binding_esmeta_identity_and_calls(self):
        name = "DeclarativeEnvironmentRecord.HasThisBinding"
        rule = self.named[name]

        def candidate(receiver, method):
            head = {"concMethodName": method, "receiver": {"Param": {"ty": receiver}}}
            return method, {"head": {"ConcreteMethodHead": head}}

        good = candidate("a Declarative Environment Record", "HasThisBinding")
        wrong = [candidate("a Function Environment Record", "HasThisBinding"),
                 candidate("a Declarative Environment Record", "HasSuperBinding")]
        self.assertEqual(receiver_tree.matches(rule, wrong + [good]), [good])
        env = declarative_tree.var("envRec")
        args = [declarative_tree.ref(declarative_tree.var("N")), {"TrueLiteral": {}}]
        site = {"access": {"Access": {"name": "CreateMutableBinding", "base": env, "form": {"Dot": {}},
                                      "kind": {"Component": {"hasPostfix": False}}}}, "args": args, "tag": {"None": {}}}

        def call(data, check=False):
            test = {"expr": {"InvokeMethodExpression": data}, "check": check}
            return {"PerformStep": {"expr": {"ReturnIfAbruptExpression": test}}}

        self.assertEqual(declarative_tree.normal(call(site), env, "CreateMutableBinding"), tuple(args))
        for node in (call(site, True), call(dict(site, args=args[:1])), call(dict(site, tag={"Host": {}}))):
            with self.assertRaises(ValueError):
                declarative_tree.normal(node, env, "CreateMutableBinding")
        with self.assertRaises(ValueError):
            declarative_tree.normal(call(site), declarative_tree.var("outer"), "CreateMutableBinding")
        new = self.named["DeclarativeEnvironmentRecord.GetBindingValue"]
        tree = declarative_tree.Tree(new, {"YetStep": {}}, [])
        expected = new.steps[1][3:]
        fragment = {"str": expected, "block": None}
        tree.unparsed({"YetStep": {"expr": {"YetExpression": fragment}}}, 2)
        for bad in (dict(fragment, block={}), dict(fragment, str=expected.replace("uninitialized", "initialized"))):
            with self.assertRaises(ValueError):
                tree.unparsed({"YetStep": {"expr": {"YetExpression": bad}}}, 2)

    def test_descriptors_check_default_sources_target_and_current(self):
        verify({p: self.generated[p] for p in (DESCRIPTOR_SOURCE, DEFINE_SOURCE)})
        rules = {r.clause: r for r in self.rules if r.clause in DESCRIPTORS}
        self.assertEqual(set(rules), DESCRIPTORS.keys())
        for k, before, after in (
            (DESC_ACCESS, "[[Set]]", "[[Get]]"),
            (DESC_ACCESS, "[[Get]]", "[[Getter]]"),
            (DESC_DATA, "[[Value]]", "[[Enumerable]]"),
            (DESC_GENERIC, "IsAccessorDescriptor", "IsDataDescriptor"),
            (DESC_COMPLETE, "_like_.[[Get]]", "_like_.[[Set]]"),
            (DESC_COMPLETE, "_like_.[[Writable]]", "_Desc_.[[Writable]]"),
            (DESC_COMPLETE, " or IsDataDescriptor", " and IsDataDescriptor"),
            (DESC_COMPLETE, "does not have", "has"),
            (DESC_COMPLETE, "~unused~", "*undefined*"),
            (COMPATIBLE_DESC, '*""*', '*"x"*'),
            (COMPATIBLE_DESC, "_Desc_, _Current_", "_Current_, _Desc_"),
            (DEFINE_ORDINARY, 'effects="user-code"', 'effects="none"'),
            (DEFINE_ORDINARY, "? IsExtensible", "! IsExtensible"),
            (DEFINE_ORDINARY, "_O_.[[GetOwnProperty]]", "_current_.[[GetOwnProperty]]"),
            (DEFINE_ORDINARY, "_extensible_, _Desc_", "_current_, _Desc_"),
            (VALIDATE_DESC, "is a property key", "is a String"),
            (VALIDATE_DESC, "is a fully populated", "is a generic"),
            (VALIDATE_DESC, "If _O_ is *undefined*", "If _P_ is *undefined*"),
            (VALIDATE_DESC, "If _O_ is not *undefined*", "If _O_ is *undefined*"),
            (VALIDATE_DESC, "is not IsAccessorDescriptor(_current_)", "is IsAccessorDescriptor(_current_)"),
            (VALIDATE_DESC, "_current_.[[Get]]", "_current_.[[Set]]"),
            (VALIDATE_DESC, "SameValue(_Desc_.[[Value]]", "SameValueZero(_Desc_.[[Value]]"),
            (VALIDATE_DESC, "is *false* and", "is *true* and"),
            (VALIDATE_DESC, "property named _P_", "property named _F_"),
            (VALIDATE_DESC, "else let _configurable_", "else let _enumerable_"),
            (VALIDATE_DESC, "_configurable_ and _enumerable_", "_enumerable_ and _configurable_"),
            (VALIDATE_DESC, "the attribute named _F_", "the attribute named _P_"),
            (VALIDATE_DESC, "of _Desc_'s _F_ field", "of _current_'s _F_ field"),
            (VALIDATE_DESC, "#table-object-property-attributes", "#other"),
        ):
            rule = rules[k]
            changed = replace(rule, steps=tuple(s.replace(before, after) for s in rule.steps))
            with self.subTest(key=k, before=before):
                self.assertNotEqual(rule.steps, changed.steps)
                with self.assertRaises(ValueError):
                    emit(changed)
                with self.assertRaises(ValueError):
                    check_rule(changed, self.interfaces)

    def test_descriptor_predicates_guards_and_defaults_drive_code(self):
        rules = {r.clause: r for r in self.rules if r.clause in DESCRIPTORS}
        for k, before, after, needle in (
            (DESC_ACCESS, "[[Set]] field, return *true*", "[[Set]] field, return *false*", "setter().is_some() { false }"),
            (DESC_COMPLETE, "[[Writable]]: *false*", "[[Writable]]: *true*", "writable().unwrap_or(true)"),
            (DESC_COMPLETE, "or IsDataDescriptor(_Desc_) is *true*", "or IsDataDescriptor(_Desc_) is *false*",
             "|| ! d.is_data()"),
            (VALIDATE_DESC, "any fields, return *true*", "any fields, return *false*", "configurable.is_some() {\n        Some(false)"),
            (VALIDATE_DESC, "_Desc_.[[Writable]] is *true*", "_Desc_.[[Writable]] is *false*", "writable().is_some() && ! d.writable().unwrap_or(false)"),
            (VALIDATE_DESC, "_Desc_.[[Configurable]] is *true*", "_Desc_.[[Configurable]] is *false*", "configurable.is_some() && ! d.configurable.unwrap_or(false)"),
        ):
            rule = rules[k]
            changed = replace(rule, steps=tuple(s.replace(before, after) for s in rule.steps))
            with self.subTest(key=k, before=before):
                self.assertNotIn(needle, emit(rule)[0])
                self.assertIn(needle, emit(changed)[0])

    def test_property_key_loops_are_bound_in_order(self):
        rules = {r.clause: r for r in self.rules if r.clause in KEY_HEADERS}
        self.assertEqual(set(rules), KEY_HEADERS.keys())
        for clause, old, new in (
            (LIST_KEYS, "(_O_)", "(_keys_)"),
            (LIST_KEYS, "Return Ordinary", "Return ? Ordinary"),
            (SORT_KEYS, "_keys_ be", "_O_ be"),
            (SORT_KEYS, "of _O_", "of _P_"),
            (SORT_KEYS, "own property key _P_", "own property key _keys_"),
            (SORT_KEYS, "is an array index", "is an integer index"),
            (SORT_KEYS, "is not an array index", "is an array index"),
            (SORT_KEYS, "and _P_ is not", "or _P_ is not"),
            (SORT_KEYS, "is a Symbol", "is a String"),
            (SORT_KEYS, "ascending numeric", "descending numeric"),
            (SORT_KEYS, "chronological order of property creation", "numeric index order"),
            (SORT_KEYS, "Append _P_", "Append _keys_"),
            (SORT_KEYS, "to _keys_", "to _O_"),
            (SORT_KEYS, "Return _keys_", "Return _P_"),
        ):
            r = rules[clause]
            edit = replace(r, steps=tuple(step.replace(old, new) for step in r.steps))
            with self.subTest(clause=clause, old=old):
                self.assertNotEqual(r.steps, edit.steps)
                with self.assertRaises(ValueError):
                    emit(edit)
                with self.assertRaises(ValueError):
                    check_rule(edit, self.interfaces)
        rule = rules[SORT_KEYS]
        steps = rule.steps
        renamed = replace(rule, steps=tuple(s.replace("_P_", "_name_") for s in steps))
        self.assertEqual(emit(renamed), emit(rule))
        duplicate = replace(rule, steps=steps[:3] + steps[1:3] + steps[5:])
        with self.assertRaises(ValueError):
            emit(duplicate)
        swapped = replace(rule, steps=steps[:3] + steps[5:7] + steps[3:5] + steps[7:])
        code = emit(swapped)[0]
        self.assertLess(code.index("keys.filter(PropertyKey::symbol)"), code.index("keys.filter(PropertyKey::other_name)"))

    def test_index_boundaries_come_from_the_object_type_paragraphs(self):
        text = key_schema.definitions(SNAPSHOT)
        self.assertEqual(key_schema.read(text), key_schema.Bounds(53, 32))
        for old, new in (
            ("either a String or a Symbol", "a String"),
            ("String.</p>", "Symbol.</p>"),
            ("*+0*", "*-0*"),
            ("CanonicalNumericIndexString", "ToNumber"),
            ("inclusive", "exclusive"),
            ("53</sup>", "54</sup>"),
            ("32</sup>", "31</sup>"),
            ("</sup> - 2", "</sup> - 1"),
            ("index _n_", "index _m_"),
        ):
            with self.subTest(change=new):
                self.assertIn(old, text)
                with self.assertRaises(ValueError):
                    key_schema.read(text.replace(old, new))
        with self.assertRaises(ValueError):
            key_schema.read(text + "\n" + text)

    def test_define_properties_finishes_the_key_pass_before_writing(self):
        rules = {r.clause: r for r in self.rules if r.clause in BATCH_ENTRY}
        self.assertEqual(set(rules), BATCH_ENTRY.keys())
        for k, old, new in (
            (OBJECT_CREATE, " and _O_ is not *null*", ""),
            (OBJECT_CREATE, "OrdinaryObjectCreate(_O_)", "OrdinaryObjectCreate(_Properties_)"),
            (OBJECT_CREATE, "is not *undefined*", "is *undefined*"),
            (OBJECT_CREATE, "Return ? ObjectDefineProperties", "Return ! ObjectDefineProperties"),
            (OBJECT_CREATE, "Return _obj_", "Return _O_"),
            (DEFINE_PROPERTIES, "If _O_", "If _Properties_"),
            (DEFINE_PROPERTIES, "(_O_, _Properties_)", "(_Properties_, _O_)"),
            (COLLECT_DESCRIPTORS, "ToObject(_Properties_)", "ToObject(_O_)"),
            (COLLECT_DESCRIPTORS, "effects=\"user-code\"", "effects=\"other\""),
            (COLLECT_DESCRIPTORS, "_props_.[[OwnPropertyKeys]]", "_O_.[[OwnPropertyKeys]]"),
            (COLLECT_DESCRIPTORS, "[[OwnPropertyKeys]]()", "[[OwnPropertyKeys]](_O_)"),
            (COLLECT_DESCRIPTORS, "_nextKey_ of _keys_", "_props_ of _keys_"),
            (COLLECT_DESCRIPTORS, "_nextKey_ of _keys_", "_nextKey_ of _descriptors_"),
            (COLLECT_DESCRIPTORS, "[[GetOwnProperty]](_nextKey_)", "[[GetOwnProperty]](_O_)"),
            (COLLECT_DESCRIPTORS, "is not *undefined* and", "is *undefined* or"),
            (COLLECT_DESCRIPTORS, "_propDesc_.[[Enumerable]]", "_propDesc_.[[Configurable]]"),
            (COLLECT_DESCRIPTORS, "? Get(_props_,", "? Get(_O_,"),
            (COLLECT_DESCRIPTORS, "? ToPropertyDescriptor", "! ToPropertyDescriptor"),
            (COLLECT_DESCRIPTORS, "[[Key]]: _nextKey_", "[[Key]]: _props_"),
            (COLLECT_DESCRIPTORS, "[[Descriptor]]: _desc_", "[[Descriptor]]: _propDesc_"),
            (COLLECT_DESCRIPTORS, "to _descriptors_", "to _keys_"),
            (COLLECT_DESCRIPTORS, "of _descriptors_", "of _keys_"),
            (COLLECT_DESCRIPTORS, "DefinePropertyOrThrow(_O_", "DefinePropertyOrThrow(_props_"),
            (COLLECT_DESCRIPTORS, "_property_.[[Descriptor]]", "_property_.[[Key]]"),
            (GET_DESCRIPTORS, "ToObject(_O_)", "ToObject(_obj_)"),
            (GET_DESCRIPTORS, "_obj_.[[OwnPropertyKeys]]", "_O_.[[OwnPropertyKeys]]"),
            (GET_DESCRIPTORS, "%Object.prototype%", "*null*"),
            (GET_DESCRIPTORS, "_key_ of _ownKeys_", "_key_ of _descriptors_"),
            (GET_DESCRIPTORS, "_obj_.[[GetOwnProperty]]", "_descriptors_.[[GetOwnProperty]]"),
            (GET_DESCRIPTORS, "effects=\"user-code\"", "effects=\"other\""),
            (GET_DESCRIPTORS, "FromPropertyDescriptor(_desc_)", "FromPropertyDescriptor(_key_)"),
            (GET_DESCRIPTORS, "If _descriptor_", "If _desc_"),
            (GET_DESCRIPTORS, "! CreateDataPropertyOrThrow", "? CreateDataPropertyOrThrow"),
            (GET_DESCRIPTORS, "(_descriptors_, _key_", "(_obj_, _key_"),
            (GET_DESCRIPTORS, "_key_, _descriptor_)", "_key_, _desc_)"),
            (GET_DESCRIPTORS, "Return _descriptors_", "Return _obj_"),
            (COLLECT_DESCRIPTORS, "Return _O_", "Return _props_"),
        ):
            r = rules[k]
            edit = replace(r, steps=tuple(step.replace(old, new) for step in r.steps))
            with self.subTest(clause=k, old=old):
                self.assertNotEqual(r.steps, edit.steps)
                with self.assertRaises(ValueError):
                    emit(edit)
                with self.assertRaises(ValueError):
                    check_rule(edit, self.interfaces)
        rule = rules[GET_DESCRIPTORS]
        renamed = replace(rule, steps=tuple(s.replace("_key_", "_k_").replace("_descriptor_", "_val_")
                                            for s in rule.steps))
        check_rule(renamed, self.interfaces)
        self.assertEqual(emit(renamed), emit(rule))
        inverted = replace(rule, steps=tuple(s.replace("is not *undefined*", "is *undefined*") for s in rule.steps))
        self.assertIn("Undefined => factory.ordinary.create_or_throw", emit(inverted)[0])
        with self.assertRaises(ValueError):
            emit(replace(rule, steps=rule.steps[:1] + rule.steps[2:3] + rule.steps[1:2] + rule.steps[3:]))
        rule = rules[COLLECT_DESCRIPTORS]
        renamed = replace(rule, steps=tuple(s.replace("_nextKey_", "_next_") for s in rule.steps))
        updated = replace(rule, steps=("1. Set _Properties_ to ? ToObject(_Properties_).",
                                       *(s.replace("_props_", "_Properties_") for s in rule.steps[1:])))
        for same in (renamed, updated):
            check_rule(same, self.interfaces)
            self.assertEqual(emit(same), emit(rule))
        inverted = replace(rule, steps=tuple(s.replace("*true*", "*false*") for s in rule.steps))
        self.assertIn("p.enumerable() == false", emit(inverted)[0])
        for steps in (rule.steps[:3] + rule.steps[9:11] + rule.steps[3:9] + rule.steps[11:],
                      rule.steps[:6] + rule.steps[7:8] + rule.steps[6:7] + rule.steps[8:]):
            with self.assertRaises(ValueError):
                emit(replace(rule, steps=steps))

    def test_own_tests_trace_the_receiver_conversion_and_own_method(self):
        rules = {r.clause: r for r in self.rules if r.clause in OWN_TESTS}
        self.assertEqual(set(rules), OWN_TESTS.keys())
        for clause, old, wrong in (
            (HAS_OWN, "[[GetOwnProperty]]", "[[Get]]"),
            (HAS_OWN, 'effects="user-code"', 'effects="none"'),
            (HAS_OWN, "_desc_ is *undefined*", "_P_ is *undefined*"),
            (HAS_OWN, "*true*", "*false*"),
            (OBJECT_HAS_OWN, "ToObject(_O_)", "ToObject(_P_)"),
            (OBJECT_HAS_OWN, "? HasOwnProperty", "! HasOwnProperty"),
            (OBJECT_HAS_OWN, "_obj_, _key_", "_key_, _obj_"),
            (PROTO_HAS_OWN, "step-hasownproperty-toobject", "step-hasownproperty-topropertykey"),
            (PROTO_HAS_OWN, "*this* value", "_V_"),
            (PROTO_HAS_OWN, "? ToPropertyKey", "! ToPropertyKey"),
            (PROTO_HAS_OWN, "(_O_, _P_)", "(_O_, _V_)"),
            (IS_ENUMERABLE, "_O_.[[GetOwnProperty]]", "_V_.[[GetOwnProperty]]"),
            (IS_ENUMERABLE, "[[GetOwnProperty]](_P_)", "[[GetOwnProperty]](_V_)"),
            (IS_ENUMERABLE, "return *false*", "return *true*"),
            (IS_ENUMERABLE, "_desc_.[[Enumerable]]", "_O_.[[Enumerable]]"),
            (IS_ENUMERABLE, "[[Enumerable]]", "[[Configurable]]"),
        ):
            rule = rules[clause]
            edited = replace(rule, steps=tuple(s.replace(old, wrong) for s in rule.steps))
            with self.subTest(clause=clause, change=old):
                self.assertNotEqual(edited.steps, rule.steps)
                with self.assertRaises(ValueError):
                    emit(edited)
                with self.assertRaises(ValueError):
                    check_rule(edited, self.interfaces)

        for clause in (OBJECT_HAS_OWN, PROTO_HAS_OWN, IS_ENUMERABLE):
            rule = rules[clause]
            moved = replace(rule, steps=rule.steps[1::-1] + rule.steps[2:])
            with self.subTest(reorder=clause):
                for version, box_first in ((rule, clause == OBJECT_HAS_OWN), (moved, clause != OBJECT_HAS_OWN)):
                    check_rule(version, self.interfaces)
                    code = emit(version)[0]
                    self.assertEqual(code.index("vm.ops.to_object") < code.index("vm.to_property_key"), box_first)
        rule = rules[IS_ENUMERABLE]
        renamed = replace(rule, steps=tuple(s.replace("_desc_", "_cell_").replace("_O_", "_obj_") for s in rule.steps))
        check_rule(renamed, self.interfaces)
        self.assertEqual(emit(rule), emit(renamed))

    def test_descriptor_creation_and_lookup_preserve_order_and_effects(self):
        rules = {r.clause: r for r in self.rules if r.clause in LOOKUP_ENTRY}
        self.assertEqual(set(rules), LOOKUP_ENTRY.keys())
        for k, old, new in (
            (FROM_DESCRIPTOR, "return *undefined*", "return *null*"),
            (FROM_DESCRIPTOR, "%Object.prototype%", "%Array.prototype%"),
            (FROM_DESCRIPTOR, "no own properties", "no enumerable own properties"),
            (FROM_DESCRIPTOR, "an [[Enumerable]]", "a [[Enumerable]]"),
            (FROM_DESCRIPTOR, "has a [[Get]]", "has a [[Set]]"),
            (FROM_DESCRIPTOR, '*"value"*', '*"writable"*'),
            (FROM_DESCRIPTOR, "! CreateDataPropertyOrThrow", "? CreateDataPropertyOrThrow"),
            (FROM_DESCRIPTOR, "_Desc_.[[Configurable]]", "_Desc_.[[Enumerable]]"),
            (FROM_DESCRIPTOR, "Return _obj_", "Return _Desc_"),
            (LOOKUP_REFLECT, "ToPropertyKey(_propertyKey_)", "ToPropertyKey(_target_)"),
            (LOOKUP_REFLECT, "_target_.[[GetOwnProperty]]", "_key_.[[GetOwnProperty]]"),
            (LOOKUP_REFLECT, 'effects="user-code"', 'effects="other"'),
            (LOOKUP_REFLECT, "[[GetOwnProperty]](_key_)", "[[GetOwnProperty]](_propertyKey_)"),
            (LOOKUP_OBJECT, "? ToObject", "! ToObject"),
            (LOOKUP_OBJECT, "ToPropertyKey(_P_)", "ToPropertyKey(_O_)"),
            (LOOKUP_OBJECT, "? <emu-meta", "! <emu-meta"),
            (LOOKUP_OBJECT, "FromPropertyDescriptor(_desc_)", "FromPropertyDescriptor(_obj_)"),
        ):
            original = rules[k]
            edited = replace(original, steps=tuple(s.replace(old, new) for s in original.steps))
            with self.subTest(clause=k, old=old):
                self.assertNotEqual(original.steps, edited.steps)
                with self.assertRaises(ValueError):
                    emit(edited)
                with self.assertRaises(ValueError):
                    check_rule(edited, self.interfaces)
        rule = rules[FROM_DESCRIPTOR]
        renamed = replace(rule, steps=tuple(s.replace("_obj_", "_fresh_") for s in rule.steps))
        check_rule(renamed, self.interfaces)
        self.assertEqual(emit(rule), emit(renamed))
        moved = replace(rule, steps=rule.steps[:3] + rule.steps[5:7] + rule.steps[3:5] + rule.steps[7:])
        check_rule(moved, self.interfaces)
        self.assertIn("ValueKey, WritableKey", emit(rule)[0])
        self.assertIn("WritableKey, ValueKey", emit(moved)[0])
        reflect = rules[LOOKUP_REFLECT]
        changed = replace(reflect, steps=tuple(s.replace("*TypeError*", "*RangeError*") for s in reflect.steps))
        self.assertIn("vm.ops.error(RangeError)", emit(changed)[0])

    def test_hidden_property_tracks_the_assertion_order_and_data_flags(self):
        rule = self.named["CreateNonEnumerableDataPropertyOrThrow"]
        checked = check_rule(rule, self.interfaces)
        (site, call), = [pair for _, pairs in checked.values() for pair in pairs]
        self.assertEqual((site.name, site.marker), ("DefinePropertyOrThrow", "!"))
        self.assertEqual([a["inferred"] for a in call["arguments"]], ["Object", "Key", "Descriptor"])
        self.assertEqual(call["normal_from"], [(1,)])
        self.assertIn("Hidden::ordinary", call["normal"])
        renamed = replace(rule, steps=tuple(s.replace("_newDesc_", "_descriptor_") for s in rule.steps))
        self.assertEqual(emit(renamed), emit(rule))
        for old, new in (("ordinary, extensible", "ordinary"), ("no non-configurable", "some non-configurable"),
                         ("[[Writable]]", "[[Enumerable]]"), ("_P_, _newDesc_", "_O_, _newDesc_"),
                         ("! DefinePropertyOrThrow", "? DefinePropertyOrThrow"), ("_newDesc_", "_P_"),
                         ("Return ~unused~", "Return *undefined*")):
            steps = tuple(s.replace(old, new) for s in rule.steps)
            self.assertNotEqual(steps, rule.steps)
            with self.subTest(old=old), self.assertRaises(ValueError):
                emit(replace(rule, steps=steps))
        for old, new, expected in (("Writable", "false", "false, false, true"),
                                   ("Enumerable", "true", "true, true, true"),
                                   ("Configurable", "false", "true, false, false")):
            prev = "false" if new == "true" else "true"
            steps = tuple(s.replace(f"[[{old}]]: *{prev}*", f"[[{old}]]: *{new}*") for s in rule.steps)
            self.assertIn(f"DataProperty(v, {expected})", emit(replace(rule, steps=steps))[0])

    def test_hidden_property_tree_checks_exact_prose_and_named_fields(self):
        r, t = self.named["CreateNonEnumerableDataPropertyOrThrow"], tree_patterns
        claim = "_O_ is an ordinary, extensible object with no non-configurable properties"
        cond = t.node("ExpressionCondition", expr=t.node("YetExpression", str=claim, block=None))
        fields = [[t.field("Value"), t.read("V")], [t.field("Writable"), t.TRUE],
                  [t.field("Enumerable"), t.FALSE], [t.field("Configurable"), t.TRUE]]
        body = t.steps(
            t.node("AssertStep", cond=cond),
            t.let("d", t.node("RecordExpression", tname="PropertyDescriptor", fields=fields,
                              form=t.node("SyntaxLiteral", prefix="the"))),
            t.node("PerformStep", expr=t.op("! DefinePropertyOrThrow", t.read("O"), t.read("P"), t.read("d"))),
            t.returns(t.node("EnumLiteral", name="unused")),
        )
        audit(r, scan(body), {})
        self.assertIn("Some(false), Some(true)", write_tree.witness(r, body, [claim]))
        with self.assertRaises(ValueError):
            write_tree.witness(r, body, [])
        raw = json.dumps(body)
        for a, b in (("ordinary", "exotic"), ('"d"', '"P"'), ("Writable", "Configurable"),
                     ('"check": false', '"check": true'), ('"V"', '"O"'), ("unused", "empty")):
            self.assertIn(a, raw)
            with self.subTest(before=a), self.assertRaises(ValueError):
                write_tree.witness(r, json.loads(raw.replace(a, b, 1)), [claim])
        edited = json.loads(raw.replace("FalseLiteral", "TrueLiteral"))
        self.assertIn("Some(true), Some(true)", write_tree.witness(r, edited, [claim]))

    def test_public_definition_arguments_polarity_and_order(self):
        rules = {r.clause: r for r in self.rules if r.clause in WRITE_ENTRY}
        self.assertEqual(set(rules), WRITE_ENTRY.keys())
        for k, old, new in (
            (TO_DESCRIPTOR, 'HasProperty(_Obj_, *"set"*)', 'HasProperty(_Obj_, *"get"*)'),
            (TO_DESCRIPTOR, '? Get(_Obj_, *"value"*)', '! Get(_Obj_, *"value"*)'),
            (TO_DESCRIPTOR, "_hasConfigurable_ is", "_hasEnumerable_ is"),
            (TO_DESCRIPTOR, 'ToBoolean(? Get(_Obj_, *"writable"*))', '? Get(_Obj_, *"writable"*)'),
            (TO_DESCRIPTOR, 'be ? Get(_Obj_, *"value"*)', 'be ToBoolean(? Get(_Obj_, *"value"*))'),
            (TO_DESCRIPTOR, "IsCallable(_setter_)", "IsCallable(_getter_)"),
            (TO_DESCRIPTOR, "_getter_ is not", "_getter_ is"),
            (TO_DESCRIPTOR, "to _value_", "to _writable_"),
            (TO_DESCRIPTOR, "[[Set]] to _setter_", "[[Get]] to _setter_"),
            (TO_DESCRIPTOR, "or _desc_ has a [[Writable]]", "and _desc_ has a [[Writable]]"),
            (TO_DESCRIPTOR, "[[Get]]", "[[Getter]]"),
            (DEFINE_THROW, "_P_, _desc_", "_desc_, _P_"),
            (DEFINE_THROW, "Return ~unused~", "Return _success_"),
            (DEFINE_REFLECT, "ToPropertyKey(_propertyKey_)", "ToPropertyKey(_attributes_)"),
            (DEFINE_REFLECT, "ToPropertyDescriptor(_attributes_)", "ToPropertyDescriptor(_target_)"),
            (DEFINE_REFLECT, "effects=\"user-code\"", "effects=\"other\""),
            (DEFINE_REFLECT, "_key_, _desc_", "_propertyKey_, _desc_"),
            (DEFINE_OBJECT, "? DefinePropertyOrThrow", "! DefinePropertyOrThrow"),
            (DEFINE_OBJECT, "Return _O_.", "Return _P_."),
        ):
            rule = rules[k]
            changed = replace(rule, steps=tuple(s.replace(old, new) for s in rule.steps))
            with self.subTest(clause=k, old=old):
                self.assertNotEqual(rule.steps, changed.steps)
                with self.assertRaises(ValueError):
                    emit(changed)
                with self.assertRaises(ValueError):
                    check_rule(changed, self.interfaces)

        rule = rules[TO_DESCRIPTOR]
        moved = replace(rule, steps=rule.steps[:2] + rule.steps[6:10] + rule.steps[2:6] + rule.steps[10:])
        body, other = emit(rule)[0], emit(moved)[0]
        self.assertLess(body.index("EnumerableKey"), body.index("ConfigurableKey"))
        self.assertGreater(other.index("EnumerableKey"), other.index("ConfigurableKey"))
        check_rule(moved, self.interfaces)
        renamed = replace(rule, steps=tuple(s.replace("_hasValue_", "_present_").replace("_value_", "_saved_")
                                            for s in rule.steps))
        self.assertEqual(emit(renamed), emit(rule))
        check_rule(renamed, self.interfaces)
        for k, old, new, needle in (
            (TO_DESCRIPTOR, "_hasSet_ is *true*", "_hasSet_ is *false*", "SetterKey, false, TypeError"),
            (TO_DESCRIPTOR, '*"configurable"*', '*"enumerable"*', "configurable <- attribute(EnumerableKey"),
            (DEFINE_THROW, "_success_ is *false*", "_success_ is *true*", "if success == true"),
            (DEFINE_OBJECT, "throw a *TypeError*", "throw a *RangeError*", "vm.ops.error(RangeError)"),
        ):
            rule = rules[k]
            changed = replace(rule, steps=tuple(s.replace(old, new) for s in rule.steps))
            with self.subTest(clause=k, old=old):
                self.assertNotIn(needle, emit(rule)[0])
                self.assertIn(needle, emit(changed)[0])

    def test_index_definition_requires_stages_and_validates_effects(self):
        rule, = (r for r in self.rules if r.clause == INDEX_DEFINE)
        for before, after in (
            ("IsValidIntegerIndex(_O_, _numericIndex_)", "IsValidIntegerIndex(_O_, _P_)"),
            ("has a [[Configurable]]", "has a [[Writable]]"),
            ("and _Desc_.[[Enumerable]]", "and _Desc_.[[Configurable]]"),
            ("IsAccessorDescriptor(_Desc_)", "IsDataDescriptor(_Desc_)"),
            ("_Desc_.[[Writable]]", "_O_.[[Writable]]"),
            ("has a [[Value]]", "does not have a [[Value]]"),
            ("_numericIndex_, _Desc_.[[Value]]", "_P_, _Desc_.[[Value]]"),
            ("_Desc_.[[Value]]", "_Desc_.[[Writable]]"),
            ("? TypedArraySetElement", "! TypedArraySetElement"),
            ("! OrdinaryDefineOwnProperty", "? OrdinaryDefineOwnProperty"),
            ("_O_, _P_, _Desc_", "_O_, _numericIndex_, _Desc_"),
        ):
            changed = replace(rule, steps=tuple(s.replace(before, after) for s in rule.steps))
            with self.subTest(before=before):
                self.assertNotEqual(rule.steps, changed.steps)
                with self.assertRaises(ValueError):
                    emit(changed)
                with self.assertRaises(ValueError):
                    check_rule(changed, self.interfaces)
        for before, after, needle in (
            ("_numericIndex_) is *false*", "_numericIndex_) is *true*", "Some(true) => Eval::pure(Some(false))"),
            ("_Desc_.[[Configurable]] is *false*", "_Desc_.[[Configurable]] is *true*",
             "&& d.configurable.unwrap_or(false)"),
            ("_Desc_.[[Enumerable]] is *false*", "_Desc_.[[Enumerable]] is *true*",
             "&& d.enumerable.unwrap_or(false)"),
            ("is *true*, return", "is *false*, return", "if ! d.is_accessor()"),
            ("_Desc_.[[Writable]] is *false*", "_Desc_.[[Writable]] is *true*", "&& d.writable().unwrap_or(false)"),
            ("Return *true*", "Return *false*", "done.map(λ _ => false)"),
        ):
            changed = replace(rule, steps=tuple(s.replace(before, after) for s in rule.steps))
            with self.subTest(before=before):
                self.assertNotIn(needle, emit(rule)[0])
                self.assertIn(needle, emit(changed)[0])

    def test_script_tree_checks_the_assumption_in_its_original_guard(self):
        s = strict_schema
        name = "Script[0,1].ScriptIsStrict"
        goal = {"Target": {"lhsName": "Script", "idx": 0, "subIdx": 1}}
        data = {"target": goal, "isStatic": True, "methodName": s.SCRIPT, "withParams": [], "retTy": "a Boolean"}
        head = {"SyntaxDirectedOperationHead": data}
        found = {}
        strict_tree.collect(found, name, head, {})
        with self.assertRaises(ValueError):
            strict_tree.collect(found, name, head, {})
        for wrong in (dict(data, retTy="a Number"), dict(data, isStatic=False), dict(data, withParams=["n"]),
                      dict(data, target={"Target": dict(goal["Target"], subIdx=0)}),
                      dict(data, target={"Target": dict(goal["Target"], subIdx="1")})):
            with self.assertRaises(ValueError):
                strict_tree.collect({}, name, {"SyntaxDirectedOperationHead": wrong}, {})

        def script(node="ScriptBody", op="And", assumed="True", negation=False):
            subject = {"NonterminalLiteral": {"name": node, "ordinal": None, "flags": [], "hasArticle": False}}
            present = {"PredicateCondition": {"expr": subject, "op": {"Present": {}}, "negation": negation}}
            test = {"ExpressionCondition": {"expr": {assumed + "Literal": {}}}}
            cond = {"CompoundCondition": {"left": present, "op": {op: {}}, "right": test}}
            yes = {"ReturnStep": {"expr": {"TrueLiteral": {}}}}
            guard = {"IfStep": {"cond": cond, "thenStep": yes, "elseStep": None}}
            return [guard, {"ReturnStep": {"expr": {"FalseLiteral": {}}}}]

        self.assertIn("Strict::assumed(Some(body))", strict_tree.script(name, script()))
        self.assertIn("Strict::assumed(None)", strict_tree.script("Script[0,0].ScriptIsStrict", script()))
        for steps in (script(node="Script"), script(op="Or"), script(assumed="False"), script(negation=True)):
            with self.assertRaises(ValueError):
                strict_tree.script(name, steps)
        text = strict_tree.TEST
        yet = {"YetStep": {"expr": {"YetExpression": {"str": text, "block": None}}}}
        opaque = [yet, script()[-1]]
        self.assertIn("esmeta_directive_prose", strict_tree.function_body(opaque, [text]))
        with self.assertRaises(ValueError):
            strict_tree.function_body(opaque, [])

    def test_parameter_early_errors_keep_their_own_productions(self):
        rules, spans = early_schema.source(SNAPSHOT)
        data = self.index["early_errors"]
        self.assertEqual(data["local"], spans)
        self.assertEqual(data["origins"], json.loads(self.declarations)["early_errors"])
        self.assertEqual(len(rules), 16)
        self.assertEqual(sum(len(v["items"]) for v in spans.values()), 72)
        self.assertEqual(sum(len(entries) for _, entries in rules), 18)
        self.assertEqual([site.pattern for site, entries in rules if any(r.test == "complex" for r in entries)],
                         ["Regular"])
        self.assertEqual(spans["Regular"]["production"], "FormalParameters : FormalParameterList")
        self.assertEqual(spans["Unique"]["production"], "UniqueFormalParameters : FormalParameters")
        for site, entries in rules:
            self.assertEqual(sum(r.test == "directive" for r in entries), int(site.unique not in ("", "one")))
            self.assertEqual(sum(r.test == "strict" for r in entries), int(site.unique == "strict"))
        show = explain("ParameterEarlyErrors", self.rules, CORRECTIONS, self.generated)
        self.assertIn(early_model.decisions(rules), show)
        page = catalogue.render(self.index)
        self.assertIn("early_rules.hthr#L", page)
        for name, row in data["origins"].items():
            for first, last, kind in row["items"]:
                if kind:
                    self.assertIn(f"/spec.html#L{first}-L{last}", page, name)
        idx = {"early_errors": dict(data, origins=spans), "rules": []}
        source_map.verify_upstream(idx, SNAPSHOT)
        spans["Regular"]["items"][0][0] += 1
        with self.assertRaisesRegex(ValueError, "wrong upstream parameter early errors"):
            source_map.verify_upstream(idx, SNAPSHOT)

    def test_early_error_edits_require_a_supported_condition_at_the_right_site(self):
        s = early_schema
        regular = f"<emu-grammar>{s.REGULAR}</emu-grammar>"
        direct = "FunctionBodyContainsUseStrict of |FunctionBody| is *true* and IsSimpleParameterList"
        guard = "If IsStrict(|FormalParameters|) is *true*, the Early Error"
        for old, new in (
            (regular, regular.replace("FormalParameterList", "FormalParameterList `,`")),
            (regular, "<emu-grammar>" + s.UNIQUE + "</emu-grammar>"),
            (guard, guard.replace("FormalParameters", "FunctionBody")),
            (direct, direct.replace("FunctionBody|", "GeneratorBody|")),
            ("of |PropertySetParameterList| is *false*.", "of |UniqueFormalParameters| is *false*."),
            ("of |FormalParameterList| contains any duplicate elements.",
             "of |FormalParameters| contains any duplicate elements."),
            ("of |FormalParameters| contains any duplicate elements.",
             "of |FormalParameters| contains any duplicate entries."),
            ("<li>|CoverCallExpressionAndAsyncArrowHead| must cover", "<p>|CoverCallExpressionAndAsyncArrowHead| must cover"),
        ):
            with self.subTest(old=old):
                self.assertIn(old, SNAPSHOT)
                with self.assertRaises(ValueError):
                    s.source(SNAPSHOT.replace(old, new))
        rules, spans = s.source(SNAPSHOT)
        idx = {"early_errors": dict(self.index["early_errors"], origins=spans), "rules": []}
        for old, new in ((direct, direct.replace(" and ", " or ")), (guard, guard.replace("true", "false"))):
            other = SNAPSHOT.replace(old, new)
            changed, here = s.source(other)
            self.assertEqual(spans, here)
            self.assertNotEqual(early_model.decisions(rules), early_model.decisions(changed))
            with self.assertRaisesRegex(ValueError, "wrong upstream"):
                source_map.verify_upstream(idx, other)

    def test_insertion_uses_lexical_grammar_and_prose(self):
        statement, local, info = asi_schema.source(SNAPSHOT)
        self.assertEqual(info.terms, (10, 13, 0x2028, 0x2029))
        self.assertEqual(info.offending, ("newline", "brace", "loop"))
        self.assertIn("ExpressionStatement[Yield, Await]", statement)
        self.assertEqual((info.alternatives, info.exceptions), ("||", "||"))
        rule, = (r for r in self.rules if r.clause == strict_schema.IS_STRICT)
        self.assertEqual(info, rule.semicolons)
        changed = (("`U+000A`", "`U+000B`", {"terms": (11, 13, 0x2028, 0x2029)}),
                   ("one or more of the following conditions is true", "all of the following conditions is true",
                    {"alternatives": "&&"}),
                   ("or if that semicolon", "and if that semicolon", {"exceptions": "&&"}))
        for old, new, field in changed:
            with self.subTest(old=old):
                _, _, parsed = asi_schema.source(SNAPSHOT.replace(old, new))
                self.assertEqual(parsed, replace(info, **field))
                self.assertNotEqual(asi_model.decisions(info), asi_model.decisions(parsed))
        show = explain("AutomaticSemicolonInsertion", self.rules, CORRECTIONS, self.generated)
        self.assertIn("#" + asi_schema.INSERT, show)
        self.assertIn("semicolon_rules.hthr:", show)
        self.assertIn(asi_model.decisions(info), show)
        data = self.index["semicolons"]
        self.assertEqual(local, data["local"])
        self.assertEqual(data["origins"], json.loads(self.declarations)["semicolons"])
        page = catalogue.render(self.index)
        self.assertIn("semicolon_rules.hthr#L", page)
        for name in ("terminators", "comments", "insertion", "ExpressionStatement"):
            first, last = data["origins"][name]
            self.assertIn(f"/spec.html#L{first}-L{last}", page)
        idx = {"semicolons": dict(data, origins=local), "rules": []}
        source_map.verify_upstream(idx, SNAPSHOT)
        with self.assertRaisesRegex(ValueError, "changed upstream insertion"):
            source_map.verify_upstream(idx, SNAPSHOT.replace("or if that semicolon", "and if that semicolon"))
        local["insertion"][0] += 1
        with self.assertRaisesRegex(ValueError, "wrong upstream semicolon"):
            source_map.verify_upstream(idx, SNAPSHOT)

    def test_insertion_rejects_unreviewed_boundaries(self):
        for old, new in (
            ("the current lexical goal symbol", "another lexical goal symbol"),
            ("the entire comment is considered", "no part of the comment is considered"),
            ("SourceCharacter but not LineTerminator", "SourceCharacter"),
            ("`U+2029`", "`U+2028`"),
            ("Only the Unicode code points", "At least the Unicode code points"),
            ("Expression[+In, ?Yield, ?Await] `;`", "Expression[+In, ?Yield, ?Await]"),
            ("The offending token is `}`.", "The offending token is `)`."),
            ("the terminating semicolon of a do-while", "the terminating semicolon of a while"),
            ("parser is unable to parse", "parser is able to parse"),
            ("before the restricted token.", "after the restricted token."),
            ("parsed as an empty statement or if", "parsed as a statement or if"),
            ("header of a `for` statement", "body of a `for` statement"),
        ):
            with self.subTest(old=old):
                self.assertIn(old, SNAPSHOT)
                with self.assertRaises(ValueError):
                    asi_schema.source(SNAPSHOT.replace(old, new))

    def test_strictness_targets_link_the_prose_and_both_script_shapes(self):
        s = strict_schema
        rules = [r for r in self.rules if r.clause in s.METHOD]
        self.assertEqual((len(rules), len(s.TARGETS)), (6, 7))
        for subset in (rules[1:], rules + rules[:1]):
            with self.assertRaises(ValueError):
                strict_model.dispatch(subset)
        data = self.index["strictness"]
        self.assertEqual(data["origins"], json.loads(self.declarations)["strictness"])
        rows = data["rows"]
        self.assertEqual(len(rows), 10)
        self.assertEqual({r["target"] for r in rows if "rule" in r}, s.TARGETS)
        self.assertEqual({r["node"] for r in rows if "delegate" in r},
                         {"GeneratorBody", "AsyncGeneratorBody", "AsyncFunctionBody"})
        show = lambda name: explain(name, self.rules, CORRECTIONS, self.generated)
        self.assertEqual(show("Script[0,0].ScriptIsStrict"), show("Script[0,1].ScriptIsStrict"))
        self.assertEqual(show(s.ARROW).count("directive_rules.hthr:"), 2)
        page = catalogue.render(self.index)
        lines = SNAPSHOT.splitlines()
        for r in rows:
            self.assertIn(r["target"], page)
            self.assertIn(r["node"], lines[data["local"][r["node"]][0] - 1])
            if "delegate" in r:
                self.assertIn("Implicit delegation to |FunctionBody|", show(r["target"]))
                self.assertIn(r["target"], source_map.uses(self.index, s.BODY))
        for section in ("directive-prologue", "use-strict-directive", "strict-mode"):
            first, last = data["origins"][section]
            self.assertIn(f"/spec.html#L{first}-L{last}", page)
        self.assertIn("directives.hthr#L", page)
        self.assertEqual((data["predicates"]["double"], data["predicates"]["single"]),
                         ('"use strict"', "'use strict'"))

    def test_strictness_prose_and_grammar_are_inputs_to_the_translation(self):
        s = strict_schema
        _, locations, info = s.source(SNAPSHOT)
        idx = {"strictness": dict(self.index["strictness"], origins=locations), "rules": []}
        rows = [dict(r, upstream=r["line"]) for r in idx["strictness"]["rows"]]
        idx["strictness"]["rows"] = rows
        source_map.verify_upstream(idx, SNAPSHOT)
        rows[0]["upstream"] += 1
        with self.assertRaisesRegex(ValueError, "wrong upstream strictness target"):
            source_map.verify_upstream(idx, SNAPSHOT)
        for old, new in (
            ("the longest sequence of |ExpressionStatement|s", "a sequence of |ExpressionStatement|s"),
            ("or |LineContinuation|.", "or a blank."),
            ("a direct eval that is contained", "an eval that is contained"),
            ("Module code is always strict", "Module code is sometimes strict"),
            (s.PARENT + '"', 'different-clause"'),
            ("[lookahead != `{`] ExpressionBody", "ExpressionBody"),
            ("AsyncGeneratorBody :\n", "AsyncGeneratorBody[Await] :\n"),
            ("ScriptBody?\n", "ScriptBody\n"),
        ):
            with self.subTest(old=old):
                self.assertIn(old, SNAPSHOT)
                with self.assertRaises(ValueError):
                    s.source(SNAPSHOT.replace(old, new))
        for old, new, field in (("or if the call to `eval`", "and if the call to `eval`", "eval_join"),
                                ("or if the code that produces", "and if the code that produces", "function_join")):
            _, _, different = s.source(SNAPSHOT.replace(old, new))
            self.assertEqual(different, replace(info, **{field: "&&"}))
            self.assertNotEqual(strict_model.mode(info), strict_model.mode(different))

    def test_is_strict_flows_to_creation_lookup_and_all_six_public_references(self):
        calls = [(r["name"], c) for r in self.index["rules"] for step in r["steps"]
                 for c in step["calls"] if c["name"] == "IsStrict"]
        self.assertCountEqual([name for name, _ in calls], [
            "OrdinaryFunctionCreate", "ResolveBinding", "member[]", "member.", "call[]", "call.", "super[]", "super.",
        ])
        self.assertEqual(self.generated[CLOSURES].count("let strict := Strict::is_strict(q.body.code);"), 1)
        self.assertEqual(self.generated[PROPERTY_ACCESS].count("let strict := Strict::is_strict(code);"), 4)
        self.assertEqual(self.generated[SUPER_ACCESS].count("let strict := Strict::is_strict(code);"), 2)
        self.assertEqual(self.interfaces["IsStrict"].clause, strict_schema.IS_STRICT)
        for name, call in calls:
            self.assertEqual(call["marker"], "")
            signature = {
                "OrdinaryFunctionCreate": "Strict::is_strict(q.body.code)",
                "ResolveBinding": "Strict::is_strict(node)",
            }.get(name, "code: Strict::Code")
            self.assertIn(signature, emit(self.named[name])[0])
        selected = {a.name for a in self.rules if strict_model.selected(a)}
        sites = [c["name"] for r in self.index["rules"] if r["name"] in selected
                 for step in r["steps"] for c in step["calls"]]
        self.assertEqual(sites, [strict_schema.BODY, strict_schema.BODY])

    def test_reader_uses_the_terminals_of_the_lexical_productions(self):
        marks = identifier_characters.delimiters()
        self.assertEqual(marks, dict(Backslash=92, Indicator=117, Opening=123, Closing=125, Separator=95))
        text = self.generated[digit_model.OUTPUT]
        self.assertEqual(len(set(digit_schema.GLYPHS)), 22)
        for c in digit_schema.GLYPHS:
            self.assertIn(f"            {digit_model.glyph(c)} => {ord(c)},", text)
        self.assertIn("fn recognize(", text)
        rows = self.index["identifier_characters"]["definitions"]
        self.assertEqual(rows["punctuation"]["file"], "identifier_checks.hthr")
        for before, after in (("`u{` CodePoint `}`", "`U{` CodePoint `}`"),
                              ("`u` Hex4Digits", "`U` Hex4Digits"),
                              ("`\\` UnicodeEscapeSequence", "`/` UnicodeEscapeSequence")):
            with self.subTest(change=after), self.assertRaises(ValueError):
                identifier_characters.source(SNAPSHOT.replace(before, after))

    def test_reserved_words_and_identifier_errors_have_origins(self):
        g, m = reserved_schema, reserved_model
        _, lines, rules = g.source(SNAPSHOT)
        self.assertEqual((len(rules.reserved), len(rules.strict), len(lines["errors"])), (38, 9, 10))
        self.assertEqual(rules.exceptions, ("yield", "await"))
        self.assertEqual(rules.binding, ("arguments", "eval"))
        self.assertEqual(rules.binding_flags, ("Yield", "Await"))
        self.assertEqual(rules.name_tests, (("Yield", "yield"), ("Await", "await")))
        self.assertEqual(rules, m.shared(self.rules))
        data = self.index["identifier_restrictions"]
        self.assertEqual(lines, data["local"])
        self.assertIn("fn name_error(", explain("IdentifierRestrictions", self.rules, CORRECTIONS, self.generated))
        generated = self.generated[m.OUTPUT].splitlines()
        for name, fn in m.definitions(rules).items():
            location = data["definitions"][name]
            self.assertEqual(location["file"], m.OUTPUT.name)
            self.assertEqual(generated[location["start"] - 1:location["end"] - 1], fn.splitlines())
        for word, number in lines["words"].items():
            self.assertIn(f"`{word}`", SNAPSHOT.splitlines()[number - 1])
        for begin, end in lines["errors"].values():
            self.assertIn(" : ", SNAPSHOT.splitlines()[begin - 1])
            self.assertIn("It is a Syntax Error if", SNAPSHOT.splitlines()[end - 1])
        grammar = "ReservedWord :: one of\n  " + " ".join(f"`{w}`" for w in rules.reserved) + "\n"
        g.validate(grammar, rules)
        for bad in ("", grammar * 2, grammar.replace("`class`", "`klass`"), grammar.replace("`case`", "`class`")):
            with self.assertRaises(ValueError):
                g.validate(bad, rules)

    def test_changes_to_reserved_words_context_and_flags_reach_the_model(self):
        g, m = reserved_schema, reserved_model
        blocks, lines, rules = g.source(SNAPSHOT)
        info = dict(self.index["identifier_restrictions"], origins=lines)
        index = {"identifier_restrictions": info, "rules": []}
        source_map.verify_upstream(index, SNAPSHOT)
        with self.assertRaisesRegex(ValueError, "locations"):
            source_map.verify_upstream(index, "\n" + SNAPSHOT)
        words, errors = blocks
        for block, old, new in (
            (words, "`class`", "`klass`"),
            (errors, '*"private"*', '*"letx"*'),
            (errors, '*"arguments"*', '*"argument"*'),
            (errors, "has a <sub>[Yield]</sub> parameter.", "has an <sub>[Await]</sub> parameter."),
            (errors, 'of |Identifier| is *"yield"*', 'of |Identifier| is *"await"*'),
            (errors, 'of |IdentifierName| is *"await"*', 'of |IdentifierName| is *"yield"*'),
        ):
            with self.subTest(change=new):
                changed = SNAPSHOT.replace(block, block.replace(old, new))
                revised = g.source(changed)[2]
                self.assertNotEqual(m.functions(revised), m.functions(rules))
                with self.assertRaisesRegex(ValueError, "predicates"):
                    source_map.verify_upstream(index, changed)

    def test_unrecognized_identifier_restrictions_stop_translation(self):
        g = reserved_schema
        words, errors = g.source(SNAPSHOT)[0]
        for block, old, new in (
            (words, "`class`", "`class` `class`"),
            (words, "`class`", "class"),
            (words, "ReservedWord ::", "ReservedWord :"),
            (errors, "IdentifierReference :", "Identifier :"),
            (errors, "IsStrict(this production)", "IsStrict(this phrase)"),
            (errors, "is |Module|", "is |Script|"),
            (errors, "except for `yield`", "except `yield`"),
            (errors, "<sub>[Yield]</sub>", "<sub>[In]</sub>"),
            (errors, "</ul>", "<li>It is a Syntax Error.</li></ul>"),
            (errors, "</emu-clause>", "<p>Unless strict.</p></emu-clause>"),
        ):
            with self.subTest(change=new), self.assertRaises(ValueError):
                g.source(SNAPSHOT.replace(block, block.replace(old, new)))

    def test_character_tests_include_the_two_escape_early_errors(self):
        g, m = identifier_characters, identifier_checks
        _, lines, rules = g.source(SNAPSHOT)
        self.assertEqual([(r.prop, r.extras) for r in rules], [("ID_Start", (36, 95)), ("ID_Continue", (36,))])
        data = self.index["identifier_characters"]
        self.assertEqual(lines, data["local"])
        self.assertEqual(rules, m.shared(self.rules))
        self.assertIn("fn part_error(", explain("IdentifierCharacters", self.rules, CORRECTIONS, self.generated))
        generated = self.generated[m.OUTPUT].splitlines()
        for tag, fn in m.definitions(rules).items():
            loc = data["definitions"][tag]
            self.assertEqual(loc["file"], m.OUTPUT.name)
            self.assertEqual(generated[loc["start"] - 1:loc["end"] - 1], fn.splitlines())
        for node, where in lines.items():
            self.assertIn(node + " ::", SNAPSHOT.splitlines()[where["production"] - 1])
            self.assertIn(node + "Char|", SNAPSHOT.splitlines()[where["error"] - 1])
        index = {"identifier_characters": dict(data, origins=lines), "rules": []}
        source_map.verify_upstream(index, SNAPSHOT)
        with self.assertRaisesRegex(ValueError, "locations"):
            source_map.verify_upstream(index, "\n" + SNAPSHOT)
        for old, new in (("is not some Unicode code point matched", "is some Unicode code point matched"),
                         ("matched by the |IdentifierPartChar|", "matched by the |IdentifierStartChar|")):
            changed = SNAPSHOT.replace(old, new)
            self.assertNotEqual(m.functions(g.source(changed)[2]), m.functions(rules))
            with self.assertRaisesRegex(ValueError, "predicates"):
                source_map.verify_upstream(index, changed)

    def test_unknown_identifier_conditions_are_not_ignored(self):
        g = identifier_characters
        block = g.source(SNAPSHOT)[0][0]
        for old, new in (("IdentifierPart ::", "IdentifierStart ::"),
                         ("IdentifierCodePoint of", "IdentifierCodePoints of"),
                         ("</ul>", "<li>It is a Syntax Error.</li></ul>"),
                         ("</emu-clause>", "<p>Unless strict.</p></emu-clause>"),
                         ("|UnicodeEscapeSequence|", "|IdentifierName|")):
            with self.subTest(change=new), self.assertRaises(ValueError):
                g.source(SNAPSHOT.replace(block, block.replace(old, new)))

    def test_digit_formulas_keep_both_sources_and_their_output_ranges(self):
        data = self.index["digits"]
        _, local, rules = digit_schema.source(SNAPSHOT)
        self.assertEqual(data["local"], local)
        self.assertEqual(len(local["digits"]), 16)
        self.assertEqual({k: len(ns) for k, ns in local["steps"].items()},
                         dict.fromkeys(digit_schema.KINDS, 2))
        self.assertEqual(rules, digit_model.shared(self.rules))
        self.assertEqual(data["formulas"]["quad"], [4096, 256, 16, 1])
        self.assertEqual(data["formulas"]["byte"], [16, 1])
        self.assertEqual(data["formulas"]["bases"], [2, 8, 10, 16])
        text = self.generated[digit_model.OUTPUT].splitlines()
        for name, code in digit_model.definitions(rules).items():
            loc = data["definitions"][name]
            self.assertEqual(loc["file"], "digit_values.hthr")
            self.assertEqual(text[loc["start"] - 1:loc["end"] - 1], code.splitlines())
        self.assertIn("fn quad(", explain("DigitValues", self.rules, CORRECTIONS, self.generated))
        index = {"digits": dict(data, origins=local), "rules": []}
        source_map.verify_upstream(index, SNAPSHOT)
        with self.assertRaisesRegex(ValueError, "origins"):
            source_map.verify_upstream(index, "\n" + SNAPSHOT)
        with self.assertRaisesRegex(ValueError, "origins"):
            source_map.verify_upstream(index, SNAPSHOT.replace("(0x1000 × the MV of the first", "(4000 × the MV of the first"))
        rule = next(r for r in self.rules if r.digits)
        with self.assertRaisesRegex(ValueError, "conflicting"):
            digit_model.shared([rule, replace(rule, digits=replace(rules, byte=(15, 1)))])

    def test_escape_coefficients_preserve_digit_positions(self):
        first = "the MV of the first |HexDigit|"
        last = "the MV of the second |HexDigit|"
        for text in (f"(16 times {first}) plus {last}", f"({first} × 16) + {last}"):
            self.assertEqual(digit_schema.coefficients(text, 2), (16, 1))
        for text in (f"(16 times {last}) plus {last}", f"(16 times {first}) plus {first}",
                     f"({first} ÷ 16) + {last}", f"{first} × 16 + {last}"):
            with self.subTest(expr=text), self.assertRaises(ValueError):
                digit_schema.coefficients(text, 2)
        changed = SNAPSHOT.replace("(0x100 × the MV of the second", "(255 × the MV of the second")
        _, _, rules = digit_schema.source(changed)
        self.assertIn("255 * digit(b)", digit_model.functions(rules))
        for old, new in (("HexDigits[?Sep] HexDigit", "HexDigits[+Sep] HexDigit"),
                         ("HexDigits[+Sep] NumericLiteralSeparator", "HexDigits[?Sep] NumericLiteralSeparator"),
                         ("0x100 × the MV of the second", "0x100 × the MV of the third"),
                         ("(0x10 × the MV of the third", "(0x10 - the MV of the third")):
            with self.subTest(change=new), self.assertRaises(ValueError):
                digit_schema.source(SNAPSHOT.replace(old, new))

    def test_identifier_dispatch_has_both_sorts_of_production(self):
        g = identifier_grammar
        rules = [r for r in self.rules if r.clause in g.METHOD]
        rows = self.index["identifiers"]["rows"]
        sites = [site for row in rows for site in row["methods"].values()]
        self.assertEqual((len(rows), len(sites), len(g.EXPLICIT), len(rules)), (21, 23, 17, 12))
        self.assertEqual(len({s["target"] for s in sites}), 23)
        self.assertEqual({s["rule"] for s in sites if "rule" in s}, {r.name for r in rules})
        show = lambda n: explain(n, self.rules, CORRECTIONS, self.generated)
        for op, count, implicit in ((g.POINT, 4, 2), (g.POINTS, 2, 0), (g.STRING, 6, 4)):
            self.assertEqual(show(op).count("identifier_rules.hthr:"), count)
            self.assertEqual(source_map.uses(self.index, op).count("implicit " + op), implicit)
        self.assertEqual(show("IdentifierName[0,0].StringValue"), show("IdentifierName[1,0].StringValue"))
        self.assertEqual(show("LabelIdentifier[1,0].StringValue"), show("BindingIdentifier[1,0].StringValue"))
        self.assertIn("IdentifierPart ::", show("IdentifierPart[1,0].IdentifierCodePoint"))
        self.assertIn("Implicit delegation to |UnicodeEscapeSequence|", show("IdentifierStart[1,0].IdentifierCodePoint"))
        self.assertIn("ModuleExportName : IdentifierName", show("ModuleExportName[0,0].StringValue"))
        self.assertIn("IdentifierCodePoints of the derived |IdentifierName|", source_map.uses(self.index, g.POINTS))
        self.assertEqual(self.index["identifiers"]["origins"], json.loads(self.declarations)["identifier_grammar"])
        for row in rows:
            node = row["node"]
            self.assertEqual(row["lhs"], node + (" ::" if node in g.LEXICAL else " :"))
            self.assertEqual(unescape(SNAPSHOT.splitlines()[row["line"] - 1].strip()), g.SHAPES[node][row["index"]])
        for malformed in (rules[:-1], rules + rules[:1]):
            with self.assertRaises(ValueError):
                identifier_model.dispatch(malformed)
        for old, new in (("IdentifierName ::", "IdentifierName :"), ("[~Yield] `yield`", "`yield`"),
                         ("IdentifierName IdentifierPart", "IdentifierStart IdentifierPart"),
                         ("`u` Hex4Digits", "`U` Hex4Digits"), ("0x10FFFF]", "0x100000]"),
                         ("but not ReservedWord", "but not Identifier"), ("ID_Continue", "ID_Start")):
            with self.subTest(old=old), self.assertRaises(ValueError):
                g.source(SNAPSHOT.replace(old, new))
        for bad in ("IdentifierName ::", "IdentifierName ::\nIdentifier :", "IdentifierName :: X\nIdentifier :"):
            with self.assertRaises(ValueError):
                g.normalize(bad)
        # An extra label among the three grouped keyword cases must not
        # disappear when their RHS is the same.
        old = "LabelIdentifier : `await`"
        mutated = SNAPSHOT.replace(old, old + "\n        " + old)
        with self.assertRaises(ValueError):
            read_algorithms(mutated)

    def test_identifier_steps_bind_the_prefix_and_current_tree_separately(self):
        grow = self.named["IdentifierName[1,0].IdentifierCodePoints"]
        encode = self.named["IdentifierName[0,0].StringValue"]
        private = self.named["PrivateIdentifier[0,0].StringValue"]
        four = self.named["UnicodeEscapeSequence[0,0].IdentifierCodePoint"]
        self.assertEqual(identifier_model.read(grow)[0].deps,
                         (("IdentifierName", "IdentifierCodePoints"), ("IdentifierPart", "IdentifierCodePoint")))
        self.assertEqual(identifier_model.read(encode)[1], {1: {"_idTextUnescaped_": "List<CodePoint>"}})
        for rule, old, new in (
            (grow, "the derived ", ""), (grow, "Let _cp_", "Let _cps_"),
            (grow, "of |IdentifierPart|", "of the derived |IdentifierPart|"),
            (grow, "of |IdentifierPart|", "of |IdentifierStart|"),
            (grow, "« _cp_ »", "« _cps_ »"), (grow, "_cps_ and", "_lost_ and"),
            (encode, "of |IdentifierName|", "of the derived |IdentifierName|"),
            (encode, "CodePointsToString(", "StringToCodePoints("),
            (encode, "(_idTextUnescaped_)", "(_other_)"),
            (private, "(NUMBER SIGN)", "(SPACE)"), (private, "StringValue", "SV"),
            (four, "Hex4Digits", "CodePoint"), (four, "MV", "SV"),
        ):
            changed = replace(rule, steps=tuple(line.replace(old, new) for line in rule.steps))
            with self.subTest(rule=rule.name, old=old, new=new), self.assertRaises(ValueError):
                check_rule(changed, self.interfaces)
        renamed = replace(grow, steps=tuple(s.replace("_cps_", "_prefix_") for s in grow.steps))
        self.assertEqual(emit(renamed), emit(grow))

    def test_math_value_interfaces_are_distinguished_by_their_receivers(self):
        for name, node in (("MV", "StringIntegerLiteral"), ("MV[CodePoint]", "CodePointNode"),
                           ("MV[Hex4Digits]", "Hex4Digits")):
            decl = self.interfaces[name]
            self.assertEqual((decl.receiver, decl.result), (node, "MathematicalValue"))
            self.assertIn(decl.clause, source_map.uses(self.index, name))
        from check_calls import argument
        with self.assertRaises(ValueError):
            argument("_cp_", "Node", {"_cp_": "CodePoint"}, self.interfaces)
        with self.assertRaises(ValueError):
            argument("|CodePoint|", "CodePoint", {}, self.interfaces)
        self.assertNotIn("MV of |Hex4Digits|", source_map.uses(self.index, "MV"))
        self.assertIn("MV of |Hex4Digits|", source_map.uses(self.index, "MV[Hex4Digits]"))
        with self.assertRaises(ValueError):
            contracts.contract("MV[CodePoint]", "syntax", self.interfaces["MV[Hex4Digits]"].clause,
                               "Static Semantics: MV")

    def test_identifier_json_requires_the_exact_escape_and_unparsed_step(self):
        name = "UnicodeEscapeSequence[0,0].IdentifierCodePoint"
        rule = self.named[name]
        g = identifier_grammar
        alt, = g.GROUPS[g.POINT][rule.production]
        head = {"target": {"Target": {"lhsName": alt.node, "idx": 0, "subIdx": 0}},
                "methodName": g.POINT, "isStatic": True, "withParams": [], "retTy": "a code point"}
        found = {}
        identifier_tree.collect(found, name, {"SyntaxDirectedOperationHead": head}, {})
        for bad in (head, dict(head, retTy="a code unit"), dict(head, isStatic=False)):
            with self.assertRaises(ValueError):
                identifier_tree.collect(found if bad == head else {}, name, {"SyntaxDirectedOperationHead": bad}, {})
        sentence = rule.steps[0][3:]

        def parsed(text):
            step = {"YetStep": {"expr": {"YetExpression": {"str": text, "block": None}}}}
            subs = [{"SubStep": {"directive": None, "step": step}}]
            return {"body": {"BlockStep": {"block": {"StepBlock": {"steps": subs}}}}}

        self.assertIn("UTF16::point", identifier_tree.witness(rule, alt, parsed(sentence), [sentence]))
        self.assertEqual(syntax_trees.structured_part(rule, [sentence]).steps, ())
        with self.assertRaises(ValueError):
            syntax_trees.structured_part(rule, ["MV"])
        with self.assertRaises(ValueError):
            identifier_tree.witness(rule, alt, parsed(sentence), [])
        wrong = sentence.replace("Hex4Digits", "CodePoint")
        with self.assertRaises(ValueError):
            identifier_tree.witness(rule, alt, parsed(wrong), [wrong])

    def test_lexical_errors_have_productions_receivers_and_origins(self):
        g, m = lexical_schema, lexical_model
        rules, local = g.source(SNAPSHOT)
        self.assertEqual(rules, g.Rules("let", True, True, True, True, True))
        self.assertEqual(rules, m.shared(self.rules))
        data = self.index["lexical_errors"]
        self.assertEqual(data["local"], local)
        self.assertEqual(data["origins"], json.loads(self.declarations)["lexical_errors"])
        show = explain("LexicalEarlyErrors", self.rules, CORRECTIONS, self.generated)
        self.assertIn("lexical_rules.hthr:", show)
        self.assertIn("let constant := Constant::lex_decl(d)", show)
        code = self.generated[m.OUTPUT].splitlines()
        for name, definition in m.definitions(rules).items():
            pos = data["definitions"][name]
            self.assertEqual(pos["file"], m.OUTPUT.name)
            self.assertEqual(code[pos["start"]-1:pos["end"]-1], definition.splitlines())
        owner, = (a for a in self.rules if a.lexical)
        page = catalogue.render(self.index)
        for name, lines in local.items():
            for lo, hi in data["origins"][name].values():
                self.assertIn(f"spec.html#L{lo}-L{hi}", page)
            self.assertIn(" : ", SNAPSHOT.splitlines()[lines["production"][0]-1])
            hit = data["calls"][name]
            self.assertIn(hit["text"], SNAPSHOT.splitlines()[lines["test"][0]-1])
            op, node = (("IsConstantDeclaration", "LexicalDeclaration") if name == "initializer"
                        else ("BoundNames", "BindingList"))
            self.assertEqual((hit["name"], hit["receiver"]["inferred"]), (op, node))
            self.assertIn(f"LexicalEarlyErrors.{name}", source_map.uses(self.index, op))
            wrong = replace(self.interfaces[op], result="String")
            with self.assertRaisesRegex(ValueError, "lexical early error contract"):
                source_map.lexical_calls(owner, SNAPSHOT, local, {**self.interfaces, op: wrong})
        index = {"rules": [], "lexical_errors": dict(data, origins=local)}
        source_map.verify_upstream(index, SNAPSHOT)
        with self.assertRaisesRegex(ValueError, "locations"):
            source_map.verify_upstream(index, "\n" + SNAPSHOT)
        changed = json.loads(json.dumps(index))
        changed["lexical_errors"]["calls"]["initializer"]["receiver"]["text"] = "|LexicalBinding|"
        with self.assertRaisesRegex(ValueError, "receiver"):
            source_map.verify_upstream(changed, SNAPSHOT)

    def test_lexical_conditions_are_read_from_the_clause(self):
        g, m = lexical_schema, lexical_model
        section = clauses(SNAPSHOT)[g.CLAUSE]
        rules, local = g.source(SNAPSHOT)
        index = {"rules": [], "lexical_errors": dict(self.index["lexical_errors"], origins=local)}
        for before, after, field in (
            ('*"let"*', '*"var"*', "word"),
            ('contains *"let"*', 'does not contain *"let"*', "contains"),
            ("contains any duplicate", "does not contain any duplicate", "duplicates"),
            ("is not present", "is present", "absent"),
            ("and IsConstantDeclaration", "or IsConstantDeclaration", "conjunction"),
            ("is *true*", "is *false*", "constant"),
        ):
            with self.subTest(field=field):
                changed = SNAPSHOT.replace(section, section.replace(before, after))
                candidate, _ = g.source(changed)
                self.assertEqual(candidate, replace(rules, **{field: "var" if field == "word" else False}))
                self.assertNotEqual(m.functions(candidate), m.functions(rules))
                with self.assertRaisesRegex(ValueError, "predicates"):
                    source_map.verify_upstream(index, changed)
        for before, after in (
            ("LexicalBinding : BindingIdentifier", "LexicalBinding : BindingPattern"),
            ("|BindingList|", "|BindingIdentifier|"), ("this |LexicalBinding|", "this |BindingList|"),
            ("is not present", "is never present"), ("any duplicate", "two duplicate"),
            ("</ul>", "<li>It is a Syntax Error.</li></ul>"), ("<li>", "<li><li>"),
            ("</emu-clause>", "<p>Another condition.</p></emu-clause>"), ("Initializer?", "Initializer"),
        ):
            changed = SNAPSHOT.replace(section, section.replace(before, after))
            with self.subTest(change=after), self.assertRaises(ValueError):
                g.source(changed)

    def test_lexical_draft_checks_the_cover_and_both_name_lists(self):
        g = lexical_schema
        section = clauses(SNAPSHOT)[g.CLAUSE]
        start = section.index("<emu-grammar>")
        end = section.index("</ul>") + len("</ul>")
        names = section[start:end]
        extra = (names.replace(g.LEXICAL, g.USING)
                 + names.replace(g.LEXICAL, g.AWAIT).replace("<ul>", f"<ul><li>{g.COVER}</li>"))
        extended = section[:end] + extra + section[end:]
        self.assertEqual(g.source(extended, extended=True)[0], g.source(SNAPSHOT)[0])
        for wrong in (extended.replace(g.COVER, ""), extended.replace(g.USING, g.AWAIT),
                      extended.replace(extra, extra.replace('"let"', '"var"')),
                      extended.replace(extra, extra + extra)):
            with self.assertRaises(ValueError):
                g.source(wrong, extended=True)

    def test_syntax_routes_require_complete_and_unambiguous_dispatch(self):
        f = syntax_families.BY_METHOD["DeclarationPart"]
        g, data = f.grammar, f.routes()
        self.assertEqual(syntax_families.validate(g, reversed(data)), data[::-1])
        base, = [row for row in data if "delegate" in row[1][g.OP]]
        first, *others = data
        delegate = base[1][g.OP]
        explicit = first[1][g.OP]
        for bad in (data[:-1], data + [base],
                    [(a, {} if a == base[0] else sites) for a, sites in data],
                    [(a, {g.OP: dict(delegate, delegate="ClassDeclaration")} if a == base[0] else sites)
                     for a, sites in data],
                    [(first[0], {g.OP: dict(explicit, rule=delegate["target"])}), *others],
                    [(replace(first[0], rhs="GeneratorDeclaration"), first[1]), *others],
                    [(first[0], {"Unknown": explicit}), *others]):
            with self.assertRaises(ValueError):
                syntax_families.validate(g, bad)

    def test_syntax_plan_distinguishes_a_projection_from_a_delegation(self):
        family = syntax_families.BY_METHOD["DeclarationPart"]
        data = syntax_trees.Evidence(family)
        with self.assertRaisesRegex(ValueError, "missing witness"):
            data.plan("DeclarationPart")
        for rule in (r for r in self.rules if r.clause == part_grammar.CLAUSE):
            alt, = part_grammar.GROUPS[rule.production]
            child, = alt.children
            target = {"Target": {"lhsName": alt.node, "idx": alt.index, "subIdx": 0}}
            head = {"target": target, "methodName": part_grammar.OP, "isStatic": True,
                    "withParams": [], "retTy": "a Parse Node"}
            nt = {"name": child, "ordinal": None, "flags": [], "hasArticle": False}
            obj = {"head": {"SyntaxDirectedOperationHead": head},
                   "body": {"ReturnStep": {"expr": {"NonterminalLiteral": nt}}}}
            data.add(alt.target, obj)
            data.compare(rule, lambda *_: [], False)
        summary = data.plan("DeclarationPart")
        self.assertIn("6 explicit, 1 implicit, 0 uncovered", summary)
        self.assertIn("Declaration[0,0].DeclarationPart → implicit DeclarationPart of |HoistableDeclaration|", summary)
        self.assertIn("Declaration[1,0].DeclarationPart → no calls", summary)
        with self.assertRaisesRegex(ValueError, "unknown syntax operation"):
            data.plan("IsConstantDeclaration")

    def test_spelling_links_to_grammar_and_evaluates_children_in_order(self):
        forms = syntax_forms.lookup()
        self.assertEqual(len(forms), 224)
        self.assertEqual(len(syntax_forms.leaves()), 24)
        seen = set()
        code = self.generated[syntax_forms.OUTPUT].splitlines()
        page = catalogue.render(self.index)
        for key in ("bindings", "constants", "scopes", "expressions"):
            for row in self.index[key]["rows"]:
                info = row["spelling"]
                target = f"{row['node']}[{row['index']},{row['sub']}].Source"
                self.assertEqual(info["target"], target)
                seen.add(target)
                form = forms[target]
                self.assertEqual(form.alt.rhs, row["rhs"])
                loc, = info["generated"]
                self.assertEqual(loc["file"], syntax_forms.OUTPUT.name)
                self.assertEqual(code[loc["start"]-1:loc["end"]-1], form.emit().splitlines())
                self.assertIn(f"syntax_forms.hthr#L{loc['start']}-L{loc['end'] - 1}", page)
                args = tuple((f"x{i}",) for i in range(len(form.children)))
                self.assertEqual([x for x in form.render(args) if re.fullmatch("x[0-9]", x)], [x for x, in args])
        self.assertEqual(seen, forms.keys())
        case = syntax_forms.index()["DefaultBetween"]
        self.assertEqual(case.render((("first",), ("default", ":"), ("second",))),
                         ("{", "first", "default", ":", "second", "}"))
        text = explain(case.key, self.rules, CORRECTIONS, self.generated)
        self.assertIn("Scope::Tree::DefaultBetween(x0.tree, x1.tree, x2.tree)", text)
        self.assertIn("x0.tokens ++ x1.tokens ++ x2.tokens", text)

    def test_spelling_keeps_discarded_inputs_but_projects_a_cover(self):
        forms = syntax_forms.index()
        fn = forms["NamedFunction"]
        self.assertEqual(fn.keep, (0, 1))
        self.assertEqual(fn.children, ("BindingIdentifier", "FormalParameters", "FunctionBody"))
        self.assertEqual(fn.render((("g",), (), ("return", "2", ";"))),
                         ("function", "g", "(", ")", "{", "return", "2", ";", "}"))
        text = explain(fn.key, self.rules, CORRECTIONS, self.generated)
        self.assertIn("FunctionBody (source only)", text)
        self.assertIn("x2.tokens", text)
        self.assertNotIn("x2.tree", text)
        self.assertEqual(forms["NoFormals"].render(()), ())
        self.assertEqual(forms["RefinedCall"].children, ("AsyncArrowHead",))
        self.assertEqual(forms["ArrowGroup"].children, ("ArrowFormalParameters",))
        self.assertEqual(forms["RefinedCall"].render((("async", "(", "x", ")"),)), ("async", "(", "x", ")"))
        for args in ((("x",), ()), (("x",), (), (), ()), ("x", (), ()), (("x",), (), ("",))):
            with self.assertRaises(ValueError):
                fn.render(args)
        with self.assertRaisesRegex(ValueError, "retained"):
            syntax_forms.read(fn.alt, fn.tag, ("FormalParameters", "BindingIdentifier"))
        with self.assertRaisesRegex(ValueError, "cover"):
            syntax_forms.read(replace(forms["RefinedCall"].alt, rhs="MemberExpression"), "RefinedCall", ())
        with self.assertRaisesRegex(ValueError, "Identifier"):
            syntax_forms.read(replace(forms["Id"].alt, rhs="`x` Identifier"), "Id", ("Identifier",))

    def test_syntax_families_share_the_selection(self):
        s = syntax_families
        entries = s.FAMILIES
        first = entries[0]
        for bad in (first, replace(first, key="other"), replace(entries[-1], key=first.key)):
            with self.assertRaisesRegex(ValueError, "syntax family"):
                s.index((*entries, bad))
        for entry in entries:
            g = entry.grammar
            self.assertEqual(json.loads(self.declarations)[entry.table], self.index[entry.key]["origins"])
            self.assertIn(entry.model.RULES, self.generated)
            self.assertIn(entry.model.OUTPUT, self.generated)
            self.assertIn(f"import self::{entry.inputs};", self.generated[entry.model.RULES])
            for clause, method in g.METHOD.items():
                self.assertIs(s.BY_METHOD[method], entry)
                self.assertIs(s.BY_CLAUSE[clause], entry)
                self.assertEqual(set(g.PRODUCTIONS[clause]), {r.production for r in self.rules if r.clause == clause})

    def test_scope_errors_track_every_condition_and_definition(self):
        groups, local = conflict_schema.source(SNAPSHOT)
        owner, = (r for r in self.rules if r.conflicts)
        self.assertEqual(groups, owner.conflicts)
        self.assertEqual(len(groups), 21)
        data = self.index["scope_errors"]
        self.assertEqual(data["local"], local)
        self.assertEqual(len({row["clause"] for row in local.values()}), 15)
        self.assertEqual(data["origins"], json.loads(self.declarations)["scope_errors"])
        self.assertEqual(sum(len(row["items"]) for row in local.values()), 100)
        self.assertEqual(sum(len(g.tests) for g in groups), 31)
        show = explain("ScopeEarlyErrors", self.rules, CORRECTIONS, self.generated)
        self.assertIn("scope_errors.hthr:", show)
        self.assertIn("only_functions(region.lexical)", show)
        self.assertIn("fn async_cover(", show)
        self.assertEqual(conflict_model.comparison(owner).count("theorem compare_"), len(groups))
        page = catalogue.render(self.index)
        code = self.generated[conflict_model.OUTPUT].splitlines()
        for name, definition in conflict_model.definitions(groups).items():
            pos = data["definitions"][name]
            self.assertEqual(pos["file"], conflict_model.OUTPUT.name)
            self.assertEqual(code[pos["start"]-1:pos["end"]-1], definition.splitlines())
            row, origin = local[name], data["origins"][name]
            self.assertIn(f"spec.html#L{origin['lines'][0]}-L{origin['lines'][1]}", page)
            for (a, b, test), (lo, hi, key) in zip(row["items"], origin["items"], strict=True):
                self.assertEqual((b - a, test), (hi - lo, key))
                self.assertEqual(lo - a, origin["lines"][0] - row["lines"][0])
                if test:
                    self.assertIn(f"spec.html#L{lo}-L{hi}", page)

    def test_scope_errors_check_each_call_and_its_receiver(self):
        data = self.index["scope_errors"]
        calls = data["calls"]
        owner, = (r for r in self.rules if r.conflicts)
        lines = SNAPSHOT.splitlines()
        self.assertEqual(len(calls), 55)
        offsets = {row["clause"]: 0 for row in data["local"].values()}
        for op, count in {"IsStrict": 2, "LexicallyDeclaredNames": 25, "BoundNames": 19, "VarDeclaredNames": 9}.items():
            self.assertEqual([c["name"] for c in calls].count(op), count)
            self.assertEqual(source_map.uses(self.index, op).count("ScopeEarlyErrors."), count)
            wrong = replace(self.interfaces[op], result="String")
            with self.assertRaisesRegex(ValueError, "scope early error contract"):
                source_map.scope_calls(owner, SNAPSHOT, data["local"], {**self.interfaces, op: wrong}, offsets)
        for call in calls:
            a, b = call["columns"]
            self.assertEqual(lines[call["line"] - 1][a-1:b-1], call["text"])
            if call["name"] == "IsStrict":
                arg, = call["arguments"]
                self.assertEqual(arg["text"], "this production")
                self.assertEqual(arg["inferred"], {"block": "Block", "cases": "SwitchStatement"}[call["group"]])
            else:
                self.assertEqual(call["receiver"]["text"], "|" + call["receiver"]["inferred"] + "|")
        refs = [dict(c, upstream=c["line"]) for c in calls]
        index = {"rules": [], "scope_errors": dict(data, origins=data["local"], calls=refs)}
        source_map.verify_upstream(json.loads(json.dumps(index)), SNAPSHOT)
        with self.assertRaisesRegex(ValueError, "locations"):
            source_map.verify_upstream(index, "\n" + SNAPSHOT)
        for key, bad in (("name", "VarScopedDeclarations"), ("text", ""), ("upstream", 1), ("columns", [1, 2]),
                         ("test", "variable"), ("receiver", {"text": "|CaseBlock|"})):
            changed = json.loads(json.dumps(index))
            changed["scope_errors"]["calls"][0][key] = bad
            with self.assertRaisesRegex(ValueError, "scope early error call"):
                source_map.verify_upstream(changed, SNAPSHOT)

    def test_older_scope_exception_requires_an_exact_second_rule(self):
        # ES2025 puts the exceptions in separate annexes. The older
        # main check alone is insufficient evidence for a web rule.
        import early_lists
        g = conflict_schema
        clause = g.BLOCK
        section = clauses(SNAPSHOT)[clause]
        current, = early_lists.groups(SNAPSHOT, clause, section, detailed=True)
        test, = [i for i in current.items if "duplicate entries" in i.text]
        rule = "It is a Syntax Error if the LexicallyDeclaredNames of |StatementList| contains any duplicate entries."
        old = replace(current, items=(replace(test, text=rule), current.items[1]))
        site = g.SITES[clause, old.production.text]
        self.assertEqual(g.read(site, g.DUPLICATE, test, False), g.read(site, g.DUPLICATE, old.items[0], True))
        annex = f"""<emu-annex id="sec-block-duplicates-allowed-static-semantics">
          <h1>Changes to Block Static Semantics: Early Errors</h1>
          <p>The rules for the following production in <emu-xref href="#{clause}"></emu-xref> are modified with the addition of the <ins>highlighted</ins> text:</p>
          <emu-grammar>{old.production.text}</emu-grammar>
          <ul>
            <li>{rule[:-1]}<ins>, unless IsStrict(this production) is *false* and the duplicate entries are only bound by FunctionDeclarations</ins>.</li>
            <li>{old.items[1].text}</li>
          </ul>
        </emu-annex>"""
        self.assertEqual(g.annex(annex, clause, old), [1, 8])
        for before, after in (("*false*", "*true*"), ("FunctionDeclarations", "HoistableDeclarations"),
                              (clause, g.SWITCH), ("VarDeclaredNames", "BoundNames"), ("</ul>", "</ul><p>More</p>")):
            with self.assertRaisesRegex(ValueError, "web alternative"):
                g.annex(annex.replace(before, after), clause, old)
        with self.assertRaisesRegex(ValueError, "expected one"):
            g.annex(annex + annex, clause, old)

    def test_scope_conditions_drive_the_generated_code(self):
        g, m = conflict_schema, conflict_model
        groups, _ = g.source(SNAPSHOT)
        original = m.definitions(groups)
        for clause, name, before, after, emitted in (
            (g.BLOCK, "block", "production) is *false*", "production) is *true*", "web && Strict::is_strict"),
            (g.EACH, "each", '*"let"*', '*"other"*', 'ascii("other")'),
            (g.SCRIPT, "script", "contains any duplicate", "does not contain any duplicate", "! Early::duplicates"),
            (g.TRY, "handler", "contains any duplicate", "does not contain any duplicate", "! Early::duplicates"),
        ):
            section = clauses(SNAPSHOT)[clause]
            self.assertIn(before, section)
            changed = SNAPSHOT.replace(section, section.replace(before, after, 1))
            tests, _ = g.source(changed)
            code = m.definitions(tests)
            self.assertEqual([k for k in code if code[k] != original[k]], [name])
            self.assertIn(emitted, code[name])

    def test_scope_conditions_require_the_production_and_both_exceptions(self):
        g = conflict_schema
        for clause, before, after in (
            (g.BLOCK, "FunctionDeclarations", "HoistableDeclarations"),
            (g.BLOCK, "<ul normative-optional>", "<ul>"),
            (g.SWITCH, g.WEB, g.CATCH),
            (g.SWITCH, "this production", "|CaseBlock|"),
            (g.TRY, g.CATCH, g.WEB),
            (g.TRY, g.SIMPLE, g.SIMPLE.replace("BindingIdentifier", "BindingPattern")),
            (g.TRY, "also occurs", "does not occur"),
            (g.LOOP, "VarDeclaredNames of |Statement|", "LexicallyDeclaredNames of |Statement|"),
            (g.EACH, "|ForDeclaration| contains", "|ForBinding| contains"),
            (g.SCRIPT, "Script : ScriptBody", "ScriptBody : Script"),
            (g.STATIC, "LexicallyDeclaredNames of |ClassStaticBlockStatementList|", "BoundNames of |ClassBody|"),
            (g.MODULE, "VarDeclaredNames of |ModuleItemList|", "VarDeclaredNames of |ModuleBody|"),
        ):
            section = clauses(SNAPSHOT)[clause]
            self.assertIn(before, section)
            with self.subTest(clause=clause, text=before), self.assertRaises(ValueError):
                g.source(SNAPSHOT.replace(section, section.replace(before, after, 1)))
        section = clauses(SNAPSHOT)[g.TRY]
        first, second, rest = section.split("<li>")[1:]
        prefix = section.partition("<li>")[0]
        for items in ([first, first, second, rest], [second, first, rest], [first, rest]):
            with self.assertRaises(ValueError):
                g.source(SNAPSHOT.replace(section, prefix + "".join("<li>" + t for t in items)))

    def test_scope_routes_and_domains(self):
        g = scope_grammar
        rules = [r for r in self.rules if r.clause in g.METHOD]
        rows = self.index["scopes"]["rows"]
        self.assertEqual((len(g.SHAPES), len(rows), len(rules), len(g.EXPLICIT)), (41, 114, 147, 222))
        counts = {}
        for op in g.OPS:
            selected = [r for r in rows if r["node"] in g.DOMAIN[op]]
            methods = [r["methods"][op] for r in selected if op in r["methods"]]
            counts[op] = (sum("rule" in m for m in methods), sum("delegate" in m for m in methods),
                          len(selected) - len(methods))
            self.assertEqual({m["rule"] for m in methods if "rule" in m},
                             {r.name for r in rules if g.METHOD[r.clause] == op})
        self.assertEqual(counts, {g.LN: (29, 15, 1), g.LD: (35, 17, 1), g.VN: (69, 34, 1), g.VD: (71, 35, 0),
                                  g.TLN: (3, 1, 0), g.TLD: (3, 1, 0), g.TVN: (6, 2, 13), g.TVD: (6, 2, 13)})
        show = lambda n: explain(n, self.rules, CORRECTIONS, self.generated)
        for name in ("Module[0,0].VarDeclaredNames", "Module[0,0].LexicallyDeclaredNames",
                     "Block[0,0].LexicallyScopedDeclarations", "Statement[0,0].TopLevelVarDeclaredNames"):
            self.assertIn("No explicit definition", show(name))
        self.assertIn("Implicit delegation to |LabelledStatement|", show("Statement[10,0].TopLevelVarDeclaredNames"))
        self.assertIn("Implicit delegation to |StatementList|", show("Block[0,1].LexicallyScopedDeclarations"))
        self.assertIn("lex_names_block_0_0", show("Block[0,0].LexicallyDeclaredNames"))
        self.assertIn("var_names_for_statement_0_0", show("ForStatement[0,7].VarDeclaredNames"))
        self.assertEqual(show(g.TVN).count("scope_rules.hthr:"), 6)
        for malformed in (rules[:-1], rules + rules[:1]):
            with self.assertRaises(ValueError):
                scope_model.dispatch(malformed)

    def test_scope_grammar_and_inline_productions(self):
        g = scope_grammar
        for name, i in (("Statement", 10), ("IfStatement", 1), ("ForInOfStatement", 7), ("CaseBlock", 1)):
            rhs = g.SHAPES[name][i]
            self.assertIn(rhs, SNAPSHOT)
            with self.assertRaises(ValueError):
                g.source(SNAPSHOT.replace(rhs, rhs + " EmptyStatement"))
        # Annex B has distinct additional alternatives. A duplicate
        # *before* the annex boundary would be a different grammar.
        extra = '<emu-grammar type="definition">\nIfStatement[Yield, Await, Return] :\n  Test\n</emu-grammar>'
        self.assertEqual(g.source(SNAPSHOT + '\n<emu-annex id="x">\n' + extra), g.source(SNAPSHOT))
        with self.assertRaises(ValueError):
            g.source(SNAPSHOT + "\n" + extra)
        for tag in g.TESTS:
            with self.assertRaisesRegex(ValueError, "unsupported grammar or algorithm markup"):
                read_algorithms(SNAPSHOT.replace(tag, tag.replace(" : ", " :: ")),
                                headers={}, productions=g.PRODUCTIONS)
        with self.assertRaises(ValueError):
            read_algorithms(SNAPSHOT.replace("return the LexicallyDeclaredNames of |LabelledStatement|.",
                                            "return <emu-alg>text</emu-alg>."),
                            headers={}, productions=g.PRODUCTIONS)

    def test_scope_optionals_use_the_original_ordinal(self):
        g, m, r = scope_grammar, scope_model, scope_steps.Ref
        block = self.named["CaseBlock[1,0].LexicallyDeclaredNames"]
        alts = g.GROUPS[g.LN][block.production]
        a, d, b = r("CaseClauses", 1), r("DefaultClause"), r("CaseClauses", 2)
        self.assertEqual([m.slots(alt) for alt in alts], [(d,), (d, b), (a, d), (a, d, b)])
        emitted = self.generated[m.OUTPUT]
        self.assertIn("lex_names_case_block_1_0(None, x, Some(y))", emitted)
        self.assertIn("lex_names_case_block_1_0(Some(x), y, None)", emitted)
        original = m.read(block)[0]
        for i, old, new in ((0, "of the first", "of the second"), (0, "of the first ", "of "),
                            (1, "_names1_", "_x_"), (3, "the second ", "the third "),
                            (4, "a new empty List", "the LexicallyDeclaredNames of the second |CaseClauses|"),
                            (5, "_names3_", "_names2_")):
            steps = list(block.steps)
            self.assertIn(old, steps[i])
            steps[i] = steps[i].replace(old, new)
            with self.assertRaises(ValueError):
                m.read(replace(block, steps=tuple(steps)))
        # A legal reordering must change the generated program.
        order = "1. Return the list-concatenation of _names3_, _names2_, and _names1_."
        changed = m.read(replace(block, steps=(*block.steps[:-1], order)))[0]
        self.assertNotEqual(original.emit(), changed.emit())
        self.assertTrue(changed.body.startswith("(match z"))

    def test_scope_type_and_reachability_checks(self):
        read = scope_model.read
        for name, steps in (
            ("IfStatement[0,0].VarDeclaredNames", ("1. Return the VarDeclaredNames of |Statement|.",)),
            ("StatementListItem[0,0].TopLevelVarDeclaredNames",
             ("1. Return the TopLevelVarDeclaredNames of |Statement|.",)),
            ("StatementListItem[1,0].TopLevelVarDeclaredNames",
             ("1. Return the BoundNames of |HoistableDeclaration|.",)),
            ("StatementListItem[1,0].LexicallyDeclaredNames",
             ("1. Return the LexicallyScopedDeclarations of |Declaration|.",)),
            ("StatementListItem[1,0].LexicallyScopedDeclarations", ("1. Return « |LexicalDeclaration| ».",)),
            ("ExportDeclaration[3,0].LexicallyScopedDeclarations",
             ("1. Return a List whose sole element is this |ExportDeclaration|.",)),
            ("VariableDeclarationList[0,0].VarScopedDeclarations",
             ("1. Let _x_ be « |VariableDeclaration| ».", "1. Return a new empty List.")),
            ("LabelledItem[1,0].VarScopedDeclarations", ("1. Return a new empty List.",) * 2),
            ("StatementListItem[0,0].LexicallyDeclaredNames",
             ("1. If |Statement| is <emu-grammar>Declaration : HoistableDeclaration</emu-grammar>, then",
              "  1. Return a new empty List.", "1. Return a new empty List.")),
        ):
            with self.subTest(name=name), self.assertRaises(ValueError):
                read(replace(self.named[name], steps=steps))

    def test_scope_tree_specializes_optional_children(self):
        g = scope_grammar
        rule = self.named["CaseClause[0,0].LexicallyDeclaredNames"]
        missing, present = g.GROUPS[g.LN][rule.production]
        child = {"name": "StatementList", "ordinal": None, "flags": [], "hasArticle": False}
        call = {"InvokeSyntaxDirectedOperationExpression": {
            "base": {"NonterminalLiteral": child}, "args": [], "prefix": "the",
            "name": g.LN, "tag": {"None": {}}}}
        cond = {"PredicateCondition": {"expr": {"NonterminalLiteral": dict(child, hasArticle=True)},
                                       "negation": False, "op": {"Present": {}}}}
        test = {"IfStep": {"cond": cond, "thenStep": {"ReturnStep": {"expr": call}}, "elseStep": None}}
        other = {"ReturnStep": {"expr": {"ListExpression": {"form": {
            "EmptyList": {"isNewUsed": True, "typeDesc": None}}}}}}
        steps = [{"SubStep": {"directive": None, "step": s}} for s in (test, other)]
        obj = {"body": {"BlockStep": {"block": {"StepBlock": {"steps": steps}}}}}
        self.assertIn("case_clause_0_0(None) = []", scope_tree.witness(rule, missing, obj))
        self.assertIn("case_clause_0_0(Some(x)) = x.ordinary.lexical.names",
                      scope_tree.witness(rule, present, obj))
        cond["PredicateCondition"]["negation"] = True
        for alt in (missing, present):
            with self.assertRaises(ValueError):
                scope_tree.witness(rule, alt, obj)

        block = self.named["CaseBlock[1,0].LexicallyDeclaredNames"]
        first, last = (scope_steps.Ref("CaseClauses", i) for i in (1, 2))
        self.assertEqual([(scope_tree.present(a, first), scope_tree.present(a, last))
                          for a in g.GROUPS[g.LN][block.production]],
                         [(False, False), (False, True), (True, False), (True, True)])

    def test_scope_tree_order_and_receiver(self):
        rule = self.named["IfStatement[0,0].VarDeclaredNames"]
        alt, = scope_grammar.GROUPS[scope_grammar.VN][rule.production]

        def call(i):
            node = {"ordinal": i, "name": "Statement", "flags": [], "hasArticle": True}
            return {"InvokeSyntaxDirectedOperationExpression": {
                "base": {"NonterminalLiteral": node}, "args": [], "prefix": "the",
                "name": scope_grammar.VN, "tag": {"None": {}}}}

        def expression(xs):
            return {"body": {"ReturnStep": {"expr": {"ListConcatExpression": {"exprs": xs}}}}}

        proof = scope_tree.witness(rule, alt, expression([call(1), call(2)]))
        self.assertIn("x.variable().names ++ y.variable().names", proof)
        for indices in ((2, 1), (1, 1), (1, True), (None, 2), (1, 2, 1)):
            with self.assertRaises(ValueError):
                scope_tree.witness(rule, alt, expression(list(map(call, indices))))
        guard = {"ProductionCondition": {"ntLiteral": {"NonterminalLiteral": {
            "ordinal": None, "name": "Statement", "flags": [], "hasArticle": False}},
                                         "lhsName": "Declaration", "rhsName": "HoistableDeclaration"}}
        with self.assertRaises(ValueError):
            scope_tree.condition(guard)

    def test_scope_tree_pins_the_export_guard_and_reads_the_fallback(self):
        g = scope_grammar
        rule = self.named["ModuleItem[1,0].VarScopedDeclarations"]
        alt, = g.GROUPS[g.VD][rule.production]
        sentence = rule.steps[0][3:]
        empty = {"ListExpression": {"form": {"EmptyList": {"isNewUsed": True, "typeDesc": None}}}}

        def parsed(line, rest=empty):
            test = {"YetStep": {"expr": {"YetExpression": {"str": line, "block": None}}}}
            subs = [{"SubStep": {"directive": None, "step": step}}
                    for step in (test, {"ReturnStep": {"expr": rest}})]
            return {"body": {"BlockStep": {"block": {"StepBlock": {"steps": subs}}}}}

        self.assertIn("query(value).declarations", scope_tree.witness(rule, alt, parsed(sentence), [sentence]))
        self.assertEqual(syntax_trees.structured_part(rule, [sentence]).steps, rule.steps[1:])
        for line in (sentence.replace("VariableStatement", "Declaration"), sentence.replace("is ", "is not ")):
            with self.assertRaises(ValueError):
                scope_tree.witness(rule, alt, parsed(line), [line])
        with self.assertRaises(ValueError):
            scope_tree.witness(rule, alt, parsed(sentence), [])
        with self.assertRaises(ValueError):
            scope_tree.witness(rule, alt, parsed(sentence, {"ListExpression": {"form": {
                "EmptyList": {"isNewUsed": False, "typeDesc": None}}}}), [sentence])
        with self.assertRaises(ValueError):
            scope_tree.witness(rule, replace(alt, index=2), parsed(sentence), [sentence])

    def test_declaration_parts_consume_the_exact_immediate_child(self):
        g = part_grammar
        rules = [a for a in self.rules if a.clause == g.CLAUSE]
        rows = self.index["parts"]["rows"]
        self.assertEqual((len(rules), len(rows), len(g.EXPLICIT)), (6, 7, 6))
        self.assertEqual({part_model.read(a)[0].child for a in rules}, set(part_model.CASES))
        sites = [row["methods"][g.OP] for row in rows]
        self.assertEqual({s["rule"] for s in sites if "rule" in s}, {r.name for r in rules})
        self.assertEqual([s for s in sites if "delegate" in s], [
            {"target": "Declaration[0,0].DeclarationPart", "delegate": "HoistableDeclaration"}])
        self.assertIn("implicit DeclarationPart of |HoistableDeclaration|", source_map.uses(self.index, g.OP))
        show = lambda name: explain(name, self.rules, CORRECTIONS, self.generated)
        self.assertEqual(show(g.OP).count("part_rules.hthr:"), 6)
        self.assertIn("DeclareHoistable(x) => hoistable(x)", show("Declaration[0,0].DeclarationPart"))
        for malformed in (rules[:-1], rules + rules[:1]):
            with self.assertRaises(ValueError):
                part_model.dispatch(malformed)
        rule = self.named["Declaration[1,0].DeclarationPart"]
        for steps in (("1. Return |LexicalDeclaration|.",), ("1. Return |Declaration|.",),
                      ("1. Return the |ClassDeclaration|.",), rule.steps * 2):
            with self.assertRaises(ValueError):
                part_model.read(replace(rule, steps=steps))
        for rhs in g.SHAPES["Declaration"]:
            self.assertIn(rhs, SNAPSHOT)
            with self.assertRaises(ValueError):
                g.source(SNAPSHOT.replace(rhs, "Statement"))

    def test_declaration_part_tree_requires_exact_witness_coverage(self):
        g = part_grammar
        rule = self.named["Declaration[1,0].DeclarationPart"]
        family = syntax_families.BY_METHOD[g.OP]
        evidence = syntax_trees.Evidence(family)
        alt, = g.GROUPS[rule.production]
        head = {"target": {"Target": {"lhsName": alt.node, "idx": 1, "subIdx": 0}},
                "methodName": g.OP, "isStatic": True, "withParams": [], "retTy": "a Parse Node"}
        nt = {"name": "ClassDeclaration", "ordinal": None, "flags": [], "hasArticle": False}

        def tree(h, n):
            return {"head": {"SyntaxDirectedOperationHead": h},
                    "body": {"ReturnStep": {"expr": {"NonterminalLiteral": n}}}}

        evidence.add(rule.name, tree(head, nt))
        for wrong in (head, dict(head, retTy="a String"), dict(head, isStatic=False), dict(head, withParams=["n"])):
            with self.assertRaises(ValueError):
                evidence.add(rule.name, tree(wrong, nt))
        for data in (dict(nt, name="LexicalDeclaration"), dict(nt, flags=["x"]), dict(nt, ordinal=2)):
            with self.assertRaises(ValueError):
                part_tree.witness(rule, alt, tree(head, data))
        with self.assertRaises(ValueError):
            evidence.finish(False)
        with self.assertRaises(ValueError):
            evidence.compare(rule, lambda *_: ["unknown"], False)
        evidence = syntax_trees.Evidence(family)
        evidence.add(rule.name, tree(head, nt))
        evidence.compare(rule, lambda *_: [], False)
        self.assertIn("Part::declaration_1_0(x) = Class(x)", evidence.proofs[rule.name])
        with self.assertRaises(ValueError):
            evidence.compare(rule, lambda *_: [], False)

    def test_constant_declaration_domain_and_chains(self):
        g = constant_grammar
        rules = [r for r in self.rules if r.clause == g.CLAUSE]
        self.assertEqual((len(rules), len(g.EXPLICIT), len(g.SHAPES)), (6, 16, 10))
        index = self.index["constants"]
        rows = index["rows"]
        self.assertEqual(index["origins"], json.loads(self.declarations)["constant_grammar"])
        self.assertEqual(len(rows), 28)
        sites = [r["methods"][g.OP] for r in rows if r["methods"]]
        self.assertEqual(len({s["target"] for s in sites}), 26)
        self.assertEqual({s["rule"] for s in sites if "rule" in s}, {r.name for r in rules})
        uses = source_map.uses(self.index, g.OP)
        self.assertEqual(uses.count("implicit IsConstantDeclaration of"), 10)
        self.assertIn("IsConstantDeclaration of |LetOrConst|", uses)
        show = lambda n: explain(n, self.rules, CORRECTIONS, self.generated)
        self.assertEqual(show(g.OP).count("constant_rules.hthr:"), 6)
        page = catalogue.render(self.index)
        local = SNAPSHOT.splitlines()
        missing = set()
        for row in rows:
            node, i, sub = row["node"], row["index"], row["sub"]
            target = f"{node}[{i},{sub}].{g.OP}"
            self.assertEqual(unescape(local[row["line"] - 1].strip()), g.SHAPES[node][i])
            self.assertIn(f"constant_declarations.hthr#L{row['generated'][0]['start']}-", page)
            if not row["methods"]:
                missing.add((node, i, sub))
                self.assertIn("No explicit definition", show(target))
            elif "delegate" in (site := row["methods"][g.OP]):
                self.assertIn(f"Implicit delegation to |{site['delegate']}|", show(target))
                self.assertIn(target, uses)
            else:
                self.assertEqual(show(target), show(site["rule"]))
        self.assertEqual(missing, {("ExportDeclaration", 0, 1), ("ExportDeclaration", 2, 0)})
        for malformed in (rules[:-1], rules + rules[:1]):
            with self.assertRaises(ValueError):
                constant_model.dispatch(malformed)
        local = {"origins": g.source(SNAPSHOT)[1], "rows": [dict(row, upstream=row["line"]) for row in rows]}
        example = {"constants": local, "rules": []}
        source_map.verify_upstream(example, SNAPSHOT)
        next(row for row in local["rows"] if not row["methods"])["methods"] = rows[0]["methods"]
        with self.assertRaisesRegex(ValueError, "wrong upstream constants alternative"):
            source_map.verify_upstream(example, SNAPSHOT)

    def test_expression_target_groups_and_child_types(self):
        g, m = expression_grammar, expression_model
        family = syntax_families.BY_METHOD[g.HAS]
        rules = [r for r in self.rules if r.clause in g.METHOD]
        self.assertEqual((len(rules), sum(len(r.steps) for r in rules), len(g.EXPLICIT)), (23, 34, 29))
        self.assertEqual(self.generated[m.OUTPUT].split("import self::expression_rules;\n\n")[1],
                         m.dispatch(rules[::-1]) + "\n")
        rows = family.routes()
        self.assertEqual(sum(not sites for _, sites in rows), 4)
        self.assertEqual(sum("delegate" in s for _, sites in rows for s in sites.values()), 20)
        for alt, sites in rows:
            if not sites:
                self.assertIn(alt.node, ("LiteralPropertyName", "ComputedPropertyName"))
                continue
            self.assertEqual(set(sites), {g.KEY if alt.node == "PropertyName" else g.HAS})
            edge = sites[alt.method]
            if alt.node == "BindingElement" and alt.index == 1:
                self.assertEqual("rule" in edge, bool(alt.sub))
            if alt.node == "ArrayBindingPattern" and alt.index == 2:
                self.assertEqual(edge["rule"], f"ArrayBindingPattern[2,{alt.sub % 2}].ContainsExpression")
            if "delegate" in edge:
                self.assertEqual(alt.children, (edge["delegate"],))
        self.assertEqual(syntax_forms.index()["Keyed"].keep, (0, 1))
        key = syntax_forms.index()["ExpressionKey"]
        self.assertEqual((key.children, key.keep), (("AssignmentExpression",), ()))
        self.assertEqual(key.render((("f", "(", ")"),)), ("[", "f", "(", ")", "]"))
        for node in ("PropertyName", "LiteralPropertyName", "ComputedPropertyName"):
            for rhs in g.SHAPES[node]:
                with self.subTest(node=node, rhs=rhs), self.assertRaises(ValueError):
                    g.source(SNAPSHOT.replace(rhs, "MissingNode"))

    def test_expression_reads_require_the_actual_key_and_refined_parameters(self):
        key = self.named["BindingProperty[1,0].ContainsExpression"]
        arrow = self.named["ArrowParameters[1,0].ContainsExpression"]
        self.assertEqual(expression_model.read(key)[0].deps, ("PropertyName", "BindingElement"))
        self.assertEqual(expression_model.read(arrow)[0].deps, ("ArrowFormalParameters",))
        for rule, old, wrong in (
            (key, "IsComputedPropertyKey", "ContainsExpression"),
            (key, "|PropertyName|", "|BindingElement|"),
            (key, "|BindingElement|", "|BindingPattern|"),
            (key, "If _has_", "If _unknown_"),
            (arrow, "|ArrowFormalParameters|", "|FormalParameters|"),
            (arrow, "of _formals_", "of |ArrowFormalParameters|"),
            (arrow, "of _formals_", "of |CoverParenthesizedExpressionAndArrowParameterList|"),
        ):
            bad = replace(rule, steps=tuple(line.replace(old, wrong) for line in rule.steps))
            with self.subTest(old=old, wrong=wrong), self.assertRaises(ValueError):
                check_rule(bad, self.interfaces)
        renamed = replace(key, steps=tuple(step.replace("_has_", "_other_") for step in key.steps))
        self.assertEqual(emit(key), emit(renamed))
        with self.assertRaisesRegex(ValueError, "incomplete"):
            expression_model.dispatch([r for r in self.rules if r.clause in expression_grammar.METHOD and r != key])

    def test_expression_tree_checks_calls_and_guard_independently(self):
        g, t = expression_grammar, expression_tree
        rule = self.named["BindingProperty[1,0].ContainsExpression"]
        alt = g.EXPLICIT[rule.name]

        def invoke(method, node):
            base = {"NonterminalLiteral": {"name": node, "ordinal": None, "flags": [], "hasArticle": False}}
            return {"InvokeSyntaxDirectedOperationExpression": {
                "base": base, "name": method, "args": [], "prefix": None, "tag": {"None": {}}}}

        def witness(method=g.KEY, child="BindingElement", var="has", test="TrueLiteral", early="TrueLiteral"):
            def variable(name):
                return {"Variable": {"name": name, "nt": None}}

            cond = {"IsAreCondition": {"negation": False, "right": [{test: {}}],
                                       "left": [{"ReferenceExpression": {"ref": variable(var)}}]}}
            steps = [
                {"LetStep": {"variable": variable("has"), "expr": invoke(method, "PropertyName")}},
                {"IfStep": {"cond": cond, "thenStep": {"ReturnStep": {"expr": {early: {}}}}, "elseStep": None}},
                {"ReturnStep": {"expr": invoke(g.HAS, child)}},
            ]
            subs = [{"SubStep": {"directive": None, "step": s}} for s in steps]
            return t.witness(rule, alt, {"body": {"BlockStep": {"block": {"StepBlock": {"steps": subs}}}}})

        self.assertIn("Expressions::binding_property_1_0(computed_test, element_test)", witness())
        for bad in (dict(method=g.HAS), dict(child="PropertyName"), dict(var="missing"),
                    dict(test="FalseLiteral"), dict(early="FalseLiteral")):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                witness(**bad)

    def test_constant_declaration_bodies_and_keyword(self):
        rule = self.named["LexicalDeclaration[0,0].IsConstantDeclaration"]
        child = constant_model.read(rule)[0]
        self.assertEqual(child.child, "LetOrConst")
        for wrong in (("1. Return IsConstantDeclaration of |Declaration|.",),
                      ("1. Return IsConstantDeclaration of |BindingList|.",),
                      ("1. Return *true* or *false*.",), rule.steps * 2):
            with self.assertRaises(ValueError):
                constant_model.read(replace(rule, steps=wrong))
        for schema in (bound_grammar, constant_grammar):
            with self.assertRaisesRegex(ValueError, "LetOrConst"):
                schema.source(SNAPSHOT.replace("`const`", "`let`"))
        self.assertIn("LexDecl(x: LetOrConst, y: BindingList)", self.generated[bound_model.OUTPUT])
        self.assertIn("LexDecl(_, y) => lex_decl_0_0(bindings(y))", self.generated[bound_model.OUTPUT])
        self.assertIn("LexDecl(x, _) => lex_decl_0_0(keyword(x))", self.generated[constant_model.OUTPUT])

    def test_constant_declaration_json_targets_and_children(self):
        g = constant_grammar
        rule = self.named["LexicalDeclaration[0,0].IsConstantDeclaration"]
        alt, = g.GROUPS[rule.production]
        head = {"target": {"Target": {"lhsName": alt.node, "idx": 0, "subIdx": 0}},
                "methodName": g.OP, "isStatic": True, "withParams": [], "retTy": "a Boolean"}
        found = {}
        constant_tree.collect(found, rule.name, {"SyntaxDirectedOperationHead": head}, {})
        for bad in (head, dict(head, retTy="a String"), dict(head, isStatic=False)):
            with self.assertRaises(ValueError):
                constant_tree.collect(found, rule.name, {"SyntaxDirectedOperationHead": bad}, {})
        absent = {"Target": {"lhsName": "ExportDeclaration", "idx": 0, "subIdx": 1}}
        with self.assertRaises(ValueError):
            constant_tree.collect({}, "ExportDeclaration[0,1].IsConstantDeclaration",
                                  {"SyntaxDirectedOperationHead": dict(head, target=absent)}, {})
        node = {"NonterminalLiteral": {"name": "LetOrConst", "ordinal": None, "flags": [], "hasArticle": False}}
        call = {"base": node, "name": g.OP, "args": [], "prefix": None, "tag": {"None": {}}}

        def check(data):
            expr = {"InvokeSyntaxDirectedOperationExpression": data}
            return constant_tree.witness(rule, alt, {"body": {"ReturnStep": {"expr": expr}}})

        self.assertIn("Constant::lex_decl_0_0(b) = b", check(call))
        for bad in (dict(call, name="BoundNames"), dict(call, args=[node]), dict(call, prefix="the")):
            with self.assertRaises(ValueError):
                check(bad)
        for bad in (dict(name="BindingList"), dict(flags=["Yield"]), dict(ordinal=0)):
            with self.assertRaises(ValueError):
                check(dict(call, base={"NonterminalLiteral": {**node["NonterminalLiteral"], **bad}}))

    def test_bound_names_dispatch_and_optional_children(self):
        g = bound_grammar
        rules = [r for r in self.rules if r.clause == g.CLAUSE]
        self.assertEqual((len(rules), len(g.EXPLICIT), len(g.SHAPES)), (51, 64, 48))
        index = self.index["bindings"]
        rows = index["rows"]
        self.assertEqual(index["origins"], json.loads(self.declarations)["bound_grammar"])
        self.assertEqual(len(rows), 113)
        sites = [row["methods"][g.OP] for row in rows]
        self.assertEqual(len({s["target"] for s in sites}), 113)
        self.assertEqual({s["rule"] for s in sites if "rule" in s}, {r.name for r in rules})
        uses = source_map.uses(self.index, g.OP)
        self.assertEqual(uses.count("implicit BoundNames of"), 49)
        show = lambda n: explain(n, self.rules, CORRECTIONS, self.generated)
        self.assertEqual(show(g.OP).count("bound_rules.hthr:"), 51)
        page = catalogue.render(self.index)
        local = SNAPSHOT.splitlines()
        for row, site in zip(rows, sites, strict=True):
            self.assertEqual(unescape(local[row["line"] - 1].strip()), g.SHAPES[row["node"]][row["index"]])
            start = index["origins"][row["node"]][0]
            self.assertIn(f"/spec.html#L{start}-L{row['upstream']})", page)
            self.assertIn(f"bound_names.hthr#L{row['generated'][0]['start']}-", page)
            if "delegate" in site:
                self.assertIn(f"Implicit delegation to |{site['delegate']}|", show(site["target"]))
                self.assertIn(site["target"], uses)
        self.assertIn("to |BindingPropertyList|", show("ObjectBindingPattern[3,0].BoundNames"))
        self.assertIn("the BoundNames of |BindingRestProperty|", show("ObjectBindingPattern[3,1].BoundNames"))
        self.assertEqual(show("ExportDeclaration[0,1].BoundNames"), show("ExportDeclaration[1,0].BoundNames"))
        for sub in range(4):
            text = show(f"ArrayBindingPattern[2,{sub}].BoundNames")
            self.assertEqual("list-concatenation" in text, sub in (1, 3))
        for malformed in (rules[:-1], rules + rules[:1]):
            with self.assertRaises(ValueError):
                bound_model.dispatch(malformed)
        for old, new in (("Elision? BindingRestElement", "Elision BindingRestElement"),
                         ("`{` ImportsList `,` `}`", "`{` ImportsList `}`"),
                         ("BindingRestProperty[?Yield, ?Await]?", "BindingRestProperty[?Yield, ?Await]"),
                         ("[+Default] `class` ClassTail", "`class` ClassTail"),
                         ("BindingIdentifier[~Yield, +Await]", "BindingIdentifier[+Yield, +Await]")):
            with self.subTest(old=old), self.assertRaises(ValueError):
                g.source(SNAPSHOT.replace(old, new))
        local = {"origins": g.source(SNAPSHOT)[1], "rows": [dict(row, upstream=row["line"]) for row in rows]}
        example = {"bindings": local, "rules": []}
        source_map.verify_upstream(example, SNAPSHOT)
        local["rows"][0]["sub"] = 99
        with self.assertRaisesRegex(ValueError, "wrong upstream bindings alternative"):
            source_map.verify_upstream(example, SNAPSHOT)

    def test_bound_names_bindings_and_covered_children(self):
        concat = self.named["FormalParameterList[1,0].BoundNames"]
        covered = self.named["ArrowParameters[1,0].BoundNames"]
        exported = self.named["ExportDeclaration[4,0].BoundNames"]
        self.assertEqual(bound_model.read(concat)[0].deps, ("FormalParameterList", "FormalParameter"))
        self.assertEqual(bound_model.read(covered)[1], {1: {"_formals_": "ArrowFormalParameters"}})
        for rule, old, new in (
            (concat, "|FormalParameterList|", "|BindingList|"),
            (concat, "_names1_ and", "_missing_ and"),
            (concat, "Let _names2_", "Let _names1_"),
            (covered, "the |ArrowFormalParameters|", "the |FormalParameters|"),
            (covered, "of _formals_", "of |ArrowFormalParameters|"),
            (covered, "of _formals_", "of |CoverParenthesizedExpressionAndArrowParameterList|"),
            (exported, "does not include", "includes"),
            (exported, "to _declarationNames_", "to _other_"),
            (exported, "Return _declarationNames_", "Return _other_"),
            (exported, 'append *"\\*default\\*"*', 'append *"await"*'),
        ):
            changed = replace(rule, steps=tuple(line.replace(old, new) for line in rule.steps))
            with self.subTest(rule=rule.name, old=old, new=new), self.assertRaises(ValueError):
                check_rule(changed, self.interfaces)
        renamed = replace(exported, steps=tuple(s.replace("_declarationNames_", "_declNames_") for s in exported.steps))
        self.assertEqual(emit(renamed), emit(exported))
        for extra in (concat.steps[:-1], concat.steps + concat.steps[-1:], (concat.steps[-1],)):
            with self.assertRaises(ValueError):
                bound_model.read(replace(concat, steps=extra))

    def test_bound_names_json_checks_optional_index_and_default_prose(self):
        name = "ExportDeclaration[4,0].BoundNames"
        rule = self.named[name]
        alt, = bound_grammar.GROUPS[rule.production]
        head = {"target": {"Target": {"lhsName": "ExportDeclaration", "idx": 4, "subIdx": 0}},
                "methodName": "BoundNames", "isStatic": True, "withParams": [], "retTy": "a List of Strings"}
        found = {}
        bound_tree.collect(found, name, {"SyntaxDirectedOperationHead": head}, {})
        for bad in (head, dict(head, retTy="a List"), dict(head, withParams=["x"])):
            with self.assertRaises(ValueError):
                bound_tree.collect(found, name, {"SyntaxDirectedOperationHead": bad}, {})
        with self.assertRaises(ValueError):
            bound_tree.collect({}, name.replace("4,0", "4,1"), {"SyntaxDirectedOperationHead": head}, {})
        var = {"Variable": {"name": "declarationNames", "nt": None}}
        node = {"NonterminalLiteral": {"name": "HoistableDeclaration", "ordinal": None,
                                       "flags": [], "hasArticle": False}}
        call = {"InvokeSyntaxDirectedOperationExpression": {
            "base": node, "name": "BoundNames", "args": [], "prefix": "the", "tag": {"None": {}}}}
        guard = rule.steps[1][3:]

        def parsed(sentence):
            steps = [{"LetStep": {"variable": var, "expr": call}},
                     {"YetStep": {"expr": {"YetExpression": {"str": sentence, "block": None}}}},
                     {"ReturnStep": {"expr": {"ReferenceExpression": {"ref": var}}}}]
            subs = [{"SubStep": {"directive": None, "step": step}} for step in steps]
            return {"body": {"BlockStep": {"block": {"StepBlock": {"steps": subs}}}}}

        proof = bound_tree.witness(rule, alt, parsed(guard), [guard])
        self.assertIn("mem_dec(", proof)
        self.assertNotIn("append_missing", proof)
        with self.assertRaisesRegex(ValueError, "inputs or prose"):
            bound_tree.witness(rule, alt, parsed(guard), [])
        for wrong in (guard.replace("not ", ""), guard.replace("to _declarationNames_", "to _other_")):
            with self.assertRaisesRegex(ValueError, "changed export default"):
                bound_tree.witness(rule, alt, parsed(wrong), [wrong])

    def test_draft_bound_names_checks_the_additional_group(self):
        group = """<emu-grammar>
          UsingDeclaration :
            `using` BindingList `;`
          AwaitUsingDeclaration :
            CoverAwaitExpressionAndAwaitUsingDeclarationHead BindingList `;`
        </emu-grammar>
        <emu-alg>
          1. Return the BoundNames of |BindingList|.
        </emu-alg>"""
        self.assertTrue(bound_draft.extension(group))
        constant = group.replace("the BoundNames of |BindingList|", "*true*")
        self.assertTrue(bound_draft.extension(constant, constant_grammar.OP))
        with self.assertRaisesRegex(ValueError, "IsConstantDeclaration"):
            bound_draft.extension(constant.replace("*true*", "*false*"), constant_grammar.OP)
        self.assertFalse(bound_draft.extension(clauses(SNAPSHOT)[bound_grammar.CLAUSE]))
        for wrong in (group + group, group.replace("|BindingList|", "|Identifier|")):
            with self.assertRaises(ValueError):
                bound_draft.extension(wrong)
        with self.assertRaises(ValueError):
            bound_draft.check(SNAPSHOT)

    def test_parameter_grammar_covers_explicit_and_implicit_targets(self):
        g = parameter_grammar
        blocks = [r for r in self.rules if r.clause in g.METHOD]
        self.assertEqual((len(blocks), len(g.EXPLICIT)), (26, 27))
        self.assertEqual(set(g.SHAPES), parameter_model.NODES.keys())
        self.assertEqual(len({r.name for r in blocks}), 26)
        show = lambda n: explain(n, self.rules, CORRECTIONS, self.generated)
        self.assertEqual(show("ExpectedArgumentCount").count("parameter_rules.hthr:"), 8)
        self.assertEqual(show("FormalParameters[0,0].ExpectedArgumentCount"),
                         show("FormalParameters[1,0].ExpectedArgumentCount"))
        self.assertIn("FormalParameters : [empty] / FunctionRestParameter", show("ExpectedArgumentCount"))
        # Even a production with one child may have a specific definition.
        branches = {(b.op, b.alt): b for b, _ in map(parameter_model.read, blocks)}
        for index, explicit in enumerate([True, True, False, False, True]):
            alt = g.Alternative(g.FORMALS, index)
            name, deps = parameter_model.resolve(branches, g.COUNT, alt)
            self.assertEqual(bool(name), explicit)
            if not explicit:
                self.assertEqual(deps, [parameter_model.Dependency(g.LIST, g.COUNT)])
        with self.assertRaises(ValueError):
            parameter_model.dispatch(blocks[:-1])
        with self.assertRaises(ValueError):
            parameter_model.dispatch(blocks + blocks[:1])
        excerpt = g.excerpt(SNAPSHOT)
        for old, new in (
            (" Initializer[+In, ?Yield, ?Await]?", " Initializer[+In, ?Yield, ?Await]"),
            ("FormalParameterList[?Yield, ?Await] `,`", "FormalParameterList[?Yield, ?Await] `;`"),
            ("`(` UniqueFormalParameters", "`(` FormalParameters"),
            ("[no LineTerminator here] ArrowFormalParameters", "ArrowFormalParameters"),
            ("BindingIdentifier[?Yield, +Await]", "BindingIdentifier[?Yield, ~Await]"),
            ("exactly one nonterminal", "one or more nonterminals"),
            ("sole right-hand side", "first right-hand side"),
        ):
            with self.subTest(old=old), self.assertRaises(ValueError):
                g.excerpt(excerpt.replace(old, new))
        with self.assertRaises(ValueError):
            g.excerpt(excerpt + excerpt)

    def test_parameter_links_include_chain_defaults_without_counting_extra_steps(self):
        grammar = self.index["parameters"]
        rows = grammar["rows"]
        self.assertEqual(len(rows), 21)
        entries = [site for row in rows for site in row["methods"].values()]
        self.assertEqual(len({s["target"] for s in entries}), 42)
        self.assertEqual(sum("delegate" in s for s in entries), 15)
        self.assertEqual(len({s["rule"] for s in entries if "rule" in s}), 26)
        page = catalogue.render(self.index)
        for row in rows:
            start = grammar["origins"][row["node"]][0]
            self.assertIn(f"/spec.html#L{start}-L{row['upstream']})", page)
            self.assertIn(f"parameter_lists.hthr#L{row['generated'][0]['start']}-", page)
            for method, site in row["methods"].items():
                if "delegate" in site:
                    text = explain(site["target"], self.rules, CORRECTIONS, self.generated)
                    self.assertIn(f"Implicit delegation to |{site['delegate']}|", text)
                    self.assertIn(site["target"], source_map.uses(self.index, method))
        self.assertIn("FormalParameters[3,0].ExpectedArgumentCount",
                      source_map.uses(self.index, "ExpectedArgumentCount"))

    def test_parameter_calls_are_scoped_to_the_actual_production(self):
        g = parameter_grammar
        r = self.named["FormalParameterList[1,0].ExpectedArgumentCount"]
        case, after = parameter_model.read(r)
        self.assertEqual(after, {1: {"_count_": "Index"}})
        self.assertEqual(case.deps, (parameter_model.Dependency(g.LIST, g.COUNT),
                                    parameter_model.Dependency(g.LIST, g.HAS),
                                    parameter_model.Dependency(g.PARAM, g.HAS)))
        checked = check_rule(r, self.interfaces)
        self.assertEqual([entry["receiver"]["inferred"] for _, entry in checked[(2,)][1]],
                         [g.LIST, g.PARAM])
        cover = self.named["ArrowParameters[1,0].ExpectedArgumentCount"]
        self.assertEqual(parameter_model.read(cover)[1], {1: {"_formals_": g.HEAD}})
        for rule, old, wrong in (
            (r, "the ExpectedArgumentCount of |FormalParameterList|", "the ExpectedArgumentCount of |FormalParameter|"),
            (r, "HasInitializer of |FormalParameter|", "HasInitializer of |BindingElement|"),
            (r, "HasInitializer of", "the ExpectedArgumentCount of"),
            (r, " + 1.", " + _other_."),
            (r, "return _count_", "return _other_"),
            (cover, "|ArrowFormalParameters|", "|AsyncArrowHead|"),
            (cover, "of _formals_", "of |ArrowFormalParameters|"),
            (cover, "of _formals_", "of |CoverParenthesizedExpressionAndArrowParameterList|"),
        ):
            bad = replace(rule, steps=tuple(line.replace(old, wrong) for line in rule.steps))
            with self.subTest(rule=rule.name, old=old, wrong=wrong), self.assertRaises(ValueError):
                check_rule(bad, self.interfaces)
        renamed = replace(r, steps=tuple(s.replace("_count_", "_n_") for s in r.steps))
        self.assertEqual(emit(renamed), emit(r))

    def test_parameter_tree_checks_the_cover_and_resolves_the_numbered_target(self):
        g = parameter_grammar
        r = self.named["ArrowParameters[1,0].ExpectedArgumentCount"]
        alt = g.Alternative(g.ARROW, 1)
        head = {"target": {"Target": {"lhsName": g.ARROW, "idx": 1, "subIdx": 0}},
                "methodName": g.COUNT, "isStatic": True, "withParams": [], "retTy": "a math value"}

        def node(name):
            return {"NonterminalLiteral": {"name": name, "ordinal": None, "flags": [], "hasArticle": False}}

        def tree(refined=g.HEAD, op=g.COUNT, args=None, value="f"):
            var = {"Variable": {"name": "f", "nt": None}}
            cover = {"CoveredByExpression": {"code": node("CoverParenthesizedExpressionAndArrowParameterList"),
                                             "rule": node(refined)}}
            call = {"InvokeSyntaxDirectedOperationExpression": {
                "base": {"ReferenceExpression": {"ref": {"Variable": {"name": value, "nt": None}}}},
                "name": op, "args": [] if args is None else args, "prefix": "the", "tag": {"None": {}}}}
            steps = [{"LetStep": {"variable": var, "expr": cover}}, {"ReturnStep": {"expr": call}}]
            subs = [{"SubStep": {"directive": None, "step": step}} for step in steps]
            return {"body": {"BlockStep": {"block": {"StepBlock": {"steps": subs}}}}}

        found = {}
        parameter_tree.collect(found, r.name, {"SyntaxDirectedOperationHead": head}, tree())
        self.assertIn("Parameters::count_arrow_1_0", parameter_tree.witness(r, alt, found[g.COUNT, alt]))
        with self.assertRaises(ValueError):
            parameter_tree.collect(found, r.name, {"SyntaxDirectedOperationHead": head}, tree())
        for data in (dict(head, isStatic=False), dict(head, retTy="a Boolean"),
                     dict(head, target={"Target": {"lhsName": g.ARROW, "idx": 0, "subIdx": 0}})):
            with self.assertRaises(ValueError):
                parameter_tree.collect({}, r.name, {"SyntaxDirectedOperationHead": data}, tree())
        for changed in (tree(refined=g.ASYNC_HEAD), tree(op=g.HAS), tree(args=[node(g.HEAD)]), tree(value="other")):
            with self.assertRaises((KeyError, ValueError)):
                parameter_tree.witness(r, alt, changed)

    def test_function_setters_require_the_asserted_target_and_a_complete_fresh_write(self):
        verify({FUNCTION_PROPERTIES: self.generated[FUNCTION_PROPERTIES]})
        for name, key, path in (("SetFunctionLength", "length", (2,)), ("SetFunctionName", "name", (6,))):
            r = self.named[name]
            checked = check_rule(r, self.interfaces)
            self.assertEqual(checked[(1,)][0][0], "assertion")
            (_, call), = checked[path][1]
            self.assertEqual((call["marker"], call["normal_from"]), ("!", [(1,)]))
            self.assertIn("FunctionInfo::install", call["normal"])
            self.assertEqual([a["inferred"] for a in call["arguments"]], ["Function", "String", "Descriptor"])
            for old, wrong in (("extensible", "inextensible"), ("does not have", "has"), (f'*"{key}"* own', '*"a"* own'),
                               ("! Define", "? Define"), (f'(_F_, *"{key}"*', '(_F_, *"other"*'),
                               ("[[Writable]]", "[[Enumerable]]"), ("~unused~", "_F_")):
                changed = replace(r, steps=tuple(s.replace(old, wrong) for s in r.steps))
                with self.subTest(op=name, old=old):
                    self.assertNotEqual(r.steps, changed.steps)
                    with self.assertRaises(ValueError):
                        emit(changed)
                    with self.assertRaises(ValueError):
                        check_rule(changed, self.interfaces)
            flags = replace(r, steps=tuple(s.replace("[[Configurable]]: *true*", "[[Configurable]]: *false*")
                                           for s in r.steps))
            self.assertIn(", false, false, false)", emit(flags)[0])
        r = self.named["SetFunctionLength"]
        self.assertEqual(self.interfaces[r.name].inputs[1], "FunctionLength")
        broad = r.header.replace("a non-negative integer or +&infin;", "a math value")
        self.assertIn("positive infinity", check_header(r, broad))
        with self.assertRaises(ValueError):
            check_header(r, broad, strict=True)
        for value in ("_length_", "𝔽(_F_)", "𝔽(0)"):
            changed = replace(r, steps=tuple(s.replace("𝔽(_length_)", value) for s in r.steps))
            with self.assertRaises(ValueError):
                check_rule(changed, self.interfaces)

    def test_function_name_refines_symbols_and_private_names_then_writes_the_optional_slot(self):
        rule = self.named["SetFunctionName"]
        self.assertEqual(self.interfaces[rule.name].inputs, ("Function", "Key|PrivateName", "String"))
        for old, wrong in (("a Symbol", "a String"), ("[[Description]]", "[[Name]]"),
                           ("_description_ is", "_prefix_ is"), ("the empty String", '*"undefined"*'),
                           ("a Private Name", "a Symbol"), ("_F_.[[InitialName]]", "_name_.[[InitialName]]"),
                           ("_prefix_ is present", "_prefix_ is absent"), ("0x0020", "0x0009"),
                           ("independently", "once"), ("Optionally, set", "Set"),
                           ("[[Value]]: _name_", "[[Value]]: _prefix_")):
            changed = replace(rule, steps=tuple(s.replace(old, wrong) for s in rule.steps))
            with self.subTest(old=old):
                self.assertNotEqual(rule.steps, changed.steps)
                with self.assertRaises(ValueError):
                    emit(changed)
                with self.assertRaises(ValueError):
                    check_rule(changed, self.interfaces)
        renamed = replace(rule, steps=tuple(s.replace("_description_", "_text_") for s in rule.steps))
        check_rule(renamed, self.interfaces)
        self.assertEqual(emit(rule), emit(renamed))
        changed = replace(rule, steps=tuple(s.replace('*"["*', '*"("*') for s in rule.steps))
        self.assertIn("literal(40)", emit(changed)[0])
        earlier = tuple(s.replace("_name_.[[Description]].", "_name_'s [[Description]] value.")
                        if "Let _description_" in s else s for s in rule.steps if "NOTE:" not in s)
        self.assertEqual(function_model.read(replace(rule, steps=earlier), earlier=True).plan,
                         function_model.read(rule).plan)
        with self.assertRaises(ValueError):
            emit(replace(rule, steps=earlier))

    def test_draft_function_name_reads_the_default_and_optional_legacy_decision(self):
        rule = self.named["SetFunctionName"]
        steps = (*rule.steps[:7], "1. Let _initial_ be _name_.", "1. If _prefix_ is present, then",
                 "  1. Let _full_ be the string-concatenation of _prefix_, the code unit 0x0020 (SPACE), and _name_.",
                 "  1. Set _initial_ to _full_.",
                 '  1. [id="step-setfunctionname-maybe-prefix-initialname", normative-optional, legacy] '
                 'Set _initial_ to an implementation-defined choice of either _name_ or _full_.',
                 "  1. Set _name_ to _full_.",
                 "1. If _F_ has an [[InitialName]] internal slot, set _F_.[[InitialName]] to _initial_.",
                 *rule.steps[-2:])
        draft = replace(rule, steps=steps)
        self.assertTrue(function_model.read(draft, candidate=True).plan.draft)
        with self.assertRaises(ValueError):
            emit(draft)
        for old, wrong in (("_initial_ to _full_", "_initial_ to _name_"), ("legacy", "web"),
                           ("either _name_", "either _full_"), ("to _initial_.", "to _full_."),
                           ("_full_ be", "_prefix_ be")):
            changed = replace(rule, steps=tuple(s.replace(old, wrong) for s in steps))
            with self.subTest(old=old), self.assertRaises(ValueError):
                function_model.read(changed, candidate=True)

    def test_function_tree_tracks_flags_delimiters_conversion_and_both_prose_fragments(self):
        def choose(c):
            return next(t for t, v in c.cases if v == {"left": 91, "right": 93, "configurable": "true"}.get(c.label, "false"))

        for name in ("SetFunctionLength", "SetFunctionName"):
            rule = self.named[name]
            pattern, prose = function_tree.pattern(rule)
            raw = json.dumps(pattern, default=choose)
            body = json.loads(raw)
            calls = scan(body)
            audit(rule, calls, {})
            self.assertEqual(calls.prose, prose)
            self.assertIn("Some(false), Some(true)", function_tree.witness(rule, body, prose))
            with self.assertRaises(ValueError):
                function_tree.witness(rule, body, prose[1:])
            changed = json.loads(raw.replace("TrueLiteral", "FalseLiteral", 1))
            self.assertIn("Some(false), Some(false)", function_tree.witness(rule, changed, prose))
            edits = [("extensible", "sealed"), ("Configurable", "Writable"), ('"check": false', '"check": true')]
            if name == "SetFunctionName":
                edits.extend([("Description", "Name"), ("a Private Name", "a Symbol"), ('"hex": 32', '"hex": 9'),
                              ("Optionally, set", "Set"), ("independently", "once")])
                self.assertIn("literal(40)", function_tree.witness(rule, json.loads(raw.replace('"["', '"("')), prose))
            else:
                edits.append(("ToNumber", "ToString"))
            for old, wrong in edits:
                with self.subTest(name=name, old=old):
                    self.assertIn(old, raw)
                    with self.assertRaises(ValueError):
                        function_tree.witness(rule, json.loads(raw.replace(old, wrong, 1)), prose)

    def test_enumeration_preserves_keys_descriptors_and_per_entry_creation(self):
        verify({ENUMERATION: self.generated[ENUMERATION]})
        r = self.named["EnumerableOwnProperties"]
        for old, wrong in (
            ("? <emu-meta", "! <emu-meta"), ("_ownKeys_, do", "_results_, do"),
            ("_key_ is a String", "_kind_ is a String"), ("[[GetOwnProperty]](_key_)", "[[GetOwnProperty]](_O_)"),
            ("_desc_ is not", "_desc_ is"), ("[[Enumerable]]", "[[Configurable]]"),
            ("_kind_ is ~key~", "_kind_ is ~value~"), ("_key_ to _results_", "_kind_ to _results_"),
            ("? Get(_O_, _key_)", "? Get(_O_, _kind_)"), ("? Get(", "! Get("),
            ("Assert: _kind_ is ~key+value~", "Assert: _kind_ is ~value~"),
            ("« _key_, _value_ »", "« _key_, _key_ »"), ("_entry_ be", "_desc_ be"),
            ("Append _entry_", "Append _value_"), ("Return _results_", "Return _ownKeys_"),
        ):
            changed = replace(r, steps=tuple(s.replace(old, wrong) for s in r.steps))
            with self.subTest(old=old):
                self.assertNotEqual(r.steps, changed.steps)
                with self.assertRaises(ValueError):
                    emit(changed)
                with self.assertRaises(ValueError):
                    check_rule(changed, self.interfaces)
        for slot in ("_value_", "_desc_", "_key_", "_results_", "_entry_"):
            renamed = replace(r, steps=tuple(s.replace(slot, "_fresh_") for s in r.steps))
            check_rule(renamed, self.interfaces)
            self.assertEqual(emit(r), emit(renamed))
        for old, wrong in (("? ToObject", "! ToObject"), ("~key+value~", "~symbol~"),
                           ("_obj_, ~", "_O_, ~"), ("(_entryList_)", "(_obj_)")):
            wrapper = self.named["Object.entries"]
            changed = replace(wrapper, steps=tuple(s.replace(old, wrong) for s in wrapper.steps))
            with self.subTest(old=old), self.assertRaises(ValueError):
                emit(changed)

    def test_enumeration_mode_and_key_order_change_generated_results(self):
        from check_calls import argument
        for tag in ("key", "value", "key+value"):
            self.assertFalse(argument(f"~{tag}~", "EnumerationKind", {}, self.interfaces)["refine"])
        with self.assertRaisesRegex(ValueError, "expected EnumerationKind"):
            argument("~string~", "EnumerationKind", {}, self.interfaces)
        op = "EnumerableOwnProperties"
        for name, old, new, code in (
            (op, "_ownKeys_, do", "_ownKeys_, in reverse List order, do", "collect(keys.rev()"),
            (op, "is a String", "is a Symbol", "if key.symbol()"),
            (op, "*true*", "*false*", "p.enumerable() == false"),
            (op, "« _key_, _value_ »", "« _value_, _key_ »", "[v, key.value()]"),
            ("Object.keys", "~key~", "~value~", "obj, EnumValues)"),
            ("Object.values", "~value~", "~key+value~", "obj, EnumEntries)"),
            ("Object.entries", "~key+value~", "~key~", "obj, EnumKeys)"),
        ):
            r = self.named[name]
            changed = replace(r, steps=tuple(s.replace(old, new) for s in r.steps))
            with self.subTest(name=name, old=old):
                check_rule(changed, self.interfaces)
                self.assertNotIn(code, emit(r)[0])
                self.assertIn(code, emit(changed)[0])

    def test_enumeration_tree_preserves_effects_dispatch_and_pair_members(self):
        def choose(c):
            if c.label in ("names", "values", "entries"):
                return c.cases[("names", "values", "entries").index(c.label)][0]
            return c.cases[0][0]

        raw = json.dumps(enumeration_tree.algorithm(), default=choose)
        rule = self.named["EnumerableOwnProperties"]
        self.assertIn("[k.value(), val]", enumeration_tree.witness(rule, json.loads(raw), []))
        for before, wrong in (("AfterCall", "None"), ("GetOwnProperty", "Get"), ("Enumerable", "Configurable"),
                              ("key+value", "value"), ('"check": true', '"check": false'), ("AppendStep", "RemoveStep"),
                              ("LiteralSyntax", "EmptyList"), ("CreateArrayFromList", "CreateListFromArrayLike"),
                              ('"isNewUsed": true', '"isNewUsed": 1')):
            with self.subTest(before=before):
                self.assertIn(before, raw)
                with self.assertRaises(ValueError):
                    enumeration_tree.witness(rule, json.loads(raw.replace(before, wrong, 1)), [])
        for old, new, code in (('"forward": true', '"forward": false', "xs.rev()"),
                               ("a String", "a Symbol", "if k.symbol()"), ("TrueLiteral", "FalseLiteral", "== false")):
            self.assertIn(code, enumeration_tree.witness(rule, json.loads(raw.replace(old, new, 1)), []))
        with self.assertRaises(ValueError):
            enumeration_tree.witness(rule, json.loads(raw), ["extra"])
        wrapper = self.named["Object.keys"]
        raw = json.dumps(enumeration_tree.caller("keyList"), default=choose)
        self.assertIn("id, EnumValues)", enumeration_tree.witness(wrapper, json.loads(raw.replace('"key"', '"value"')), []))
        with self.assertRaises(ValueError):
            enumeration_tree.witness(wrapper, json.loads(raw.replace("obj", "O")), [])

    def test_proxy_descriptor_protocol_tracks_each_snapshot(self):
        r = self.named["ProxyExoticObject.[[GetOwnProperty]]"]
        self.assertEqual(r.clause, PROXY_GET)
        self.assertEqual(destination(r), PROXY_LOOKUP)
        verify({PROXY_LOOKUP: self.generated[PROXY_LOOKUP]})
        indexed = next(rule for rule in self.index["rules"] if rule["name"] == r.name)
        calls = [c for step in indexed["steps"] for c in step["calls"]]
        self.assertEqual([(c["marker"], c["name"]) for c in calls],
                         [("?", name) for name in ("ValidateNonRevokedProxy", "GetMethod", "[[GetOwnProperty]]",
                                                    "Call", "[[GetOwnProperty]]", "IsExtensible", "IsExtensible",
                                                    "ToPropertyDescriptor")] +
                         [("", "CompletePropertyDescriptor"), ("", "IsCompatiblePropertyDescriptor")])
        for arg in (calls[2]["receiver"], calls[4]["receiver"],
                    calls[5]["arguments"][0], calls[6]["arguments"][0]):
            self.assertEqual((arg["refined"], arg["evidence"]), ("Object", [(1,), (2,)]))
        self.assertEqual(calls[3]["arguments"][2]["items"][1]["text"], "_P_")
        self.assertEqual([a["text"] for a in calls[-1]["arguments"]],
                         ["_extensibleTarget_", "_resultDesc_", "_targetDesc_"])
        for n, old, wrong in (
            (1, "Perform ?", "Perform !"),
            (4, "_handler_", "_O_"),
            (5, "GetMethod(_handler_", "GetMethod(_target_"),
            (7, "_target_", "_O_"),
            (8, "_target_, _P_", "_P_, _target_"),
            (9, " and ", " or "),
            (10, 'effects="user-code"', 'effects="none"'),
            (10, "_P_", "_handler_"),
            (12, "return *undefined*", "return *false*"),
            (13, "_targetDesc_", "_trapResultObj_"),
            (14, "IsExtensible(_target_)", "IsExtensible(_O_)"),
            (15, "*false*", "*true*"),
            (17, "_target_", "_handler_"),
            (18, "_trapResultObj_", "_target_"),
            (19, "_resultDesc_", "_targetDesc_"),
            (20, "_resultDesc_, _targetDesc_", "_targetDesc_, _resultDesc_"),
            (21, "*false*", "*true*"),
            (22, "_resultDesc_", "_targetDesc_"),
            (23, " or ", " and "),
            (25, "[[Writable]]", "[[Enumerable]]"),
            (26, "_targetDesc_", "_resultDesc_"),
            (27, "*true*", "*false*"),
            (28, "_resultDesc_", "_targetDesc_"),
        ):
            steps = list(r.steps)
            with self.subTest(n=n, old=old):
                self.assertIn(old, steps[n - 1])
                steps[n - 1] = steps[n - 1].replace(old, wrong)
                changed = replace(r, steps=tuple(steps))
                with self.assertRaises(ValueError):
                    emit(changed)
                with self.assertRaises(ValueError):
                    check_rule(changed, self.interfaces)
        # Both readings typecheck in isolation, but moving the second
        # query past the first user getter changes the validation state.
        moved = replace(r, steps=r.steps[:16] + r.steps[16:18][::-1] + r.steps[18:])
        with self.assertRaises(ValueError):
            emit(moved)
        renamed = replace(r, steps=tuple(s.replace("_resultDesc_", "_new_") for s in r.steps))
        self.assertEqual(emit(r), emit(renamed))
        check_rule(renamed, self.interfaces)

    def test_proxy_descriptor_errors_are_not_interchangeable(self):
        r = self.named["ProxyExoticObject.[[GetOwnProperty]]"]
        plan = proxy_get_model.read(r)
        for n, field in ((9, "bad_result"), (13, "hidden_fixed"), (15, "hidden_closed"),
                         (21, "incompatible"), (24, "invented_fixed"), (27, "frozen")):
            steps = list(r.steps)
            steps[n - 1] = steps[n - 1].replace("TypeError", "RangeError")
            changed = replace(r, steps=tuple(steps))
            with self.subTest(field=field):
                check_rule(changed, self.interfaces)
                self.assertEqual(proxy_get_model.read(changed), replace(plan, **{field: "RangeError"}))
                self.assertNotEqual(emit(r), emit(changed))

    def test_proxy_descriptor_tree_binds_effects_flags_and_order(self):
        raw = json.dumps(proxy_get_tree.pattern(), default=lambda choice: "TypeError")
        body = json.loads(raw)
        self.assertEqual(set(proxy_get_tree.read_tree(body, []).values()), {"TypeError"})
        changed = json.loads(raw.replace("TypeError", "RangeError", 1))
        self.assertEqual(proxy_get_tree.read_tree(changed, [])["bad_result"], "RangeError")
        self.assertIn("c.ops.error(RangeError)", proxy_get_tree.witness(changed, []))
        with self.assertRaises(ValueError):
            proxy_get_tree.witness(body, ["unknown"])
        for old, new in (("getOwnPropertyDescriptor", "get"), ("AfterCall", "None"),
                         ("ProxyTarget", "ProxyHandler"), ("GetOwnProperty", "Get"),
                         ('"check": true', '"check": false'), ("And", "Or"), ("Configurable", "Writable"),
                         ("CompletePropertyDescriptor", "ToPropertyDescriptor"), ("Writable", "Enumerable"),
                         ("IsCompatiblePropertyDescriptor", "ValidateAndApplyPropertyDescriptor")):
            with self.subTest(old=old):
                self.assertIn(old, raw)
                with self.assertRaises(ValueError):
                    proxy_get_tree.witness(json.loads(raw.replace(old, new, 1)), [])
        steps = body["BlockStep"]["block"]["StepBlock"]["steps"]
        steps[10], steps[11] = steps[11], steps[10]
        with self.assertRaises(ValueError):
            proxy_get_tree.witness(body, [])

    def test_proxy_key_protocol_and_loop_scopes(self):
        verify({PROXY_OWN: self.generated[PROXY_OWN]})
        r = self.named["ProxyExoticObject.[[OwnPropertyKeys]]"]
        for old, new in (
            ("? ValidateNonRevokedProxy", "! ValidateNonRevokedProxy"),
            ("_O_.[[ProxyTarget]]", "_O_.[[ProxyHandler]]"),
            ("_handler_ is an Object", "_target_ is an Object"),
            ("GetMethod(_handler_", "GetMethod(_target_"),
            ("_trap_ is *undefined*", "_trap_ is *null*"),
            ("_target_.[[OwnPropertyKeys]]", "_handler_.[[OwnPropertyKeys]]"),
            ("Call(_trap_, _handler_", "Call(_trap_, _target_"),
            ("« _target_ »", "« _handler_ »"),
            ("~property-key~", "~all~"),
            ("_trapResult_ contains any", "_trapResult_ contains no"),
            ("_targetKeys_ contains no", "_targetKeys_ contains any"),
            ("of _targetKeys_, do", "of _trapResult_, do"),
            ("_desc_ be", "_key_ be"),
            ("_desc_ is not", "_desc_ is"),
            ("[[Configurable]]", "[[Writable]]"),
            ("Append _key_ to _targetConfigurableKeys_", "Append _key_ to _targetNonconfigurableKeys_"),
            ("and _targetNonconfigurableKeys_ is empty", "and _targetConfigurableKeys_ is empty"),
            ("elements of _trapResult_", "elements of _targetKeys_"),
            ("does not contain _key_", "contains _key_"),
            ("Remove _key_", "Remove _target_"),
            ("from _uncheckedResultKeys_", "from _trapResult_"),
            ("_uncheckedResultKeys_ is not empty", "_uncheckedResultKeys_ is empty"),
            ("Return _trapResult_", "Return _targetKeys_"),
        ):
            changed = replace(r, steps=tuple(s.replace(old, new) for s in r.steps))
            with self.subTest(old=old):
                self.assertNotEqual(r.steps, changed.steps)
                with self.assertRaises(ValueError):
                    emit(changed)
                with self.assertRaises(ValueError):
                    check_rule(changed, self.interfaces)
        for i, j in ((1, 2), (9, 10), (10, 11), (19, 21), (26, 27), (25, 29)):
            steps = list(r.steps)
            steps[i], steps[j] = steps[j], steps[i]
            with self.subTest(i=i), self.assertRaises(ValueError):
                emit(replace(r, steps=tuple(steps)))
        steps = list(r.steps)
        for i in range(25, 28):
            steps[i] = steps[i].replace("_key_", "_item_")
        renamed = replace(r, steps=tuple(s.replace("_desc_", "_propertyDesc_") for s in steps))
        check_rule(renamed, self.interfaces)
        self.assertEqual(emit(renamed), emit(r))

    def test_proxy_keys_preserve_reaching_slot_and_trap_checks(self):
        r = next(r for r in self.index["rules"] if r["name"] == "ProxyExoticObject.[[OwnPropertyKeys]]")
        calls = [c for s in r["steps"] for c in s["calls"]]
        self.assertEqual([(c["marker"], c["name"]) for c in calls],
                         [("?", n) for n in ("ValidateNonRevokedProxy", "GetMethod", "[[OwnPropertyKeys]]",
                                              "Call", "CreateListFromArrayLike", "IsExtensible",
                                              "[[OwnPropertyKeys]]", "[[GetOwnProperty]]")])
        for c in (calls[2], calls[6], calls[7]):
            self.assertEqual(c["receiver"]["evidence"], [(1,), (2,)])
        self.assertEqual(calls[1]["arguments"][0]["assertions"], [(4,)])
        fn, handler, args = calls[3]["arguments"]
        self.assertEqual((fn["refined"], fn["evidence"]), ("Function", [(5,), (6,)]))
        self.assertEqual((handler["refined"], handler["evidence"]), ("Object", [(3,), (4,)]))
        self.assertEqual(args["items"][0]["evidence"], [(1,), (2,)])
        self.assertEqual(calls[4]["arguments"][1]["inferred"], "PropertyKeyTag")

    def test_proxy_conditions_and_each_error_control_the_output(self):
        r = self.named["ProxyExoticObject.[[OwnPropertyKeys]]"]
        for i, old, new in (
            (4, '"ownKeys"', '"get"'), (9, "TypeError", "RangeError"),
            (18, "*false*", "*true*"), (22, "*true*", "*false*"),
            (26, "TypeError", "RangeError"), (28, "*true*", "*false*"),
            (30, "TypeError", "RangeError"), (32, "TypeError", "RangeError"),
        ):
            with self.subTest(step=i):
                steps = list(r.steps)
                steps[i] = steps[i].replace(old, new)
                changed = replace(r, steps=tuple(steps))
                check_rule(changed, self.interfaces)
                self.assertNotEqual(emit(r), emit(changed))

    def test_proxy_key_tree_checks_arguments_and_each_removal(self):
        raw = json.dumps(proxy_tree.pattern(), default=lambda choice: choice.cases[-1][0])
        self.assertIn("! v.configurable()", proxy_tree.witness(json.loads(raw), []))
        self.assertIn("Some(RangeError)", proxy_tree.witness(json.loads(raw.replace("TypeError", "RangeError")), []))
        with self.assertRaises(ValueError):
            proxy_tree.witness(json.loads(raw), ["unknown"])
        for old, new in (("ownKeys", "keys"), ("AfterCall", "None"), ("ProxyTarget", "ProxyHandler"),
                         ("property-key", "all"), ('"check": true', '"check": false'), ("Duplicated", "Empty"),
                         ("GetOwnProperty", "Get"), ("Configurable", "Writable"), ("ListCopyExpression", "ListExpression"),
                         ('"forward": true', '"forward": false'), ("ContainsCondition", "IsAreCondition"),
                         ("RemoveStep", "AppendStep"), ('"from"', '"to"')):
            with self.subTest(old=old):
                self.assertIn(old, raw)
                with self.assertRaises(ValueError):
                    proxy_tree.witness(json.loads(raw.replace(old, new, 1)), [])

    def test_array_like_reads_bind_the_old_length_and_one_checked_value(self):
        verify({ARRAY_LIKE: self.generated[ARRAY_LIKE]})
        r = self.named["CreateListFromArrayLike"]
        for before, after in (
            ("_validElementTypes_ is not present", "_validElementTypes_ is present"),
            ("_obj_ is not an Object", "_obj_ is an Object"),
            ("? LengthOfArrayLike", "! LengthOfArrayLike"),
            ("_index_ be 0", "_index_ be 1"),
            ("&lt;", "≤"),
            ("! ToString", "? ToString"),
            ("𝔽(_index_)", "𝔽(_len_)"),
            ("_indexName_ be", "_index_ be"),
            ("? Get(_obj_, _indexName_)", "? Get(_obj_, _next_)"),
            ("_next_ is not a property key", "_next_ is not a String"),
            ("Append _next_", "Append _indexName_"),
            ("_index_ + 1", "_index_ + 2"),
            ("Return _list_", "Return _len_"),
        ):
            changed = replace(r, steps=tuple(s.replace(before, after) for s in r.steps))
            with self.subTest(before=before):
                self.assertNotEqual(changed.steps, r.steps)
                with self.assertRaises(ValueError):
                    emit(changed)
                with self.assertRaises(ValueError):
                    check_rule(changed, self.interfaces)
        steps = list(r.steps)
        steps[7], steps[8] = steps[8], steps[7]
        with self.assertRaises(ValueError):
            emit(replace(r, steps=tuple(steps)))
        changed = replace(r, steps=tuple(s.replace("_len_", "_oldLength_") for s in r.steps))
        check_rule(changed, self.interfaces)
        self.assertEqual(emit(changed), emit(r))
        self.assertIn("ArrayLike::numeric_name on a Number by 5", source_map.uses(self.index, "ToString"))

    def test_array_like_domains_and_errors_change_the_translation(self):
        r = self.named["CreateListFromArrayLike"]
        draft = replace(r, steps=tuple(s.replace("~all~", "~any~") for s in r.steps),
                        header=r.header.replace("~all~", "~any~"))
        self.assertEqual(emit(draft), emit(r))
        for bad in (replace(r, steps=draft.steps), replace(draft, steps=r.steps)):
            with self.assertRaises(ValueError):
                emit(bad)
        for i, old, new, expected in (
            (0, "~all~", "~property-key~", "unwrap_or(PropertyKeys)"),
            (1, "TypeError", "RangeError", "_ => vm.ops.error(RangeError)"),
            (8, "~property-key~", "~all~", "EveryValue =>\n"),
            (8, "TypeError", "RangeError", "None => vm.ops.error(RangeError)"),
        ):
            steps = list(r.steps)
            steps[i] = steps[i].replace(old, new)
            changed = replace(r, steps=tuple(steps))
            check_rule(changed, self.interfaces)
            self.assertNotIn(expected, emit(r)[0])
            self.assertIn(expected, emit(changed)[0])

    def test_array_like_tree_checks_loop_and_argument_order(self):
        raw = json.dumps(list_tree.pattern(), default=lambda choice: choice.cases[-1][0])
        self.assertIn("unwrap_or(PropertyKeys)", list_tree.witness(json.loads(raw), []))
        with self.assertRaises(ValueError):
            list_tree.witness(json.loads(raw), ["unknown"])
        for old, new in (('"Present"', '"Empty"'), ('"n": 0', '"n": false'), ('"LessThan"', '"LessThanEqual"'),
                         ('"While"', '"Until"'), ('"ToNumber"', '"ToBigInt"'), ('"Add"', '"Subtract"'),
                         ('"property-key"', '"any"'), ('"a Symbol or a String"', '"a String"'),
                         ('"name": "indexName"', '"name": "index"'), ('"check": false', '"check": true')):
            with self.subTest(old=old):
                self.assertIn(old, raw)
                with self.assertRaises(ValueError):
                    list_tree.witness(json.loads(raw.replace(old, new, 1)), [])

    def test_abstract_optional_suffix_is_compared_with_the_actual_header(self):
        rule = self.named["CreateListFromArrayLike"]
        params = [{"Param": {"name": name, "ty": ty, "kind": {kind: {}}}} for name, ty, kind in (
            ("obj", "an ECMAScript language value", "Normal"),
            ("validElementTypes", "~all~ or ~property-key~", "Optional"),
        )]
        head = {"AbstractOperationHead": {"name": rule.name, "isHostDefined": False, "params": params,
                "retTy": "either a normal completion containing a List of ECMAScript language values or a throw completion"}}
        self.assertIsNone(check_header(rule, signature(head)))
        params[1]["Param"]["kind"] = {"Normal": {}}
        with self.assertRaisesRegex(ValueError, "signature mismatch"):
            check_header(rule, signature(head))
        params[0]["Param"]["kind"] = {"Optional": {}}
        with self.assertRaisesRegex(ValueError, "parameter kind"):
            signature(head)

    def test_key_array_structure_preserves_allocation_counter_and_snapshot(self):
        verify({KEY_ARRAYS: self.generated[KEY_ARRAYS]})
        rules = {r.clause: r for r in self.rules if r.clause in PUBLIC_KEYS}
        for clause, old, wrong in (
            (ARRAY_FROM_LIST, "ArrayCreate(0)", "ArrayCreate(1)"),
            (ARRAY_FROM_LIST, "! ArrayCreate", "? ArrayCreate"),
            (ARRAY_FROM_LIST, "Let _n_ be 0.", "Let _n_ be 1."),
            (ARRAY_FROM_LIST, "_e_ of", "_n_ of"),
            (ARRAY_FROM_LIST, "Throw(_array_", "Throw(_e_"),
            (ARRAY_FROM_LIST, "! CreateData", "? CreateData"),
            (ARRAY_FROM_LIST, "! ToString(𝔽(_n_))", "? ToString(𝔽(_n_))"),
            (ARRAY_FROM_LIST, "𝔽(_n_)", "_n_"),
            (ARRAY_FROM_LIST, "_n_ + 1.", "_n_ + 2."),
            (ARRAY_FROM_LIST, "Return _array_", "Return _e_"),
            (GET_KEYS, "? ToObject", "! ToObject"),
            (GET_KEYS, "_obj_.[[Own", "_O_.[[Own"),
            (GET_KEYS, "user-code", "other"),
            (GET_KEYS, "or if", "and if"),
            (GET_KEYS, "a Symbol", "a String"),
            (GET_KEYS, "to _nameList_", "to _keys_"),
            (GET_KEYS, "Return _nameList_", "Return _keys_"),
            (OWN_NAMES, "~string~", "~number~"),
            (OWN_SYMBOLS, "? GetOwnPropertyKeys", "! GetOwnPropertyKeys"),
            (REFLECT_KEYS, "is not an Object", "is an Object"),
            (REFLECT_KEYS, "CreateArrayFromList(_keys_)", "CreateArrayFromList(_target_)"),
        ):
            r = rules[clause]
            changed = replace(r, steps=tuple(s.replace(old, wrong) for s in r.steps))
            with self.subTest(clause=clause, old=old):
                self.assertNotEqual(r.steps, changed.steps)
                with self.assertRaises(ValueError):
                    emit(changed)
                with self.assertRaises(ValueError):
                    check_rule(changed, self.interfaces)
        for clause, old in ((ARRAY_FROM_LIST, "_n_"), (GET_KEYS, "_nextKey_")):
            r = rules[clause]
            renamed = replace(r, steps=tuple(s.replace(old, "_fresh_") for s in r.steps))
            check_rule(renamed, self.interfaces)
            self.assertEqual(emit(r), emit(renamed))

    def test_key_tags_distinguish_hints_and_filter_arguments(self):
        from check_calls import argument
        for ty, allowed, forbidden in (("Hint", "number", "symbol"), ("KeyKind", "symbol", "number")):
            for tag in ("string", allowed):
                self.assertFalse(argument(f"~{tag}~", ty, {}, self.interfaces)["refine"])
            with self.assertRaisesRegex(ValueError, f"expected {ty}"):
                argument(f"~{forbidden}~", ty, {}, self.interfaces)
        for clause, before, after, code in (
            (ARRAY_FROM_LIST, "_elements_, do", "_elements_, in reverse List order, do", "elements.rev()"),
            (GET_KEYS, "~symbol~", "~string~", "KeepSymbols => false,"),
            (GET_KEYS, "~string~", "~symbol~", "KeepSymbols => true,"),
            (OWN_NAMES, "~string~", "~symbol~", "input, KeepSymbols)"),
            (OWN_SYMBOLS, "~symbol~", "~string~", "input, KeepStrings)"),
            (REFLECT_KEYS, "*TypeError*", "*RangeError*", "error(RangeError)"),
        ):
            r = next(r for r in self.rules if r.clause == clause)
            changed = replace(r, steps=tuple(s.replace(before, after) for s in r.steps))
            with self.subTest(clause=clause, before=before):
                check_rule(changed, self.interfaces)
                self.assertNotIn(code, emit(r)[0])
                self.assertIn(code, emit(changed)[0])

    def test_key_tree_preserves_filters_and_counter_conversion(self):
        rules = {r.clause: r for r in self.rules if r.clause in PUBLIC_KEYS}
        for clause, pattern, before, wrong in (
            (ARRAY_FROM_LIST, entries_tree.build(), '"n": 1', '"n": true'),
            (ARRAY_FROM_LIST, entries_tree.build(), '"forward": true', '"forward": 1'),
            (ARRAY_FROM_LIST, entries_tree.build(), '"ToNumber"', '"ToBigInt"'),
            (ARRAY_FROM_LIST, entries_tree.build(), '"check": false', '"check": true'),
            (GET_KEYS, entries_tree.select(), '"nextKey"', '"type"'),
            (GET_KEYS, entries_tree.select(), '"Or"', '"And"'),
            (GET_KEYS, entries_tree.select(), '"effects"', '"none"'),
            (OWN_SYMBOLS, entries_tree.caller(), '"symbol"', '"number"'),
            (REFLECT_KEYS, entries_tree.reflect(), '"negation": true', '"negation": false'),
        ):
            with self.subTest(clause=clause, before=before):
                r = rules[clause]
                raw = json.dumps(pattern, default=lambda choice: choice.cases[0][0])
                self.assertIn(before, raw)
                entries_tree.witness(r, json.loads(raw), [])
                with self.assertRaises(ValueError):
                    entries_tree.witness(r, json.loads(raw.replace(before, wrong, 1)), [])
                with self.assertRaises(ValueError):
                    entries_tree.witness(r, json.loads(raw), ["extra"])
        for clause, pattern, first, last in (
            (ARRAY_FROM_LIST, entries_tree.build(), ", elements, 0)", ", elements.rev(), 0)"),
            (GET_KEYS, entries_tree.select(), "KeepStrings => false", "KeepStrings => true"),
            (OWN_NAMES, entries_tree.caller(), "v, KeepSymbols)", "v, KeepStrings)"),
            (REFLECT_KEYS, entries_tree.reflect(), "error(RangeError)", "error(TypeError)"),
        ):
            for order, code in ((0, first), (-1, last)):
                raw = json.dumps(pattern, default=lambda choice: choice.cases[order][0])
                self.assertIn(code, entries_tree.witness(rules[clause], json.loads(raw), []))

    def test_array_tree_checks_uncaptured_fields_and_rejects_unknown_choices(self):
        rules = {r.clause: r for r in self.rules if r.clause in ARRAY_METHODS}

        def sample(pattern):
            return json.dumps(pattern, default=lambda choice: choice.cases[-1][0])

        for clause, pattern, prose, before, wrong in (
            (ARRAY_CREATE, array_tree.allocation(), [], '"n": 32', '"n": 31'),
            (ARRAY_CREATE, array_tree.allocation(), [], '"TypeError"', '"SyntaxError"'),
            (ARRAY_DEFINE, array_tree.indexed(), [], '"index"', '"length"'),
            (ARRAY_DEFINE, array_tree.indexed(), [], '"double": 1.0', '"double": 1'),
            (ARRAY_SET_LENGTH, array_tree.resizing(), [array_tree.COPY], '"ascending": false', '"ascending": 0'),
            (ARRAY_SET_LENGTH, array_tree.resizing(), [array_tree.COPY], '"Delete"', '"Get"'),
            (ARRAY_SET_LENGTH, array_tree.resizing(), [array_tree.COPY], '"check": true', '"check": false'),
        ):
            with self.subTest(clause=clause, wrong=wrong):
                raw = sample(pattern)
                rule = rules[clause]
                self.assertIn(before, raw)
                array_tree.witness(rule, json.loads(raw), prose)
                with self.assertRaises(ValueError):
                    array_tree.witness(rule, json.loads(raw.replace(before, wrong, 1)), prose)
        rule = rules[ARRAY_SET_LENGTH]
        tree = json.loads(sample(array_tree.resizing()))
        with self.assertRaises(ValueError):
            array_tree.read_tree(rule, tree, [])
        entries = tree["BlockStep"]["block"]["StepBlock"]["steps"]
        entries[2], entries[3] = entries[3], entries[2]
        with self.assertRaises(ValueError):
            array_tree.read_tree(rule, tree, [array_tree.COPY])

    def test_array_reads_keep_the_order_of_effects_and_repair_the_right_length(self):
        verify({ARRAY_OPERATIONS: self.generated[ARRAY_OPERATIONS]})
        rules = {r.clause: r for r in self.rules if r.clause in ARRAY_METHODS}
        for clause, old, wrong in (
            (ARRAY_SET_LENGTH, "a copy of _Desc_", "_Desc_"),
            (ARRAY_SET_LENGTH, "? ToUint32(_Desc_", "! ToUint32(_Desc_"),
            (ARRAY_SET_LENGTH, "? ToNumber(_Desc_", "? ToNumber(_newLenDesc_"),
            (ARRAY_SET_LENGTH, "(_newLen_, _numberLen_)", "(_newLen_, _newLen_)"),
            (ARRAY_SET_LENGTH, "Assert: _oldLenDesc_ is not", "Assert: _oldLenDesc_ is"),
            (ARRAY_SET_LENGTH, "to ! ToUint32(_P_) +", "to ! ToUint32(_newLen_) +"),
            (ARRAY_SET_LENGTH, "_A_.[[Delete]](_P_)", "_A_.[[Delete]](_A_)"),
            (ARRAY_SET_LENGTH, "is an array index and ! ToUint32(_P_)", "is an array index and ! ToUint32(_A_)"),
            (ARRAY_SET_LENGTH, "_newWritable_ is *false*, set", "_newWritable_ is *true*, set"),
            (ARRAY_SET_LENGTH, "PropertyDescriptor { [[Writable]]: *false*", "PropertyDescriptor { [[Get]]: *false*"),
            (ARRAY_DEFINE, 'is *"length"*', 'is *"Length"*'),
            (ARRAY_DEFINE, "is an array index", "is an integer index"),
            (ARRAY_DEFINE, "is a non-negative integral Number", "is a Number"),
            (ARRAY_DEFINE, "! ToUint32(_P_)", "? ToUint32(_P_)"),
            (ARRAY_DEFINE, "to _index_ +", "to _length_ +"),
            (ARRAY_DEFINE, "Return ? OrdinaryDefine", "Return ! OrdinaryDefine"),
            (ARRAY_CREATE, "2<sup>32", "2<sup>53"),
            (ARRAY_CREATE, "%Array.prototype%", "%Object.prototype%"),
            (ARRAY_CREATE, "[[Prototype]], [[Extensible]]", "[[Prototype]], [[PrivateElements]]"),
            (ARRAY_CREATE, "𝔽(_length_)", "𝔽(_proto_)"),
            (ARRAY_CREATE, "[[Enumerable]]: *false*", "[[Writable]]: *false*"),
            (ARRAY_CREATE, "#sec-array-exotic", "#sec-typedarray-exotic"),
        ):
            rule = rules[clause]
            changed = replace(rule, steps=tuple(s.replace(old, wrong) for s in rule.steps))
            with self.subTest(clause=clause, old=old):
                self.assertNotEqual(rule.steps, changed.steps)
                with self.assertRaises(ValueError):
                    emit(changed)
                with self.assertRaises(ValueError):
                    check_rule(changed, self.interfaces)
        rule = rules[ARRAY_SET_LENGTH]
        rows = rule.steps
        for steps in (rows[:3] + rows[7:12] + rows[3:7] + rows[12:],
                      rows[:3] + (rows[4], rows[3]) + rows[5:], rows[:-4] + rows[-1:]):
            with self.assertRaises(ValueError):
                emit(replace(rule, steps=steps))
        renamed = replace(rule, steps=tuple(s.replace("_P_", "_next_").replace("_oldLen_", "_prior_") for s in rows))
        check_rule(renamed, self.interfaces)
        self.assertEqual(emit(rule), emit(renamed))

    def test_array_direction_flags_and_errors_survive_translation(self):
        for clause, before, after, code, replacement in (
            (ARRAY_SET_LENGTH, "descending", "ascending", ".rank()).rev()", ".rank())"),
            (ARRAY_SET_LENGTH, "RangeError", "TypeError", "ops.error(RangeError)", "ops.error(TypeError)"),
            (ARRAY_SET_LENGTH, "is *false*, throw", "is *true*, throw", "false => vm.ops", "true => vm.ops"),
            (ARRAY_DEFINE, "is *false*, return *false*", "is *false*, return *true*",
             "Some(false)", "Some(true)"),
            (ARRAY_CREATE, "[[Writable]]: *true*", "[[Writable]]: *false*",
             "size)), true, false, false", "size)), false, false, false"),
        ):
            rule = next(r for r in self.rules if r.clause == clause)
            changed = replace(rule, steps=tuple(s.replace(before, after) for s in rule.steps))
            with self.subTest(clause=clause, before=before):
                check_rule(changed, self.interfaces)
                original, mutated = emit(rule)[0], emit(changed)[0]
                self.assertIn(code, original)
                self.assertNotEqual(original, mutated)
                self.assertIn(replacement, mutated)
        last = next(r for r in self.rules if r.clause == ARRAY_CREATE).steps[-2]
        site, = calls(last)
        self.assertEqual(site.identity, ("operation", "OrdinaryDefineOwnProperty", "!", 3))
        self.assertTrue(site.args[2].endswith("[[Configurable]]: *false* }"))
        for broken in (last.replace("}", ""), last.replace("}", "»"), last.replace("𝔽(_length_)", "𝔽(_length_}")):
            with self.assertRaises(ValueError):
                calls(broken)

    def test_own_descriptors_check_both_sides_of_each_copy(self):
        verify({path: self.generated[path] for path in (OWN_LOOKUP, TYPED_OWN)})
        rules = {r.clause: r for r in self.rules if r.clause in INDEX_KEYS}
        for key, before, after in (
            (ORDINARY_OWN, "does not have", "has"),
            (ORDINARY_OWN, "key is _P_", "key is _D_"),
            (ORDINARY_OWN, "is a data property", "is an accessor property"),
            (ORDINARY_OWN, "is an accessor property", "is a data property"),
            (ORDINARY_OWN, "Set _D_.[[Get]]", "Set _D_.[[Getter]]"),
            (ORDINARY_OWN, "value of _X_'s [[Set]]", "value of _D_'s [[Set]]"),
            (ORDINARY_OWN, "value of _X_'s [[Enumerable]]", "value of _X_'s [[Writable]]"),
            (ORDINARY_OWN, "Return _D_.", "Return _X_."),
            (INDEX_OWN, "TypedArrayGetElement(_O_, _numericIndex_)", "TypedArrayGetElement(_O_, _P_)"),
            (INDEX_OWN, "If _value_ is *undefined*", "If _value_ is not *undefined*"),
            (INDEX_OWN, "[[Value]]: _value_", "[[Value]]: _P_"),
            (INDEX_OWN, "[[Enumerable]]", "[[Writable]]"),
            (INDEX_OWN, "OrdinaryGetOwnProperty", "? OrdinaryGetOwnProperty"),
            (INDEX_DELETE, "IsValidIntegerIndex(_O_, _numericIndex_)", "IsValidIntegerIndex(_O_, _P_)"),
            (INDEX_DELETE, "! OrdinaryDelete", "? OrdinaryDelete"),
            (INDEX_DELETE, "OrdinaryDelete(_O_, _P_)", "OrdinaryDelete(_O_, _numericIndex_)"),
        ):
            rule = rules[key]
            changed = replace(rule, steps=tuple(s.replace(before, after) for s in rule.steps))
            with self.subTest(key=key, before=before):
                self.assertNotEqual(rule.steps, changed.steps)
                with self.assertRaises(ValueError):
                    emit(changed)
                with self.assertRaises(ValueError):
                    check_rule(changed, self.interfaces)

    def test_own_descriptors_and_deletion_follow_the_fields_and_return_polarity(self):
        rules = {r.clause: r for r in self.rules if r.clause in INDEX_KEYS}
        own = rules[ORDINARY_OWN]
        renamed = replace(own, steps=tuple(s.replace("[[Get]]", "[[Getter]]").replace("[[Set]]", "[[Setter]]")
                                          for s in own.steps))
        self.assertEqual(emit(renamed)[0], emit(own)[0])
        for key, before, after, needle in (
            (ORDINARY_OWN, "_X_'s [[Get]]", "_X_'s [[Set]]", "Some(AccessorProperty(p, p, e, c))"),
            (ORDINARY_OWN, "_X_'s [[Writable]]", "_X_'s [[Enumerable]]", "Some(DataProperty(v, e, e, c))"),
            (INDEX_OWN, "[[Writable]]: *true*", "[[Writable]]: *false*", "DataProperty(v, false, true, true)"),
            (INDEX_OWN, "[[Enumerable]]: *true*", "[[Enumerable]]: *false*", "DataProperty(v, true, false, true)"),
            (INDEX_OWN, "[[Configurable]]: *true*", "[[Configurable]]: *false*", "DataProperty(v, true, true, false)"),
            (INDEX_DELETE, "is *false*, return", "is *true*, return", "if b { true } else { false }"),
            (INDEX_DELETE, "return *true*", "return *false*", "if b { false } else { false }"),
            (INDEX_DELETE, "Return *false*", "Return *true*", "if b { true } else { true }"),
        ):
            rule = rules[key]
            changed = replace(rule, steps=tuple(s.replace(before, after) for s in rule.steps))
            with self.subTest(key=key, before=before):
                self.assertNotIn(needle, emit(rule)[0])
                self.assertIn(needle, emit(changed)[0])

    def test_reflect_methods_check_arity_default_and_user_code(self):
        verify({REFLECT: self.generated[REFLECT]})
        rules = {r.clause: r for r in self.rules if r.clause in REFLECT_METHODS}
        self.assertEqual(set(rules), set(REFLECT_METHODS))
        for key, before, after in (
            (REFLECT_HAS, "_target_ is not", "_propertyKey_ is not"),
            (REFLECT_GET, "? ToPropertyKey", "! ToPropertyKey"),
            (REFLECT_SET, "ToPropertyKey(_propertyKey_)", "ToPropertyKey(_V_)"),
            (REFLECT_SET, "is not present", "is *undefined*"),
            (REFLECT_GET, "Set _receiver_", "Set _target_"),
            (REFLECT_SET, "Set _receiver_ to _target_", "Set _receiver_ to _key_"),
            (REFLECT_HAS, "[[HasProperty]]", "[[Get]]"),
            (REFLECT_DELETE, "[[Delete]]", "[[HasProperty]]"),
            (REFLECT_GET, "Return ?", "Return !"),
            (REFLECT_GET, "effects=\"user-code\"", "effects=\"none\""),
            (REFLECT_GET, "[[Get]](_key_, _receiver_)", "[[Get]](_key_)"),
            (REFLECT_SET, "_target_.[[Set]]", "_receiver_.[[Set]]"),
            (REFLECT_SET, "[[Set]](_key_, _V_, _receiver_)", "[[Set]](_key_, _receiver_, _V_)"),
        ):
            rule = rules[key]
            changed = replace(rule, steps=tuple(s.replace(before, after) for s in rule.steps))
            with self.subTest(key=key, before=before):
                self.assertNotEqual(rule.steps, changed.steps)
                with self.assertRaises(ValueError):
                    emit(changed)
                with self.assertRaises(ValueError):
                    check_rule(changed, self.interfaces)

    def test_reflect_effects_are_read_from_the_source(self):
        for rule in (r for r in self.rules if r.clause in REFLECT_METHODS):
            rename = replace(rule, steps=tuple(s.replace("_key_", "_fresh_") for s in rule.steps))
            self.assertEqual(emit(rename)[0], emit(rule)[0])
            check_rule(rename, self.interfaces)
            changed = replace(rule, steps=tuple(s.replace("*TypeError*", "*RangeError*") for s in rule.steps))
            self.assertIn("ops.error(RangeError)", emit(changed)[0])
            if rule.clause in (REFLECT_GET, REFLECT_SET):
                changed = replace(rule, steps=tuple(s.replace("to _target_.", "to _propertyKey_.") for s in rule.steps))
                self.assertNotIn("None => input,", emit(rule)[0])
                self.assertIn("None => input,", emit(changed)[0])

    def test_index_keys_require_a_string_round_trip_and_the_original_receiver(self):
        verify({f: self.generated[f] for f in (CANONICAL_SOURCE, TYPED_METHODS)})
        rules = {r.clause: r for r in self.rules if r.clause in INDEX_KEYS}
        for key, before, after in (
            (CANONICAL, '"-0"', '"0"'),
            (CANONICAL, "! ToNumber", "? ToNumber"),
            (CANONICAL, "! ToString(_n_)", "ToString(_n_)"),
            (CANONICAL, "return _n_.", "return _argument_."),
            (INDEX_GET, "a String", "a Symbol"),
            (INDEX_GET, "TypedArrayGetElement(_O_, _numericIndex_)", "TypedArrayGetElement(_Receiver_, _P_)"),
            (INDEX_HAS, "is not *undefined*", "is *undefined*"),
            (INDEX_HAS, "OrdinaryHasProperty(_O_, _P_)", "OrdinaryHasProperty(_O_, _numericIndex_)"),
            (INDEX_SET, "SameValue(_O_, _Receiver_)", "SameValue(_O_, _V_)"),
            (INDEX_SET, "Perform ? TypedArraySetElement", "Perform ! TypedArraySetElement"),
            (INDEX_SET, "IsValidIntegerIndex(_O_, _numericIndex_)", "IsValidIntegerIndex(_O_, _P_)"),
            (INDEX_SET, "OrdinarySet(_O_, _P_, _V_, _Receiver_)", "OrdinarySet(_O_, _P_, _Receiver_, _V_)"),
        ):
            rule = rules[key]
            changed = replace(rule, steps=tuple(s.replace(before, after) for s in rule.steps))
            with self.subTest(key=key, before=before):
                self.assertNotEqual(rule.steps, changed.steps)
                with self.assertRaises(ValueError):
                    emit(changed)
                with self.assertRaises(ValueError):
                    check_rule(changed, self.interfaces)

    def test_index_key_effects_follow_the_read_branches(self):
        rules = {r.clause: r for r in self.rules if r.clause in INDEX_KEYS}
        for key, before, after, expected in (
            (CANONICAL, "return *-0*", "return *+0*", "JSNumber::zero(false)"),
            (INDEX_SET, "is *true*, then", "is *false*, then", "if ! Object(t.id).same_value(receiver)"),
            (INDEX_SET, "Return *true*", "Return *false*", "done.map(λ _ => false)"),
            (INDEX_SET, "is *false*, return", "is *true*, return", "Some(false) => ordinary"),
            (INDEX_SET, "return *true*", "return *false*", "Some(false) => Eval::pure(Some(false))"),
        ):
            rule = rules[key]
            changed = replace(rule, steps=tuple(s.replace(before, after) for s in rule.steps))
            with self.subTest(key=key, before=before):
                self.assertNotIn(expected, emit(rule)[0])
                self.assertIn(expected, emit(changed)[0])
        for rule in rules.values():
            renamed = replace(rule, steps=tuple(s.replace("_numericIndex_", "_idx_").replace("_n_", "_number_")
                                               for s in rule.steps))
            self.assertEqual(emit(rule)[0], emit(renamed)[0])
            check_rule(renamed, self.interfaces)

    def test_element_access_keeps_both_units_negative_zero_and_the_call_order(self):
        verify({TYPED_ELEMENTS: self.generated[TYPED_ELEMENTS]})
        rules = {r.clause: r for r in self.rules if r.clause in TYPED_ELEMENT_OPS}
        for key, before, after in (
            (VALID_INDEX, "_O_.[[ViewedArrayBuffer]]", "_O_"),
            (VALID_INDEX, "not an integral Number", "not a Number"),
            (VALID_INDEX, "is *-0*", "is *+0*"),
            (VALID_INDEX, "&lt; *-0*", "&lt; *+0*"),
            (VALID_INDEX, "TypedArrayLength(_taRecord_)", "TypedArrayByteLength(_taRecord_)"),
            (VALID_INDEX, "ℝ(_index_)", "_index_"),
            (TYPED_GET, "IsValidIntegerIndex(_O_, _index_)", "IsValidIntegerIndex(_index_, _O_)"),
            (TYPED_GET, "return *undefined*", "return *false*"),
            (TYPED_GET, "× _elementSize_", "+ _elementSize_"),
            (TYPED_GET, " + _offset_", " + _elementSize_"),
            (TYPED_GET, "_byteIndexInBuffer_, _elementType_", "_index_, _elementType_"),
            (TYPED_SET, "? ToBigInt", "! ToBigInt"),
            (TYPED_SET, "Else, let _numValue_", "Else, let _other_"),
            (TYPED_SET, "? ToNumber(_value_)", "? ToNumber(_index_)"),
            (TYPED_SET, "× _elementSize_", "× _offset_"),
            (TYPED_SET, "_numValue_, *true*", "_value_, *true*"),
            (TYPED_SET, "~unordered~)", "~unordered~, *true*)"),
            (TYPED_SET, "Return ~unused~", "Return *undefined*"),
        ):
            original = rules[key]
            bad = replace(original, steps=tuple(s.replace(before, after) for s in original.steps))
            with self.subTest(key=key, changed=before):
                self.assertNotEqual(original.steps, bad.steps)
                with self.assertRaises(ValueError):
                    emit(bad)
                with self.assertRaises(ValueError):
                    check_rule(bad, self.interfaces)
        for key, order in ((VALID_INDEX, (0, 1)), (VALID_INDEX, (2, 3)), (TYPED_SET, (0, 2))):
            steps = list(rules[key].steps)
            i, j = order
            steps[i], steps[j] = steps[j], steps[i]
            with self.subTest(key=key, swap=order), self.assertRaises(ValueError):
                emit(replace(rules[key], steps=tuple(steps)))

    def test_element_access_plans_follow_the_selected_comparison_and_memory_order(self):
        rules = {r.clause: r for r in self.rules if r.clause in TYPED_ELEMENT_OPS}
        for key, before, after, expected in (
            (VALID_INDEX, " ≥ ", " > ", "i <= length"),
            (VALID_INDEX, "~unordered~", "~seq-cst~", "observe(view, SequentialRead"),
            (TYPED_GET, "*true*, ~unordered~", "*false*, ~unordered~", "false, UnorderedRead"),
            (TYPED_GET, "~unordered~", "~seq-cst~", "true, SequentialRead"),
            (TYPED_SET, "*true*, ~unordered~", "*false*, ~unordered~", "false, OrderUnordered"),
            (TYPED_SET, "~unordered~", "~seq-cst~", "true, SeqCst"),
        ):
            rule = rules[key]
            changed = replace(rule, steps=tuple(s.replace(before, after) for s in rule.steps))
            with self.subTest(key=key, after=after):
                self.assertNotIn(expected, emit(rule)[0])
                self.assertIn(expected, emit(changed)[0])
        for rule in rules.values():
            renamed = replace(rule, steps=tuple(s.replace("_elementSize_", "_width_").replace("_offset_", "_a_")
                                               .replace("_numValue_", "_converted_").replace("_length_", "_limit_")
                                               for s in rule.steps))
            self.assertEqual(emit(renamed)[0], emit(rule)[0])

    def test_constructor_effects_units_and_reaching_definitions(self):
        verify({TYPED_CREATION: self.generated[TYPED_CREATION]})
        rules = {r.clause: r for r in self.rules if r.clause in TYPED_CONSTRUCTION}
        for key, before, after in (
            (TYPED_INIT, "TypedArrayElementSize(_O_)", "TypedArrayElementSize(_buffer_)"),
            (TYPED_INIT, "ToIndex(_byteOffset_)", "ToIndex(_length_)"),
            (TYPED_INIT, "? ToIndex(_length_)", "! ToIndex(_length_)"),
            (TYPED_INIT, "modulo _elementSize_", "modulo _offset_"),
            (TYPED_INIT, "IsFixedLengthArrayBuffer(_buffer_)", "IsFixedLengthArrayBuffer(_O_)"),
            (TYPED_INIT, "and _bufferIsFixedLength_ is *false*", "and _bufferIsFixedLength_ is *true*"),
            (TYPED_INIT, "IsDetachedBuffer(_buffer_)", "IsDetachedBuffer(_O_)"),
            (TYPED_INIT, "ArrayBufferByteLength(_buffer_", "ArrayBufferByteLength(_O_"),
            (TYPED_INIT, "to ~auto~", "to 0"),
            (TYPED_INIT, "_bufferByteLength_ - _offset_", "_offset_ - _bufferByteLength_"),
            (TYPED_INIT, "Let _newByteLength_ be _newLength_", "Let _other_ be _newLength_"),
            (TYPED_INIT, "_newLength_ × _elementSize_", "_newLength_ + _elementSize_"),
            (TYPED_INIT, "_offset_ + _newByteLength_", "_offset_ + _newLength_"),
            (TYPED_INIT, "_newByteLength_ / _elementSize_", "_newByteLength_ / _offset_"),
            (TYPED_INIT, "[[ByteOffset]] to _offset_", "[[ByteOffset]] to _byteOffset_"),
            (TYPED_INIT, "Return ~unused~.", "Return _O_."),
            (TYPED_VALIDATE, "Perform ?", "Perform !"),
            (TYPED_VALIDATE, "[[TypedArrayName]]", "[[ViewedArrayBuffer]]"),
            (TYPED_VALIDATE, "(_O_, _order_)", "(_O_, ~seq-cst~)"),
            (TYPED_VALIDATE, "(_taRecord_) is *true*", "(_taRecord_) is *false*"),
            (TYPED_VALIDATE, "Return _taRecord_", "Return _O_"),
        ):
            original = rules[key]
            bad = replace(original, steps=tuple(s.replace(before, after) for s in original.steps))
            with self.subTest(key=key, changed=before):
                self.assertNotEqual(original.steps, bad.steps)
                with self.assertRaises(ValueError):
                    emit(bad)
                with self.assertRaises(ValueError):
                    check_rule(bad, self.interfaces)
        init = rules[TYPED_INIT]
        for first, second in ((2, 3), (6, 7), (3, 6), (13, 18), (20, 21)):
            changed = list(init.steps)
            changed[first], changed[second] = changed[second], changed[first]
            with self.subTest(swapped=(first, second)), self.assertRaises(ValueError):
                emit(replace(init, steps=tuple(changed)))

    def test_constructor_plans_follow_the_source(self):
        init = self.named["InitializeTypedArrayFromArrayBuffer"]
        output = emit(init)[0]
        renamed = replace(init, steps=tuple(s.replace("_newLength_", "_n_").replace("_offset_", "_start_")
                                            for s in init.steps))
        self.assertEqual(emit(renamed)[0], output)
        for before, after, expect in (
            ("~seq-cst~", "~unordered~", ".byte_length(UnorderedRead,"),
            ("_offset_ >", "_offset_ ≥", "else if n <= offset"),
            ("_newByteLength_ &lt; 0", "_newByteLength_ ≤ 0", "else if n <= offset"),
            ("_newByteLength_ >", "_newByteLength_ ≥", "if n <= offset + bytes"),
            ("*TypeError*", "*RangeError*", "error(RangeError).run(state)"),
        ):
            changed = replace(init, steps=tuple(s.replace(before, after) for s in init.steps))
            with self.subTest(changed=before):
                self.assertNotIn(expect, output)
                self.assertIn(expect, emit(changed)[0])
        for index in (2, 9, 14, 16, 19):
            lines = list(init.steps)
            lines[index] = lines[index].replace("*RangeError*", "*TypeError*")
            changed = emit(replace(init, steps=tuple(lines)))[0]
            self.assertEqual(changed.count("TypeError"), output.count("TypeError") + 1)

    def test_typed_views_validate_units_slots_brands_and_call_arguments(self):
        verify({path: self.generated[path] for path in (TYPED_WITNESS, TYPED_GETTERS)})
        by_key = {rule.clause: rule for rule in self.rules}
        for key, before, after in (
            (TYPED_RECORD, "(_buffer_, _order_)", "(_obj_, _order_)"),
            (TYPED_RECORD, "[[Object]]: _obj_", "[[Object]]: _buffer_"),
            (TYPED_OUT, "_O_.[[ArrayLength]] ×", "_O_.[[ByteLength]] ×"),
            (TYPED_OUT, "_byteOffsetStart_ +", "_bufferByteLength_ +"),
            (TYPED_LENGTH, "[[ArrayLength]]", "[[ByteLength]]"),
            (TYPED_LENGTH, " - _byteOffset_", " + _byteOffset_"),
            (TYPED_LENGTH, " / _elementSize_", " / _byteOffset_"),
            (TYPED_BYTES, "[[ByteLength]]", "[[ArrayLength]]"),
            (TYPED_BYTES, "(_taRecord_) is *false*", "(_taRecord_) is *true*"),
            (TYPED_COUNT, "Perform ?", "Perform !"),
            (TYPED_COUNT, "TypedArrayLength(_taRecord_)", "TypedArrayByteLength(_taRecord_)"),
            (TYPED_SIZE, "TypedArrayByteLength(_taRecord_)", "TypedArrayByteLength(_O_)"),
            (TYPED_OFFSET, "[[ByteOffset]]", "[[ByteLength]]"),
            (TYPED_BUFFER, "[[TypedArrayName]]", "[[DataView]]"),
            (LOCAL_SIZE, "*+0*", "*-0*"),
            (SHARED_SIZE, "is *false*", "is *true*"),
            (ANY_VIEW_OUT, "IsViewOutOfBounds(_viewRecord_)", "IsViewOutOfBounds(_taRecord_)"),
            (IS_VIEW, "[[ViewedArrayBuffer]]", "[[ArrayBufferData]]"),
        ):
            rule = by_key[key]
            bad = replace(rule, steps=tuple(s.replace(before, after) for s in rule.steps))
            with self.subTest(key=key, change=before):
                self.assertNotEqual(rule.steps, bad.steps)
                for action in (emit, lambda r: check_rule(r, self.interfaces)):
                    with self.assertRaises(ValueError):
                        action(bad)

    def test_typed_getters_lower_the_order_and_the_specific_exception(self):
        keys = (TYPED_COUNT, TYPED_SIZE, TYPED_OFFSET, SHARED_SIZE, ANY_VIEW_OUT)
        for rule in self.rules:
            if rule.clause in keys:
                with self.subTest(key=rule.clause):
                    other = replace(rule, steps=tuple(s.replace("~seq-cst~", "~unordered~") for s in rule.steps))
                    self.assertNotIn("UnorderedRead", emit(rule)[0])
                    self.assertEqual(emit(other)[0].count("UnorderedRead"), 2 if rule.clause == ANY_VIEW_OUT else 1)
            if rule.clause in (LOCAL_SIZE, SHARED_SIZE):
                changed = replace(rule, steps=tuple(s.replace("*TypeError*", "*RangeError*") for s in rule.steps))
                self.assertNotIn("RangeError", emit(rule)[0])
                self.assertIn("m.vm.ops.error(RangeError)", emit(changed)[0])

    def test_view_steps_pin_slot_refinement_and_snapshot(self):
        verify({path: self.generated[path] for path in (VIEW_WITNESS, VIEW_GETTERS)})
        by_key = {r.clause: r for r in self.rules}
        for key, before, after in (
            (VIEW_RECORD, "(_buffer_, _order_)", "(_obj_, _order_)"),
            (VIEW_RECORD, "[[Object]]: _obj_", "[[Object]]: _buffer_"),
            (VIEW_RECORD, "[[CachedBufferByteLength]]: _byteLength_", "[[CachedBufferByteLength]]: ~detached~"),
            (VIEW_OUT, "is a non-negative integer", "is a math value"),
            (VIEW_OUT, "_byteOffsetStart_ +", "_bufferByteLength_ +"),
            (VIEW_OUT, "_byteOffsetEnd_ >", "_byteOffsetStart_ >"),
            (VIEW_LENGTH, "is not ~auto~", "is ~auto~"),
            (VIEW_LENGTH, " - _byteOffset_", " + _byteOffset_"),
            (VIEW_BUFFER, "[[ViewedArrayBuffer]].", "[[ByteLength]]."),
            (VIEW_SIZE, "Perform ?", "Perform !"),
            (VIEW_SIZE, "GetViewByteLength(_viewRecord_)", "GetViewByteLength(_O_)"),
            (VIEW_OFFSET, "[[DataView]]", "[[ByteLength]]"),
            (VIEW_OFFSET, "[[ByteOffset]]", "[[ByteLength]]"),
        ):
            rule = by_key[key]
            bad = replace(rule, steps=tuple(s.replace(before, after) for s in rule.steps))
            with self.subTest(key=key, change=before):
                self.assertNotEqual(rule.steps, bad.steps)
                for action in (emit, lambda r: check_rule(r, self.interfaces)):
                    with self.assertRaises(ValueError):
                        action(bad)

    def test_methods_require_the_right_order_types_and_arguments(self):
        verify({path: self.generated[path] for path in (VIEW_IO, VIEW_BUILTINS)})
        by_key = {r.clause: r for r in self.rules}
        for key, before, after in (
            (VIEW_READ, "? ToIndex", "! ToIndex"),
            (VIEW_READ, "ToBoolean(_isLittleEndian_)", "ToBoolean(_requestIndex_)"),
            (VIEW_READ, "_getIndex_ + _viewOffset_", "_viewOffset_ + _viewOffset_"),
            (VIEW_READ, "Element Size", "Content Type"),
            (VIEW_READ, "_bufferIndex_, _type_", "_getIndex_, _type_"),
            (VIEW_WRITE, "? ToNumber", "? ToBigInt"),
            (VIEW_WRITE, "ToBigInt(_value_)", "ToBigInt(_requestIndex_)"),
            (VIEW_WRITE, "Else, let _numberValue_", "Else, let _other_"),
            (VIEW_WRITE, "Return *undefined*", "Return ~unused~"),
            (VIEW_WRITE, "_numberValue_, *false*", "_value_, *false*"),
            ("sec-dataview.prototype.getfloat16", "_littleEndian_, ~float16~", "*true*, ~float16~"),
            ("sec-dataview.prototype.setbigint64", ", _value_).", ", _byteOffset_)."),
        ):
            rule = by_key[key]
            bad = replace(rule, steps=tuple(s.replace(before, after) for s in rule.steps))
            with self.subTest(key=key, change=before):
                self.assertNotEqual(bad, rule)
                for action in (emit, lambda r: check_rule(r, self.interfaces)):
                    with self.assertRaises(ValueError):
                        action(bad)
        write = by_key[VIEW_WRITE]
        # Hoisting the witness before ToNumber would miss a resize during valueOf.
        reordered = list(write.steps)
        reordered.insert(3, reordered.pop(next(i for i, s in enumerate(reordered) if "MakeDataView" in s)))
        with self.assertRaises(ValueError):
            emit(replace(write, steps=tuple(reordered)))

    def test_methods_translate_defaults_tags_and_memory_orders(self):
        by_key = {r.clause: r for r in self.rules}
        for key, before, after, output in (
            (VIEW_READ, "_elementSize_ >", "_elementSize_ ≥", "limit <= index.value"),
            (VIEW_READ, "*RangeError*", "*TypeError*", "limit < index.value + t.row().size {\n                    p.views.vm.ops.error(TypeError)"),
            (VIEW_WRITE, "~unordered~", "~seq-cst~", "SeqCst"),
            (VIEW_WRITE, "_numberValue_, *false*", "_numberValue_, *true*", "number, true, OrderUnordered"),
            ("sec-dataview.prototype.getfloat16", "*false*", "*true*", "None => Boolean(true)"),
            ("sec-dataview.prototype.setbigint64", "~bigint64~", "~biguint64~", "EBigUint64"),
        ):
            rule = by_key[key]
            changed = replace(rule, steps=tuple(s.replace(before, after) for s in rule.steps))
            with self.subTest(key=key, change=before):
                self.assertNotIn(output, view_model.operation(rule))
                self.assertIn(output, view_model.operation(changed))

    def test_data_view_comparisons_and_errors_reach_the_model(self):
        by_key = {r.clause: r for r in self.rules}
        for key, before, after, output in (
            (VIEW_OUT, "_byteOffsetStart_ >", "_byteOffsetStart_ ≥", "n <= start ||"),
            (VIEW_OUT, " or ", " and ", "n < start && n < stop"),
            (VIEW_OFFSET, "~seq-cst~", "~unordered~", "UnorderedRead"),
            (VIEW_SIZE, "*TypeError*", "*RangeError*", "error(RangeError)"),
        ):
            rule = by_key[key]
            changed = replace(rule, steps=tuple(s.replace(before, after) for s in rule.steps))
            with self.subTest(key=key):
                self.assertNotIn(output, view_model.operation(rule))
                self.assertIn(output, view_model.operation(changed))

    def test_buffer_steps_pin_aliases_flags_and_event_links(self):
        verify({BUFFER: self.generated[BUFFER]})
        for name, before, after in (
            ("AgentSignifier", "Signifier", "LittleEndian"),
            ("IsDetachedBuffer", "*null*", "*undefined*"),
            ("IsFixedLengthArrayBuffer", "MaxByteLength", "ByteLength"),
            ("IsSharedArrayBuffer", "a Shared Data Block", "a Data Block"),
            ("IsGrowableSharedArrayBuffer", " and ", " or "),
            ("GetRawBytesFromSharedBlock", "_AR_.[[CandidateExecution]]", "_agent_.[[CandidateExecution]]"),
            ("GetRawBytesFromSharedBlock", "whose [[AgentSignifier]]", "whose [[LittleEndian]]"),
            ("GetRawBytesFromSharedBlock", "AgentSignifier()", "AgentSignifier(_AR_)"),
            ("GetRawBytesFromSharedBlock", " and IsNoTear", " or IsNoTear"),
            ("GetRawBytesFromSharedBlock", "let _noTear_ be *false*", "let _flag_ be *false*"),
            ("GetRawBytesFromSharedBlock", "length _elementSize_", "length _byteIndex_"),
            ("GetRawBytesFromSharedBlock", "[[NoTear]]: _noTear_", "[[NoTear]]: _isTypedArray_"),
            ("GetRawBytesFromSharedBlock", "[[Event]]: _readEvent_", "[[Event]]: _execution_"),
            ("GetRawBytesFromSharedBlock", "[[ChosenValue]]: _rawValue_", "[[ChosenValue]]: _readEvent_"),
            ("GetRawBytesFromSharedBlock", "_eventsRecord_.[[EventList]]", "_execution_.[[EventList]]"),
            ("ArrayBufferByteLength", "ArrayBufferByteLengthData", "ArrayBufferData"),
            ("ArrayBufferByteLength", ", 0, ~biguint64~", ", 1, ~biguint64~"),
            ("ArrayBufferByteLength", "~biguint64~", "~bigint64~"),
            ("ArrayBufferByteLength", "*true*, _order_", "*false*, _order_"),
            ("GetValueFromBuffer", "Assert: _block_", "Assert: _arrayBuffer_"),
            ("GetValueFromBuffer", "(inclusive)", "(exclusive)"),
            ("GetValueFromBuffer", "_byteIndex_ +", "_elementSize_ +"),
            ("GetValueFromBuffer", "is not present", "is present"),
            ("GetValueFromBuffer", "is _elementSize_", "is _byteIndex_"),
            ("SetValueInBuffer", "is a BigInt if", "is a Number if"),
            ("SetValueInBuffer", "NumericToRawBytes(_type_", "NumericToRawBytes(_order_"),
            ("SetValueInBuffer", "[[Payload]]: _rawBytes_", "[[Payload]]: _value_"),
            ("SetValueInBuffer", "[[ElementSize]]: _elementSize_", "[[ElementSize]]: _byteIndex_"),
            ("SetValueInBuffer", "_block_[_byteIndex_]", "_block_[_elementSize_]"),
        ):
            rule = self.named[name]
            bad = replace(rule, steps=tuple(s.replace(before, after) for s in rule.steps))
            with self.subTest(name=name, change=before):
                self.assertNotEqual(rule.steps, bad.steps)
                for action in (emit, lambda r: check_rule(r, self.interfaces)):
                    with self.assertRaises(ValueError):
                        action(bad)
        rule = self.named["GetRawBytesFromSharedBlock"]
        reorder = (*rule.steps[:-3], rule.steps[-2], rule.steps[-3], rule.steps[-1])
        with self.assertRaises(ValueError):
            emit(replace(rule, steps=reorder))

    def test_buffer_aliases_are_local_and_shared_reads_are_typed(self):
        for name in ("AgentSignifier", "GetRawBytesFromSharedBlock", "ArrayBufferByteLength",
                     "GetValueFromBuffer", "SetValueInBuffer"):
            rule = self.named[name]
            renamed = replace(rule, steps=tuple(s.replace("_AR_", "_agentRecord_") for s in rule.steps))
            self.assertNotEqual(renamed.steps, rule.steps)
            self.assertEqual(emit(renamed), emit(rule))
            check_rule(renamed, self.interfaces)
        rule = self.named["GetValueFromBuffer"]
        alias = replace(rule, steps=tuple(s.replace("_AR_", "_block_") for s in rule.steps))
        with self.assertRaises(ValueError):
            emit(alias)
        shared = self.interfaces["GetRawBytesFromSharedBlock"]
        self.assertEqual(shared.inputs, ("SharedBlock", "Index", "ArrayElement", "Boolean", "ReadOrder"))
        read, write = (self.interfaces[n] for n in ("GetValueFromBuffer", "SetValueInBuffer"))
        self.assertEqual((read.required, write.required), (5, 6))
        self.assertEqual((read.inputs[-2], write.inputs[-2]), ("ReadOrder", "MemoryOrder"))
        for rule in self.index["rules"]:
            if rule["name"] in ("ArrayBufferByteLength", "GetValueFromBuffer"):
                site, = [c for s in rule["steps"] for c in s["calls"] if c["name"] == "GetRawBytesFromSharedBlock"]
                arg = site["arguments"][0]
                self.assertEqual((arg["inferred"], arg["expected"], arg["refine"]), ("SharedBlock", "SharedBlock", False))

    def test_esmeta_buffer_fields_prose_and_broad_types(self):
        for name in ("ArrayBufferByteLength", "GetValueFromBuffer", "SetValueInBuffer", "GetRawBytesFromSharedBlock"):
            rule = self.named[name]
            broad = rule.header.replace("a non-negative integer", "a math value")
            self.assertIn("natural number", check_header(rule, broad))
            with self.assertRaisesRegex(ValueError, "signature mismatch"):
                check_header(rule, broad, strict=True)
            with self.assertRaises(ValueError):
                check_header(rule, broad.replace("~unordered~", "~init~"))
        rule = self.named["AgentSignifier"]
        var = {"Variable": {"name": "AR", "nt": None}}
        owner = {"Access": {"base": var, "name": "Signifier", "kind": {"Field": {}}, "form": {"Dot": {}}}}
        steps = [{"LetStep": {"variable": var, "expr": {"ReferenceExpression": {"ref": {"AgentRecord": {}}}}}},
                 {"ReturnStep": {"expr": {"ReferenceExpression": {"ref": owner}}}}]
        body = {"BlockStep": {"block": {"StepBlock": {
            "steps": [{"SubStep": {"directive": None, "step": s}} for s in steps]}}}}
        self.assertEqual(buffer_tree.compare(rule, body, [], []), [])
        with self.assertRaisesRegex(ValueError, "unaccounted"):
            buffer_tree.compare(rule, body, ["ignored"], [])
        owner["Access"]["name"] = "LittleEndian"
        with self.assertRaisesRegex(ValueError, "buffer step 2"):
            buffer_tree.compare(rule, body, [], [])

    def test_byte_sources_bind_exact_formats_and_conversions(self):
        verify({RAW_BYTES: self.generated[RAW_BYTES]})
        for name, before, after in (
            ("NumericToRawBytes", "roundTiesToEven", "roundTiesToAway"),
            ("NumericToRawBytes", "the 4 bytes", "the 8 bytes"),
            ("NumericToRawBytes", "binary64 format encoding", "binary32 format encoding"),
            ("NumericToRawBytes", "always choose", "sometimes choose"),
            ("NumericToRawBytes", "distinguishable *NaN*", "chosen *NaN*"),
            ("NumericToRawBytes", "Conversion Operation", "Element Size"),
            ("NumericToRawBytes", "ℝ(! ", "ℝ(? "),
            ("NumericToRawBytes", "ℝ(! ", "ℝ("),
            ("NumericToRawBytes", "! _conversionOperation_", "! _other_"),
            ("NumericToRawBytes", "_conversionOperation_(_value_)", "_conversionOperation_(_type_)"),
            ("NumericToRawBytes", "≥ 0", "> 0"),
            ("NumericToRawBytes", "two's complement ", ""),
            ("NumericToRawBytes", "is *false*", "is *true*"),
            ("RawBytesToNumeric", "little-endian bit string", "big-endian bit string"),
            ("RawBytesToNumeric", "reverse the order", "retain the order"),
            ("RawBytesToNumeric", "binary32 value", "binary16 value"),
            ("RawBytesToNumeric", "is a NaN", "is finite"),
            ("RawBytesToNumeric", "IsUnsignedElementType", "IsBigIntElementType"),
            ("RawBytesToNumeric", "an unsigned", "a signed"),
            ("RawBytesToNumeric", "_elementSize_ × 8", "_elementSize_ × 4"),
            ("RawBytesToNumeric", "return the BigInt", "return the Number"),
        ):
            rule = self.named[name]
            bad = replace(rule, steps=tuple(s.replace(before, after) for s in rule.steps))
            with self.subTest(name=name, change=before):
                self.assertNotEqual(rule.steps, bad.steps)
                for action in (emit, lambda r: check_rule(r, self.interfaces)):
                    with self.assertRaises(ValueError):
                        action(bad)

    def test_conversion_column_counts_as_one_dynamic_site(self):
        rows = [r for r in self.index["rules"] if r["name"] == "NumericToRawBytes"]
        site, = [c for s in rows[0]["steps"] for c in s["calls"]]
        self.assertEqual((site["kind"], site["text"], site["marker"]),
                         ("closure", "_conversionOperation_(_value_)", "!"))
        self.assertEqual(site["targets"], {r["operation"]: r["tag"] for r in self.index["elements"]["rows"]
                                           if r["operation"]})
        self.assertEqual(len(site["targets"]), 9)
        for name, tag in site["targets"].items():
            text = source_map.uses(self.index, name)
            self.assertIn(f"conversion column for ~{tag}~", text)
            self.assertIn("ArrayElement::convert", text)
        rule = self.named["NumericToRawBytes"]
        renamed = replace(rule, steps=tuple(line.replace("_conversionOperation_", "_convert_")
                                             for line in rule.steps))
        self.assertEqual(emit(renamed), emit(rule))
        tests = check_rule(renamed, self.interfaces)
        dynamic, = [data for _, sites in tests.values() for _, data in sites]
        self.assertEqual(dynamic["name"], "_convert_")
        bad = dict(self.interfaces)
        for name in site["targets"]:
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "conversion signature"):
                check_rule(rule, {**bad, name: replace(bad[name], result="Boolean")})

    def test_structured_closure_preserves_bang_and_argument(self):
        def var(name):
            return {"Variable": {"name": name, "nt": None}}

        def expr(name="convert", arg="n", check=False):
            invoke = {"InvokeAbstractClosureExpression": {"ref": var(name),
                      "args": [{"ReferenceExpression": {"ref": var(arg)}}]}}
            abrupt = {"ReturnIfAbruptExpression": {"expr": invoke, "check": check}}
            cast = {"ConversionExpression": {"op": {"ToMath": {}}, "expr": abrupt, "form": {"SyntaxLiteral": {}}}}
            return {"LetStep": {"variable": var("z"), "expr": cast}}

        found = []
        info = scan(expr(), sites=found)
        self.assertEqual((found, info.assertions), ([("closure", "_convert_", "!", 1)], 1))
        self.assertEqual(raw_tree.closure(expr(), "convert", "n", {"n", "convert"}), "z")
        for wrong in (expr(check=True), expr("other"), expr(arg="other")):
            with self.assertRaises(ValueError):
                raw_tree.closure(wrong, "convert", "n", set())
        with self.assertRaises(ValueError):
            raw_tree.closure(expr(), "convert", "n", {"z"})

    def test_element_types_keep_the_exact_source_rows(self):
        lines = SNAPSHOT.splitlines()
        table = self.index["elements"]
        self.assertEqual(table["generated"][0]["file"], "typed_array.hthr")
        self.assertEqual({r["tag"] for r in table["rows"]}, element_table.TAGS.keys())
        for row in table["rows"]:
            raw = "\n".join(lines[row["line"] - 1:row["line"] - 1 + row["count"]])
            self.assertTrue(raw.strip().startswith("<tr>") and raw.strip().endswith("</tr>"))
            self.assertIn("<dfn>%" + row["name"] + "%</dfn>", raw)
            self.assertIn("~" + row["tag"] + "~", raw)
            first = row["upstream"]
            self.assertIn(catalogue.source_link(self.index, first, first + row["count"] - 1),
                          catalogue.render(self.index))

    def test_element_table_requires_every_column_once(self):
        body = source_map.source_table(SNAPSHOT, element_table.TABLE)
        self.assertEqual(len(element_table.read(body)), 12)
        for old, new in (("Element Type", "Element Size"), ("Int8Array<br>", "Uint8Array<br>"),
                         ("~uint16~", "~uint32~"), ("ToInt16", "ToUint16"),
                         ("IEEE floating point", "integer"), ("<tr>", "<tr x>"),
                         ("<td>", "<td></td><td>"), ("</table>", "<tr></tr></table>")):
            self.assertIn(old, body)
            with self.subTest(old=old), self.assertRaises(ValueError):
                element_table.read(body.replace(old, new, 1))
        a, b = list(element_table.spans(body))[:2]
        lines = body.splitlines()
        lines[a[0] - 1:a[1]] = lines[b[0] - 1:b[1]]
        with self.assertRaisesRegex(ValueError, "duplicate"):
            element_table.read("\n".join(lines))

    def test_element_decisions_keep_members_and_order(self):
        signed = self.named["IsUnsignedElementType"]
        order = self.named["IsNoTearConfiguration"]
        lookup = self.named["TypedArrayElementSize"]
        for rule, old, new in (
            (signed, "~uint16~", "~int1~"), (signed, "~uint16~", "~uint8~"),
            (signed, ", or ", ", and "), (signed, "*false*", "*true*"),
            (lookup, "TypedArrayName", "ViewedArrayBuffer"), (lookup, "Element Size", "Element Type"),
            (order, "IsBigIntElementType", "IsCallable"), (order, " and ", " or "),
            (order, "~init~", "~unordered~"), (order, "_order_", "_type_"),
        ):
            steps = tuple(s.replace(old, new) for s in rule.steps)
            self.assertNotEqual(steps, rule.steps)
            with self.subTest(old=old), self.assertRaises(ValueError):
                element_model.operation(replace(rule, steps=steps))
        swaps = tuple(s.replace("~uint16~", "~int16~") for s in signed.steps)
        code = element_model.operation(replace(signed, steps=swaps))
        self.assertIn("EInt16 => true", code)
        self.assertNotIn("EUint16", code)
        revised = tuple(s.replace("neither ~init~ nor ~unordered~", "~seq-cst~") for s in order.steps)
        proof = element_model.comparison(replace(order, steps=revised))
        self.assertIn("o == SeqCst", proof)
        self.assertIn("t.candidate_no_tear(o) = t.no_tear(o)", proof)

    def test_structured_element_predicates_check_arguments_and_polarity(self):
        arg = {"ReferenceExpression": {"ref": {"Variable": {"name": "type", "nt": None}}}}
        enum = {"EnumLiteral": {"name": "int8"}}
        data = {"negation": False, "left": [arg], "right": [enum]}
        def read(modified):
            return element_tree.contains({"IsAreCondition": modified}, "type", False)
        self.assertEqual(read(data), ["int8"])
        for edit in ({"negation": True}, {"right": []}, {"right": [enum, enum]},
                     {"left": [arg, arg]}, {"left": [enum]}):
            with self.subTest(edit=edit), self.assertRaises(ValueError):
                read({**data, **edit})

    def test_callable_proxy_refinements(self):
        rule = next(r for r in self.index["rules"] if r["name"] == "GetFunctionRealm")
        bound, validate, recurse = (c for s in rule["steps"] for c in s["calls"])
        self.assertFalse(bound["arguments"][0]["refine"])
        self.assertEqual(validate["arguments"][0]["refined"], "CallableProxy")
        target = recurse["arguments"][0]
        self.assertEqual((target["inferred"], target["refined"]), ("Object|Null", "Function"))
        self.assertEqual([list(p) for p in target["evidence"]], [[3, 1], [3, 2], [3, 3]])
        self.assertEqual([list(p) for p in target["assertions"]], [[3, 3]])

    def test_realm_chain_guards_and_bindings(self):
        verify({REALMS: generate(self.rules)[REALMS]})
        chain = self.named["GetFunctionRealm"]
        for steps in [
            (*chain.steps[:8], *chain.steps[9:]),  # Proxy target need not be a function without the assertion.
            (*chain.steps[:5], chain.steps[5].replace("Proxy exotic", "bound function exotic"), *chain.steps[6:]),
            (*chain.steps[:2], chain.steps[2].replace("bound function exotic object", "function object"), *chain.steps[3:]),
        ]:
            bad = replace(chain, steps=steps)
            with self.assertRaises(ValueError):
                emit(bad)
            with self.assertRaises(ValueError):
                check_rule(bad, self.interfaces)
        for line, old, wrong in [(5, "?", "!"), (7, "?", "!"), (8, "ProxyTarget", "ProxyHandler"),
                                 (10, "_proxyTarget_", "_obj_"), (11, "current", "outer")]:
            steps = list(chain.steps)
            steps[line - 1] = steps[line - 1].replace(old, wrong)
            with self.subTest(line=line), self.assertRaises(ValueError):
                emit(replace(chain, steps=tuple(steps)))

    def test_ordinary_creation_reads_the_source_flags_and_slot_order(self):
        basic = self.named["MakeBasicObject"]
        closed = replace(basic, steps=tuple(s.replace("*true*", "*false*") for s in basic.steps))
        self.assertIn("Data(Boolean(false))", emit(closed)[0])
        create = self.named["OrdinaryObjectCreate"]
        reorder = replace(create, steps=tuple(s.replace("[[Prototype]], [[Extensible]]",
                                                        "[[Extensible]], [[Prototype]]") for s in create.steps))
        self.assertIn("[ExtensibleName, PrototypeName, ..extra]", emit(reorder)[0])
        for rule, old, new in [
            (basic, "[[PrivateElements]]", "[[Prototype]]"),
            (basic, "each name", "some name"),
            (basic, "not be overriding", "be overriding"),
            (basic, "default ordinary", "default exotic"),
            (create, "[[Prototype]],", "[[Extensible]],"),
            (create, "to _proto_", "to *null*"),
            (self.named["OrdinaryCreateFromConstructor"], "? GetPrototype", "! GetPrototype"),
            (self.named["OrdinaryCreateFromConstructor"], "let _slotsList_", "let _proto_"),
        ]:
            changed = tuple(s.replace(old, new) for s in rule.steps)
            self.assertNotEqual(changed, rule.steps)
            with self.subTest(rule=rule.name, old=old), self.assertRaises(ValueError):
                emit(replace(rule, steps=changed))

    def test_bitwise_dispatch_and_integer_flow(self):
        rule = self.named["BigIntBitwiseOp"]
        loop = next(r for r in self.index["rules"] if r["name"] == rule.name)
        calls = [c for s in loop["steps"] for c in s["calls"]]
        self.assertEqual([c["name"] for c in calls], ["BinaryAnd", "BinaryOr", "BinaryXor"] * 2)
        for call in calls:
            self.assertEqual([a["inferred"] for a in call["arguments"]], ["BinaryDigit"] * 2)
        for old, wrong in [
            ("_x_ to ℝ(_x_)", "_x_ to ℝ(_y_)"),
            ("Let _shift_", "Let _result_"),
            ("_x_ = -1", "_y_ = -1"),
            ("_y_ modulo 2", "_y_ modulo 3"),
            ("_xDigit_, _yDigit_", "_x_, _y_"),
            ("_result_ + 2", "_result_ - 2"),
            ("_shift_ + 1", "_shift_ + 2"),
            ("- _yDigit_", "- _xDigit_"),
            ("_xDigit_) / 2", "_xDigit_) / 3"),
            ("`^`", "`|`"),
            ("_tmp_ ≠ 0", "_tmp_ = 0"),
            ("_result_ - 2", "_result_ + 2"),
            ("for _result_", "for _shift_"),
        ]:
            edited = replace(rule, steps=tuple(line.replace(old, wrong) for line in rule.steps))
            self.assertNotEqual(edited, rule)
            with self.subTest(old=old), self.assertRaises(ValueError):
                emit(edited)
        renamed = replace(rule, steps=tuple(line.replace("_xDigit_", "_low_") for line in rule.steps))
        self.assertEqual(emit(renamed), emit(rule))
        changed = replace(rule, steps=tuple(line.replace("BinaryOr(", "BinaryXor(") for line in rule.steps))
        self.assertNotEqual(emit(changed), emit(rule))

    def test_digit_signatures_and_literal_shapes(self):
        rule = self.named["BinaryXor"]
        wide = rule.header.replace("0 or 1", "a math value")
        self.assertTrue(check_header(rule, wide))
        for text, strict in [(wide, True), (rule.header.replace("0 or 1", "a math value", 1), False)]:
            with self.assertRaises(ValueError):
                check_header(rule, text, strict=strict)
        for bad in (True, 1.0, 2, "1"):
            with self.assertRaises(ValueError):
                bitwise_tree.bit({"DecimalMathValueLiteral": {"n": bad}})
        for token in ("&amp;", "&&", "~", "AND"):
            with self.assertRaises(ValueError):
                bitwise_tree.code({"CodeLiteral": {"code": token}})

    def test_draft_inlined_bitwise_operations(self):
        raw = bitwise_model.SNAPSHOT.read_text(encoding="utf-8")
        code = bitwise_model.generate(raw, draft.REVISION)
        self.assertEqual(code, bitwise_model.OUTPUT.read_text(encoding="utf-8"))
        with self.assertRaises(ValueError):
            bitwise_model.generate(raw + "\n", draft.REVISION)
        with self.assertRaises(ValueError):
            bitwise_model.inlined(raw + SNAPSHOT)
        rule, = read_algorithms(raw, headers=bitwise_model.DRAFT, productions={})
        for old, new in [("inclusive OR", "exclusive OR"), ("_signBit_", "_x_"),
                         ("× _resultBit_", "× _yBit_"), ("(_x_ modulo 2)", "_xBit_")]:
            edited = replace(rule, steps=tuple(s.replace(old, new) for s in rule.steps))
            with self.subTest(old=old), self.assertRaises(ValueError):
                bitwise_model.loop(edited, draft=True)

    def test_shift_guards_and_bindings(self):
        left = self.named["BigInt::leftShift"]
        right = self.named["BigInt::signedRightShift"]
        for rule, old, wrong in [
            (left, "If _y_", "If _x_"),
            (left, "&lt;", "&gt;"),
            (left, "floor", "truncate"),
            (left, "-ℝ(_y_)", "ℝ(_y_)"),
            (left, "2<sup>", "3<sup>"),
            (left, "*2*", "*3*"),
            (left, "<sup>_y_", "<sup>_x_"),
            (left, "ℝ(_x_)", "ℝ(_missing_)"),
            (right, "-_y_", "-_missing_"),
            (right, "-_y_", "-_y_, _x_"),
            (right, "-_y_", "F(_y_)"),
        ]:
            steps = tuple(s.replace(old, wrong) for s in rule.steps)
            self.assertNotEqual(steps, rule.steps)
            with self.subTest(op=rule.name, old=old), self.assertRaises(ValueError):
                emit(replace(rule, steps=steps))

    def test_partial_arithmetic_guards_and_bindings(self):
        divide = self.named["BigInt::divide"]
        remainder = self.named["BigInt::remainder"]
        power = self.named["BigInt::exponentiate"]
        for rule, old, wrong in [
            (divide, "If _y_", "If _x_"),
            (divide, "ℝ(_y_)", "ℝ(_x_)"),
            (divide, "truncate", "floor"),
            (divide, "truncate(_quotient_)", "truncate(_y_)"),
            (divide, "Let _quotient_", "Let _y_"),
            (remainder, "_d_ × _q_", "_d_ × _quotient_"),
            (remainder, "Let _q_", "Let _quotient_"),
            (power, "If _exponent_", "If _base_"),
            (power, "&lt;", "="),
            (power, ", throw", " and _base_ = *0*<sub>ℤ</sub>, throw"),
            (power, "the power _exponent_", "the power _base_"),
        ]:
            steps = tuple(s.replace(old, wrong) for s in rule.steps)
            self.assertNotEqual(steps, rule.steps)
            with self.subTest(op=rule.name, old=old), self.assertRaises(ValueError):
                emit(replace(rule, steps=steps))
        renamed = tuple(s.replace("_quotient_", "_q_") for s in divide.steps)
        self.assertEqual(emit(divide), emit(replace(divide, steps=renamed)))
        for rule in (divide, power):
            steps = rule.steps[1:]
            with self.subTest(rule=rule.name), self.assertRaisesRegex(ValueError, "not excluded"):
                emit(replace(rule, steps=steps))
        for line in remainder.steps[2:]:
            self.assertEqual(calls(line), [])
        with self.assertRaisesRegex(ValueError, "unrecognized call"):
            calls("1. Return _n_ - (Foo(_q_) × _d_).")
        self.assertEqual([s.name for s in calls("1. Return Foo(_q_).")], ["Foo"])

    def test_throw_only_contract_and_identical_steps(self):
        rule = self.named["BigInt::unsignedRightShift"]
        contract = self.interfaces[rule.name]
        self.assertEqual((contract.kind, contract.result, contract.completion), ("numeric", "Never", True))
        self.assertIn("Eval<S, Empty>", emit(rule)[0])
        with self.assertRaisesRegex(ValueError, "exit"):
            emit(replace(rule, steps=("1. Return _x_.",)))
        with self.assertRaisesRegex(ValueError, "throw-only"):
            partial_tree.witness(rule, {"ReturnStep": {"expr": {"BigIntLiteral": {"bigInt": 0}}}})
        head = {"baseTy": "a BigInt", "name": "unsignedRightShift"}
        yes = ("other filename", {"head": {"NumericMethodHead": head}})
        no = (rule.name, {"head": {"NumericMethodHead": {**head, "baseTy": "a Number"}}})
        self.assertEqual(receiver_tree.matches(rule, [no, yes]), [yes])
        self.assertEqual(receiver_tree.matches(rule, [no]), [])
        self.assertEqual(len(receiver_tree.matches(rule, [yes, yes])), 2)

    def test_structured_arithmetic_excludes_unproved_cases(self):
        def ref(name):
            return {"ReferenceExpression": {"ref": {"Variable": {"name": name, "nt": None}}}}

        def convert(op, arg):
            return {"ConversionExpression": {"op": {op: {}}, "expr": arg, "form": {"SyntaxLiteral": {}}}}

        names = {"a": "x", "b": "y"}
        div = {"BinaryExpression": {"op": {"Div": {}}, "left": convert("ToMath", ref("a")),
                                    "right": convert("ToMath", ref("b"))}}
        with self.assertRaisesRegex(ValueError, "guarded"):
            partial_tree.quotient(div, names, {("nonzero", "a")})
        ratio = partial_tree.quotient(div, names, {("nonzero", "b")})
        self.assertIn("Rat::recip(Rat::of_int(y))", ratio)
        for op in ("Truncate", "Floor"):
            convert_q = convert("ToBigInt", {"MathFuncExpression": {"op": {op: {}}, "args": [ref("r")]}})
            with self.assertRaises(ValueError):
                partial_tree.integer(convert_q, names, {}, set())
            if op == "Truncate":
                self.assertEqual(partial_tree.integer(convert_q, names, {"r": ratio}, set()),
                                 f"JSIndex::truncate({ratio})")
            else:
                with self.assertRaisesRegex(ValueError, "truncate"):
                    partial_tree.integer(convert_q, names, {"r": ratio}, set())
        power = {"MathOpExpression": {"op": {"Pow": {}}, "args": [ref("a"), ref("b")]}}
        with self.assertRaisesRegex(ValueError, "natural exponent"):
            partial_tree.integer(power, names, {}, {("natural", "a")})
        zero = {"BinaryCondition": {"left": ref("b"), "op": {"Eq": {}}, "right": {"BigIntLiteral": {"bigInt": 0}}}}
        self.assertEqual(partial_tree.comparison(zero, names)[1], ("nonzero", "b"))
        both = {"CompoundCondition": {"op": {"And": {}}, "left": zero, "right": zero}}
        self.assertIsNone(partial_tree.comparison(both, names)[1])
        zero["BinaryCondition"]["right"]["BigIntLiteral"]["bigInt"] = False
        with self.assertRaises(ValueError):
            partial_tree.comparison(zero, names)

    def test_numeric_methods_read_bigint_operands_in_order(self):
        variables = {"_x_": "x", "_y_": "y"}
        for text, code in (("_x_ - _y_ × _x_", "x - y * x"),
                           ("-(_y_ - _x_)", "-(y - x)"),
                           ("_y_ - (_y_ - _x_)", "y - (y - x)"),
                           ("(_x_ + _y_) × *2*<sub>ℤ</sub>", "(x + y) * 2")):
            self.assertEqual(arithmetic_model.expression(text, variables), code)
        for bad in ("_y_ +", "2", "*2*<sub>𝔽</sub>", "_z_", "_x_ _y_", "_x_ / _y_",
                    "_x_ % _y_", "(_x_", "_y_)", "_x_(1)", "_x_ = _x_"):
            with self.subTest(text=bad), self.assertRaises(ValueError):
                arithmetic_model.expression(bad, variables)
        minus = self.named["BigInt::subtract"]
        renamed = replace(minus, parameters=(("_a_", "_x_"), ("_b_", "_y_")),
                          steps=("1. Return _b_ - _a_.",))
        self.assertIn("y - x", emit(renamed)[0])
        self.assertNotEqual(emit(minus), emit(renamed))
        with self.assertRaisesRegex(ValueError, "expected BigInt return"):
            emit(replace(minus, steps=("1. Throw a *RangeError* exception.",)))

    def test_shift_tree_rejects_guard_or_exponent_changes(self):
        def ref(name):
            return {"ReferenceExpression": {"ref": {"Variable": {"name": name, "nt": None}}}}

        def convert(op, arg):
            return {"ConversionExpression": {"op": {op: {}}, "expr": arg, "form": {"SyntaxLiteral": {}}}}

        def down(count="b", literal=2, op="Floor", sign="Neg"):
            power = {"UnaryExpression": {"op": {sign: {}}, "expr": convert("ToMath", ref(count))}}
            divisor = {"ExponentiationExpression": {"base": {"DecimalMathValueLiteral": {"n": literal}},
                                                     "power": power}}
            ratio = {"BinaryExpression": {"op": {"Div": {}}, "left": convert("ToMath", ref("a")),
                                          "right": divisor}}
            return convert("ToBigInt", {"MathFuncExpression": {"op": {op: {}}, "args": [ratio]}})

        names = {"a": "x", "b": "y"}
        self.assertEqual(shift_tree.shifted(down(), "b", names), ("x", "Int::nat_abs(Int::neg(y))"))
        for wrong in [down("a"), down(literal=2.0), down(literal=4), down(op="Truncate"), down(sign="Abs")]:
            with self.subTest(node=wrong), self.assertRaises(ValueError):
                shift_tree.shifted(wrong, "b", names)

    def test_expression_tree_uses_only_bigint_literals_and_known_operators(self):
        x = {"ReferenceExpression": {"ref": {"Variable": {"name": "a", "nt": None}}}}
        n = {"BigIntLiteral": {"bigInt": 1}}
        diff = {"left": {"UnaryExpression": {"op": {"Neg": {}}, "expr": x}},
                "op": {"Sub": {}}, "right": n}
        tree = {"BinaryExpression": diff}
        self.assertEqual(arithmetic_tree.term(tree, {"a": "x"}), "Int::sub(Int::neg(x), OfNat(1))")
        for bad in ({"BinaryExpression": {**diff, "op": {"Div": {}}}},
                    {"BigIntLiteral": {"bigInt": True}}, {"DecimalMathValueLiteral": {"n": 1}},
                    {**x, **n}, {"BigIntLiteral": {"bigInt": -1}}):
            with self.subTest(node=bad), self.assertRaises(ValueError):
                arithmetic_tree.term(bad, {"a": "x"})
        with self.assertRaisesRegex(ValueError, "unbound"):
            arithmetic_tree.term(x, {})

    def test_radix_formatter_and_call_edges(self):
        method = self.named["BigInt.prototype.toString"]
        verify({BIGINT_TEXT: self.generated[BIGINT_TEXT]})
        record = next(r for r in self.index["rules"] if r["name"] == method.name)
        calls = [c for s in record["steps"] for c in s["calls"]]
        self.assertEqual([c["name"] for c in calls], ["ThisBigIntValue", "ToIntegerOrInfinity", "BigInt::toString"])
        base = calls[-1]["arguments"][-1]
        self.assertEqual((base["inferred"], base["refined"]), ("IntegerOrInfinity", "Radix"))
        self.assertEqual(base["evidence"], [(2,), (3,), (4,)])
        changed = replace(method, steps=tuple(s.replace("be 10.", "be 16.").replace("_radixMV_", "_chosen_")
                                              for s in method.steps))
        self.assertIn("Integral(16)", emit(changed)[0])
        self.assertEqual(len(check_rule(changed, self.interfaces)), 5)

    def test_radix_bound_is_proved_before_use(self):
        for name, before, after in [
            ("BigInt::toString", "&lt;", "≤"), ("BigInt::toString", '"-"', '"+"'),
            ("BigInt::toString", "-_x_", "_x_"), ("BigInt::toString", "-_x_, _radix_", "-_x_, 10"),
            ("BigInt::toString", "using radix _radix_", "using radix 10"),
            ("BigInt.prototype.toString", "ThisBigIntValue", "ThisNumberValue"),
            ("BigInt.prototype.toString", "is *undefined*", "is *null*"),
            ("BigInt.prototype.toString", "be 10.", "be 1."),
            ("BigInt.prototype.toString", "? ToIntegerOrInfinity", "! ToIntegerOrInfinity"),
            ("BigInt.prototype.toString", "ToIntegerOrInfinity(_radix_)", "ToIntegerOrInfinity(_x_)"),
            ("BigInt.prototype.toString", "_radixMV_", "_x_"),
            ("BigInt.prototype.toString", "2 to 36", "2 to 37"),
            ("BigInt.prototype.toString", "*RangeError*", "*TypeError*"),
            ("BigInt.prototype.toString", "_x_, _radixMV_", "_x_, _radix_"),
        ]:
            rule = self.named[name]
            bad = replace(rule, steps=tuple(line.replace(before, after) for line in rule.steps))
            with self.subTest(name=name, before=before):
                self.assertNotEqual(bad, rule)
                with self.assertRaises(ValueError):
                    emit(bad)
                with self.assertRaises(ValueError):
                    check_rule(bad, self.interfaces)

    def test_radix_description_and_result_size(self):
        for before, after in [(ALPHABET, ALPHABET.upper()), ("never includes leading", "includes leading"),
                              ("maximum length of 2<sup>53", "maximum length of 2<sup>54"),
                              ("may be any size", "is at most 64 bits"),
                              ("16-bit unsigned integer values", "8-bit unsigned integer values")]:
            with self.subTest(before=before):
                bad = SNAPSHOT.replace(before, after)
                self.assertNotEqual(SNAPSHOT, bad)
                with self.assertRaises(ValueError):
                    read_algorithms(bad, headers=FORMAT_HEADERS, productions={})
        for name in ("String", "BigInt"):
            duplicate = next(s for s in SNAPSHOT.splitlines() if f">{name} type</dfn>" in s)
            for bad in [SNAPSHOT + duplicate, SNAPSHOT.replace(duplicate, duplicate * 2)]:
                with self.assertRaisesRegex(ValueError, f"duplicate definition of the {name} type"):
                    read_algorithms(bad, headers=FORMAT_HEADERS, productions={})
        section = clauses(SNAPSHOT, FORMAT_HEADERS)[FORMAT]
        renamed = section.replace("_x_", "_value_").replace("_radix_", "_base_")
        rules = read_algorithms(SNAPSHOT.replace(section, renamed), headers=FORMAT_HEADERS, productions={})
        self.assertEqual(emit(rules[0]), emit(self.named["BigInt::toString"]))

    def test_draft_radix_conversion(self):
        snapshot = radix_draft.SNAPSHOT.read_text(encoding="utf-8")
        verify({radix_draft.OUTPUT: radix_draft.generate(snapshot, draft.REVISION)})
        helper, method = read_algorithms(snapshot, headers=radix_draft.SELECTED, productions={})
        for before, after in [("? ToNumber", "! ToNumber"), ("*NaN*", "*undefined*"),
                              ("truncate(_mv_)", "floor(_mv_)"), ("_mv_ &lt;", "_mv_ ≤"),
                              ("_mv_ > ", "_mv_ ≥ "), ("is not an integer", "is an integer"),
                              ("*RangeError*", "*TypeError*")]:
            bad = replace(helper, steps=tuple(s.replace(before, after) for s in helper.steps))
            with self.subTest(before=before), self.assertRaises(ValueError):
                radix_draft.comparison(bad, method)
        reject = replace(method, steps=tuple(s.replace("~truncate~", "~reject~") for s in method.steps))
        self.assertIn("arg, Reject, Some(2)", radix_draft.comparison(helper, reject))
        other = replace(method, steps=tuple(s.replace("2, 36", "2, 37") for s in method.steps))
        with self.assertRaises(ValueError):
            radix_draft.comparison(helper, other)

    def test_rounding_guards_order_and_references(self):
        verify({MATH_ROUND: self.generated[MATH_ROUND]})
        for name, old, new in [
            ("Math.f16round", "? ToNumber", "! ToNumber"),
            ("Math.f16round", "return *NaN*", "return *+0*"),
            ("Math.f16round", "*-0*", "*+0*"),
            ("Math.f16round", "binary16", "binary32"),
            ("Math.f16round", "converting _n16_", "converting _n_"),
            ("Math.fround", "binary32", "binary16"),
            ("Math.fround", "binary64", "binary32"),
            ("Math.fround", "roundTiesToEven", "roundTiesToAway"),
            ("Math.fround", "to _n64_.", "to _n32_."),
            ("Math.ceil", "> *-1*", "≥ *-1*"),
            ("Math.floor", "*+0*", "*-0*"),
            ("Math.floor", "an integral Number", "a finite Number"),
            ("Math.trunc", "_n_ > *-1*", "_x_ > *-1*"),
            ("Math.round", "≥ *-0.5*", "> *-0.5*"),
            ("Math.round", "closer to +∞", "closer to -∞"),
            ("Math.round", "return *-0*", "return *+0*"),
            ("ToUint8Clamp", "? ToNumber", "! ToNumber"),
            ("ToUint8Clamp", "is *NaN*", "is *undefined*"),
            ("ToUint8Clamp", "_clamped_ > _f_", "_mv_ > _f_"),
            ("ToUint8Clamp", "floor(_clamped_)", "floor(_mv_)"),
            ("ToUint8Clamp", "_f_ is even", "_f_ is odd"),
            ("ToUint8Clamp", "0 and 255", "256 and 255"),
            ("ToUint8Clamp", "0 and 255", "0 and 9007199254740993"),
            ("ToUint8Clamp", "Let _clamped_", "Let _mv_"),
            ("ToUint8Clamp", "_f_ + 0.5", "_f_ + 0.25"),
        ]:
            rule = self.named[name]
            bad = replace(rule, steps=tuple(s.replace(old, new) for s in rule.steps))
            with self.subTest(name=name, change=old):
                self.assertNotEqual(bad.steps, rule.steps)
                for action in (emit, lambda r: check_rule(r, self.interfaces)):
                    with self.assertRaises(ValueError):
                        action(bad)
        for name in ("ToUint8Clamp", "Math.trunc", "Math.round"):
            rule = self.named[name]
            bad = replace(rule, steps=rule.steps[1:] + (rule.steps[0],))
            with self.assertRaises(ValueError):
                emit(bad)

    def test_read_the_direction_zero_guards_and_clamp_endpoints(self):
        rule = self.named["Math.ceil"]
        replacement = replace(rule, steps=rule.steps[:-1] + self.named["Math.floor"].steps[-1:])
        self.assertIn("JSRound::floor(q)", emit(replacement)[0])
        original = self.named["ToUint8Clamp"]
        changed = replace(original, steps=tuple(
            line.replace("_f_", "_below_").replace("0 and 255", "-128 and 127") for line in original.steps))
        code, _ = emit(changed)
        self.assertIn("if s { -128 } else { 127 }", code)
        self.assertIn("clamp(fval(binary64, f), -128, 127)", code)
        self.assertEqual(len(check_rule(changed, self.interfaces)), 9)
        for clause in ROUNDING_HEADERS:
            rule = next(r for r in self.rules if r.clause == clause)
            self.assertEqual(sum(len(calls) for _, calls in check_rule(rule, self.interfaces).values()), 1)

    def test_rounding_dependencies_include_prose(self):
        for old, new in [("produces _lower_ if", "produces _upper_ if"),
                         ("the largest integer (closest to +∞)", "the smallest integer (closest to +∞)"),
                         ("rounding towards zero", "rounding away from zero")]:
            bad = SNAPSHOT.replace(old, new)
            self.assertNotEqual(bad, SNAPSHOT)
            with self.assertRaises(ValueError):
                read_algorithms(bad, headers=ROUNDING_HEADERS, productions={})
        line = next(s for s in SNAPSHOT.splitlines() if 'id="eqn-floor"' in s)
        with self.assertRaisesRegex(ValueError, "eqn-floor"):
            read_algorithms(SNAPSHOT + line, headers=ROUNDING_HEADERS, productions={})

    def test_esmeta_rounding_interval_preserves_sign_and_openness(self):
        def literal(value):
            return {"NumberLiteral": {"double": value}}

        def compare(name, op, x):
            ref = {"ReferenceExpression": {"ref": {"Variable": {"name": name, "nt": None}}}}
            return {"BinaryCondition": {"left": ref, "op": {op: {}}, "right": literal(x)}}

        def step(name="n", a=-0., b=-0.5, result=-0., op="GreaterThanEqual"):
            condition = {"CompoundCondition": {"op": {"And": {}}, "left": compare("n", "LessThan", a),
                                                "right": compare(name, op, b)}}
            return {"IfStep": {"cond": condition, "thenStep": {"ReturnStep": {"expr": literal(result)}},
                               "elseStep": None}}

        rounding_tree.interval(step(), "n", -1, True)
        for bad in [step(name="x"), step(a=0.), step(b=0.5), step(result=0.), step(op="GreaterThan")]:
            with self.assertRaises(ValueError):
                rounding_tree.interval(bad, "n", -1, True)
        with self.assertRaises(ValueError):
            rounding_tree.prose({"YetStep": {"expr": {"YetExpression": {"block": {}, "str": "anything"}}}})

    def test_number_width_order_and_operands(self):
        for name, old, new in [
            ("ToUint32", '[id="step-touint32-return"] ', ""),
            ("ToUint16", '[id="step-touint16-mod"] ', ""),
            ("ToInt32", "? ToNumber", "! ToNumber"),
            ("ToInt32", "is not finite", "is finite"),
            ("ToInt32", "either *+0*", "either *-0*"),
            ("ToUint32", "return *+0*", "return *-0*"),
            ("ToInt8", "truncate", "floor"),
            ("ToUint8", "ℝ(_number_)", "ℝ(_argument_)"),
            ("ToUint8", "_int_ modulo", "_number_ modulo"),
            ("ToInt16", "≥", ">"),
            ("ToInt16", "<sup>15", "<sup>16"),
            ("ToInt16", " - 2<sup>16", " - 2<sup>32"),
            ("ToUint16", "Return 𝔽(_int16bit_)", "Return 𝔽(_int_)"),
            ("ToUint16", "_int16bit_", "_int_"),
        ]:
            rule = self.named[name]
            steps = tuple(s.replace(old, new) for s in rule.steps)
            self.assertNotEqual(steps, rule.steps)
            with self.subTest(name=name, edit=old), self.assertRaises(ValueError):
                emit(replace(rule, steps=steps))
        rule = self.named["ToInt8"]
        for i, j in [(1, 2), (2, 3)]:
            steps = list(rule.steps)
            steps[i], steps[j] = steps[j], steps[i]
            with self.assertRaises(ValueError):
                check_rule(replace(rule, steps=tuple(steps)), self.interfaces)

    def test_number_widths_bind_names_and_read_the_sign(self):
        for name, before, after in [("ToInt8", "true, 8", "true, 16"), ("ToUint8", "false, 8", "false, 16")]:
            rule = self.named[name]
            steps = tuple(s.replace("_int8bit_", "_word_").replace("<sup>8", "<sup>16")
                          .replace("<sup>7", "<sup>15") for s in rule.steps)
            self.assertIn(before, emit(rule)[0])
            self.assertIn(after, emit(replace(rule, steps=steps))[0])

    def test_width_note_domains_and_source(self):
        released = width_notes.released(SNAPSHOT)
        self.assertEqual(released, width_notes.RELEASE.read_text(encoding="utf-8"))
        self.assertEqual(released.count("theorem "), 7)
        for before, after in [("ToInt32(ToUint32(", "ToInt32(ToInt32("),
                              ("ToUint16 maps *-0*", "ToUint16 maps *+0*"),
                              ("for all values of", "for some values of"),
                              ("only difference", "first difference")]:
            with self.subTest(before=before), self.assertRaises(ValueError):
                width_notes.released(SNAPSHOT.replace(before, after))
        current = fixed_width.SNAPSHOT.read_text(encoding="utf-8")
        proposal = width_notes.PROPOSAL.read_text(encoding="utf-8")
        self.assertEqual(width_notes.proposed(current, proposal, draft.REVISION),
                         width_notes.DRAFT.read_text(encoding="utf-8"))
        for bad in [current.replace("for any ECMAScript", "for any other ECMAScript"),
                    current.replace("~unsigned~, 32", "~signed~, 32"),
                    current.replace("return 0.", "return 1.")]:
            with self.assertRaises(ValueError):
                width_notes.proposed(bad, proposal, draft.REVISION)
        with self.assertRaises(ValueError):
            width_notes.proposed(current, proposal + " ", draft.REVISION)

    def test_structured_width_guard_keeps_both_zero_signs(self):
        def zero(value):
            return {"NumberLiteral": {"double": value}}

        def ref(name):
            return {"ReferenceExpression": {"ref": {"Variable": {"name": name, "nt": None}}}}

        def guard(result=0.0, neg=-0.0, var="n", logic="Or"):
            left = {"PredicateCondition": {"expr": ref("n"), "negation": True, "op": {"Finite": {}}}}
            right = {"IsAreCondition": {"left": [ref(var)], "negation": False, "right": [zero(0.0), zero(neg)]}}
            cond = {"CompoundCondition": {"left": left, "right": right, "op": {logic: {}}}}
            return {"IfStep": {"cond": cond, "thenStep": {"ReturnStep": {"expr": zero(result)}}, "elseStep": None}}

        number_width_tree.guard(guard(), "n")
        for step in [guard(result=-0.0), guard(neg=0.0), guard(var="v"), guard(logic="And"), guard(neg=False)]:
            with self.assertRaises(ValueError):
                number_width_tree.guard(step, "n")

    def test_bigint_width_order_and_exponents(self):
        for name, old, new in [
            ("BigInt.asIntN", "ToIndex(_bits_)", "ToIndex(_bigint_)"),
            ("BigInt.asIntN", "? ToBigInt", "! ToBigInt"),
            ("BigInt.asIntN", "ℝ(_bigint_)", "ℝ(_bits_)"),
            ("BigInt.asIntN", "≥", ">"),
            ("BigInt.asIntN", "_bits_ - 1", "_bits_ - 2"),
            ("BigInt.asIntN", "_mod_ - 2<sup>_bits_", "_mod_ - 2<sup>64"),
            ("BigInt.asIntN", "Return ℤ(_mod_)", "Return ℤ(_bigint_)"),
            ("BigInt.asUintN", "modulo 2<sup>_bits_", "modulo 2<sup>64"),
            ("ToBigInt64", "<sup>63", "<sup>62"),
            ("ToBigUint64", "<sup>64", "<sup>65"),
        ]:
            rule = self.named[name]
            steps = tuple(s.replace(old, new) for s in rule.steps)
            self.assertNotEqual(steps, rule.steps)
            changed = replace(rule, steps=steps)
            with self.subTest(name=name, old=old), self.assertRaises(ValueError):
                check_rule(changed, self.interfaces)
            with self.subTest(name=name, old=old), self.assertRaises(ValueError):
                emit(changed)
        for name in ("BigInt.asIntN", "BigInt.asUintN"):
            rule = self.named[name]
            bad = replace(rule, steps=(rule.steps[1], rule.steps[0], *rule.steps[2:]))
            with self.assertRaisesRegex(ValueError, "ToIndex before ToBigInt"):
                check_rule(bad, self.interfaces)
            with self.assertRaises(ValueError):
                emit(bad)

    def test_draft_fixed_size_helper_and_callers(self):
        raw = fixed_width.SNAPSHOT.read_text(encoding="utf-8")
        code = fixed_width.generate(raw, draft.REVISION)
        self.assertEqual(code, fixed_width.OUTPUT.read_text(encoding="utf-8"))
        with self.assertRaises(ValueError):
            fixed_width.generate(raw + "\n", draft.REVISION)
        helper, signed, unsigned, *numbers = read_algorithms(raw, headers=fixed_width.SELECTED, productions={})
        self.assertEqual({r.clause for r in numbers}, NUMBER_WIDTH_HEADERS.keys())
        self.assertIn("candidate_to_fixed_size_integer(z, true, 31)", fixed_width.comparison(helper, numbers))
        self.assertIn("candidate_to_fixed_size_integer(Integral(z), true, 63)",
                      fixed_width.comparison(helper, [signed]))
        for old, new in [("return 0", "return 1"), ("~signed~", "~unsigned~"), ("≥", ">"),
                         ("does not change", "changes"), ("_bitWidth_ - 1", "_bitWidth_ + 1")]:
            steps = tuple(s.replace(old, new) for s in helper.steps)
            with self.subTest(old=old), self.assertRaises(ValueError):
                fixed_width.comparison(replace(helper, steps=steps), [signed, unsigned])
        for old, new in [("? ToBigInt", "! ToBigInt"), (", 64", ", 0"), ("~unsigned~", "~invalid~")]:
            steps = tuple(s.replace(old, new) for s in unsigned.steps)
            with self.subTest(old=old), self.assertRaises(ValueError):
                fixed_width.comparison(helper, [replace(unsigned, steps=steps)])

    def test_structured_sign_test_uses_the_same_modulus(self):
        def literal(n):
            return {"DecimalMathValueLiteral": {"n": n}}

        def power(n):
            return {"ExponentiationExpression": {"base": literal(2), "power": literal(n)}}

        ref = {"ReferenceExpression": {"ref": {"Variable": {"name": "r", "nt": None}}}}
        high = {"left": ref, "op": {"GreaterThanEqual": {}}, "right": power(63)}
        delta = {"left": ref, "op": {"Sub": {}}, "right": power(64)}
        value = {"ConversionExpression": {"form": {"SyntaxLiteral": {}}, "op": {"ToBigInt": {}},
                                           "expr": {"BinaryExpression": delta}}}
        step = {"IfStep": {"cond": {"BinaryCondition": high}, "elseStep": None,
                           "thenStep": {"ReturnStep": {"expr": value}}}}
        width_tree.high_bit(step, "r", literal(64))
        for node, key, wrong in [(high, "right", power(62)), (high, "op", {"GreaterThan": {}}),
                                 (delta, "right", power(63)), (delta, "op", {"Add": {}}),
                                 (value["ConversionExpression"], "op", {"ToNumber": {}})]:
            original, node[key] = node[key], wrong
            with self.subTest(wrong=wrong), self.assertRaises(ValueError):
                width_tree.high_bit(step, "r", literal(64))
            node[key] = original

    def test_bigint_table_steps_and_evidence(self):
        rule = next(r for r in self.index["rules"] if r["name"] == "ToBigInt")
        table = rule["table"]
        self.assertEqual([row["text"] for row in table],
                         ["Undefined", "Null", "Boolean", "BigInt", "Number", "String", "Symbol"])
        self.assertEqual(table[4]["result"]["text"], "Throw a *TypeError* exception.")
        self.assertEqual(table[5]["path"], (2, 6))
        last = table[-1]["result"]["upstream"]
        self.assertGreater(last, rule["steps"][-1]["upstream"])
        self.assertIn(f'-L{last})', catalogue.row(self.index, rule))
        string = rule["steps"][2]
        self.assertEqual((string["path"], string["upstream"]), ((2, 6, 1), 5549))
        self.assertEqual(SNAPSHOT.splitlines()[string["line"] - 1].strip(), "1. Let _n_ be StringToBigInt(_prim_).")
        call, = string["calls"]
        self.assertEqual((call["name"], call["result"]), ("StringToBigInt", "BigInt|Undefined"))
        arg, = call["arguments"]
        self.assertEqual((arg["refined"], arg["evidence"]), ("String", [(1,), (2, 6)]))
        fn = next(r for r in self.index["rules"] if r["name"] == "BigInt")
        inner, = fn["steps"][-1]["calls"]
        self.assertIn("Calls::primitive_bigint", inner["no_user_code"])

    def test_bigint_rows_are_keyed_by_type(self):
        rule = self.named["ToBigInt"]
        text = clauses(SNAPSHOT)[rule.clause]
        rows = re.findall(r"<tr>.*?</tr>", text, re.S)
        self.assertEqual(len(rows), 8)

        def edited(old, new):
            source = SNAPSHOT.replace(text, text.replace(old, new))
            return next(r for r in read_algorithms(source) if r.name == rule.name)

        pair = text[text.index(rows[6]):text.index(rows[7]) + len(rows[7])]
        moved = edited(pair, rows[7] + "\n" + rows[6])
        self.assertEqual(emit(rule), emit(moved))
        self.assertEqual(moved.conversion.path, (2, 7))
        _, ((_, call),) = check_rule(moved, self.interfaces)[2, 7, 1]
        self.assertEqual(call["arguments"][0]["evidence"], [(1,), (2, 7)])
        for changed in ("", rows[6], rows[7] + rows[7], rows[7].replace("Symbol", "Null"),
                        rows[7].replace("Symbol", "Object"), rows[7].replace("</tr>", "<td>extra</td></tr>")):
            with self.subTest(changed=changed), self.assertRaises(ValueError):
                edited(rows[7], changed)
        new = edited(rows[7], rows[7].replace("TypeError", "RangeError"))
        self.assertIn("SymbolId(_) => ops.error(RangeError)", emit(new)[0])
        with self.assertRaises(ValueError):
            emit(edited(rows[3], rows[3].replace("1n", "2n")))

    def test_correction_in_bigint_string_row(self):
        rule = self.named["ToBigInt"]
        normal = rule.steps[-2]
        error = normal.replace("SyntaxError", "RangeError")
        broken = replace(rule, steps=(*rule.steps[:-2], error, rule.steps[-1]))
        self.assertIn("None => ops.error(RangeError)", emit(broken)[0])
        fix = Correction(*rule.key, error, normal, "Invalid text is a SyntaxError.", (2, 6, 2))
        repaired, = correct([broken], [fix])
        self.assertEqual(emit(rule), emit(repaired))
        with self.assertRaises(ValueError):
            correct([broken], [replace(fix, path=(2, 5, 2))])

    def test_prose_correction_is_scoped_by_primitive_type(self):
        rule = self.named["ToBigInt"]
        before = "Throw a *TypeError* exception."
        after = "Throw a *RangeError* exception."
        fix = Correction(*rule.key, before, after, "Exercise the Symbol result only.", row="Symbol")
        changed, = correct([rule], [fix])
        self.assertEqual(changed.steps, rule.steps)
        self.assertEqual(changed.conversion.rows[:-1], rule.conversion.rows[:-1])
        self.assertEqual(changed.conversion.rows[-1].result, after)
        self.assertIn("SymbolId(_) => ops.error(RangeError)", emit(changed)[0])
        for other in (replace(fix, row=None), replace(fix, row="String"), replace(fix, path=(2, 5)),
                      replace(fix, after=after + "\n" + before), replace(fix, before=after)):
            with self.subTest(other=other), self.assertRaises(ValueError):
                correct([rule], [other])
        with self.assertRaises(ValueError):
            correct([rule], [fix, replace(fix, path=(2, 7))])
        fixes = [*CORRECTIONS, fix]
        code = generate(self.rules, fixes)
        trace = explain(rule.name, self.rules, fixes, code)
        self.assertIn(f"Symbol → {before}\n    + {after}\n      {fix.reason}", trace)
        index = source_map.build(SNAPSHOT, self.declarations, self.rules, fixes, code, snippets)
        table = next(a["table"] for a in index["rules"] if a["name"] == rule.name)
        cell = table[-1]["result"]
        self.assertEqual((cell["text"], cell["corrected"], cell["reason"]), (before, after, fix.reason))
        self.assertNotIn("corrected", table[4]["result"])

    def test_bigint_return_and_effect_guards(self):
        for name, old, new in [
            ("ToBigInt", "_n_ is *undefined*", "_n_ is *null*"),
            ("ToBigInt", "Return _n_.", "Return _prim_."),
            ("ToBigInt", "_prim_ corresponds", "_argument_ corresponds"),
            ("BigInt", "ToBigInt(_prim_)", "ToBigInt(_value_)"),
            ("BigInt", "? ToPrimitive", "! ToPrimitive"),
            ("BigInt", "? NumberToBigInt", "! NumberToBigInt"),
            ("NumberToBigInt", "not an integral Number", "an integral Number"),
        ]:
            rule = self.named[name]
            steps = tuple(s.replace(old, new) for s in rule.steps)
            self.assertNotEqual(steps, rule.steps)
            changed = replace(rule, steps=steps)
            with self.subTest(name=name, old=old), self.assertRaises(ValueError):
                check_rule(changed, self.interfaces)
            with self.subTest(name=name, old=old), self.assertRaises(ValueError):
                emit(changed)
        fn = self.named["BigInt"]
        with self.assertRaises(ValueError):
            emit(replace(fn, steps=(fn.steps[1], fn.steps[0], *fn.steps[2:])))

    def test_constructor_slot_and_new_target_are_checked_along_both_paths(self):
        for name, path in [("Number", 4), ("Boolean", 3)]:
            rule = self.named[name]
            _, ((_, data),) = check_rule(rule, self.interfaces)[path,]
            target, proto, slots = data["arguments"]
            self.assertEqual((target["refined"], target["evidence"]), ("Function", [(path - 1,)]))
            self.assertEqual(proto["text"], f'*"%{name}.prototype%"*')
            self.assertEqual(slots["expected"], "List<SlotName>")
            self.assertEqual(slots["items"][0]["text"], f"[[{name}Data]]")
            for old, new in [("NewTarget is", "_value_ is"), (f"« [[{name}Data]] »", "« [[StringData]] »"),
                              (f"« [[{name}Data]] »", "« [[Unknown]] »"), (f"« [[{name}Data]] »", "« *true* »")]:
                steps = tuple(s.replace(old, new) for s in rule.steps)
                with self.subTest(name=name, old=old, new=new), self.assertRaises(ValueError):
                    check_rule(replace(rule, steps=steps), self.interfaces)

    def test_number_conversion_joins_and_allocation_sequence(self):
        rule = self.named["Number"]
        for old, new in [("? ToNumeric", "! ToNumeric"), ("a BigInt", "a Number"), ("_n_", "_prim_"),
                         ("? OrdinaryCreate", "! OrdinaryCreate"), ("%Number.", "%Boolean."),
                         ("to _n_", "to _prim_"), ("Return _O_", "Return _n_")]:
            steps = tuple(s.replace(old, new) for s in rule.steps)
            self.assertNotEqual(steps, rule.steps)
            with self.subTest(old=old), self.assertRaises(ValueError):
                emit(replace(rule, steps=steps))
        wrong = tuple(s.replace("a BigInt", "a Number") for s in rule.steps)
        with self.assertRaisesRegex(ValueError, "BigInt branch"):
            check_rule(replace(rule, steps=wrong), self.interfaces)
        draft_else = replace(rule, steps=tuple(s.replace("Else, let", "Otherwise, let") for s in rule.steps))
        self.assertEqual(emit(rule), emit(draft_else))
        self.assertEqual(check_rule(rule, self.interfaces), check_rule(draft_else, self.interfaces))
        default = replace(rule, steps=tuple(s.replace("*+0*", "*-0*") for s in rule.steps))
        self.assertIn("JSNumber::zero(true)", emit(default)[0])

    def test_constructor_get_and_fallback_branches(self):
        proto = self.named["GetPrototypeFromConstructor"]
        alternate = (proto.steps[0], proto.steps[1], '1. If _proto_ is an Object, return _proto_.',
                     "1. NOTE: A fallback value obtained from _constructor_'s realm is independent of the running execution context.",
                     proto.steps[3].lstrip(),
                     "1. Return the value in _realm_.[[Intrinsics]] for the field identified by _intrinsicDefaultProto_.")
        self.assertEqual(emit(proto), emit(replace(proto, steps=alternate)))
        for i, old, wrong in [(1, "? Get", "! Get"), (2, "not ", ""), (3, "_constructor_", "_proto_"),
                              (4, "_realm_", "_proto_")]:
            steps = list(proto.steps)
            steps[i] = steps[i].replace(old, wrong)
            with self.subTest(step=i), self.assertRaises(ValueError):
                emit(replace(proto, steps=tuple(steps)))
        changed = tuple(s.replace('"prototype"', '"constructor"') for s in proto.steps)
        self.assertIn('JSString::ascii("constructor")', emit(replace(proto, steps=changed))[0])

    def test_source_link_checks_the_original_line_and_its_range(self):
        step = {"upstream": 2, "path": (3, 1), "text": "1. Return *true*."}
        index = {"rules": [{"name": "Foo", "steps": [step]}]}
        source = "Intro\n    1. Return *true*.\n"
        source_map.verify_upstream(index, source)
        for pos in (0, 1, 3):
            step["upstream"] = pos
            with self.assertRaisesRegex(ValueError, rf"Foo step 3\.1: wrong upstream line {pos}"):
                source_map.verify_upstream(index, source)

    def test_review_index_follows_the_source_map(self):
        page = catalogue.render(self.index)
        verify({catalogue.PATH: page})
        self.assertIn(r"[`\|\|`]", page)
        for rule in self.index["rules"]:
            positions = [s["upstream"] for s in rule["steps"]]
            for row in rule.get("table", ()):
                positions.append(row["upstream"])
                if "result" in row:
                    positions.append(row["result"]["upstream"])
            self.assertIn(f"/spec.html#L{min(positions)}-L{max(positions)})", page)
            for loc in rule["generated"]:
                self.assertIn(f"({loc['file']}#L{loc['start']}-L{loc['end'] - 1})", page)
        for edit in CORRECTIONS:
            self.assertEqual(page.count(edit.reason), 1)
        edge = page.split("## Calls without", 1)[-1]
        self.assertIn("`Number::toString`", edge)
        self.assertIn("`[[IsExtensible]]`", edge)
        self.assertNotIn("`ToNumber`", edge)
        visit = next(s for s in page.splitlines() if "[`Map.prototype.forEach`]" in s)
        self.assertTrue(visit.endswith("| 14 | 3 | 2 |"))

    def test_all_normal_completion_sites_have_printable_evidence(self):
        calls = [call for rule in self.index["rules"] for step in rule["steps"]
                 for call in step.get("calls", []) if call["marker"] == "!"]
        self.assertEqual(len(calls), self.index["stats"]["normal"])
        for call in calls:
            # The conversion-column closure is indexed under each
            # target of the local variable.
            for name in call.get("targets") or (call["name"],):
                with self.subTest(name=name):
                    self.assertIn("!  " + call["normal"], source_map.uses(self.index, name))
        writes = [c["normal_from"] for c in calls if c["name"] == "CreateDataPropertyOrThrow"]
        self.assertEqual(writes.count([(1,)]), 3)
        self.assertEqual(source_map.uses(self.index, "CreateDataPropertyOrThrow").count(
            "Iteration::result_built on a fresh ordinary object by 1"), 2)
        self.assertIn("JSArray::appended on the array under construction by 1",
                      source_map.uses(self.index, "CreateDataPropertyOrThrow"))
        self.assertIn("JSArray::name_call on a Number by 2", source_map.uses(self.index, "ToString"))
        self.assertEqual(writes.count([(2,)]), 7)
        self.assertEqual(writes.count([(8,)]), 1)
        self.assertEqual(writes.count([(3,)]), 1)
        self.assertIn("KeyLog::create_entry on the fresh extensible dictionary by 3",
                      source_map.uses(self.index, "CreateDataPropertyOrThrow"))
        self.assertIn("PropertyStore::normal", source_map.uses(self.index, "OrdinaryDefineOwnProperty"))
        self.assertIn("OrdinarySlots::normal_delete", source_map.uses(self.index, "OrdinaryDelete"))
        uses = source_map.uses(self.index, "ToUint32")
        evidence = "JSArray::uint32 on an array index by "
        self.assertIn("ArraySetLength step 18 ", uses)
        self.assertIn("ArraySetLength step 18.2.1 ", uses)
        self.assertEqual(uses.count(evidence + "18\n"), 2)
        self.assertIn("Array.[[DefineOwnProperty]] step 2.7 ", uses)
        self.assertIn(evidence + "2", uses)

    def test_every_location_points_at_its_text(self):
        self.assertEqual(self.index["stats"], {
            "rules": 707, "steps": 3054, "tests": 877, "assertions": 136, "calls": 1255,
            "propagate": 495, "normal": 94, "captured": 20, "saved": 17, "refinements": 128, "from_assertions": 11, "suppressed": 7,
        })
        lines = SNAPSHOT.splitlines()
        generated = {p.name: text.splitlines() for p, text in self.generated.items()}
        for rule in self.index["rules"]:
            original = self.named[rule["name"]]
            self.assertEqual(len(rule["steps"]), len(original.steps))
            for step in rule["steps"]:
                line = lines[step["line"] - 1]
                parts = [step, *step["calls"]]
                if "test" in step:
                    parts.append(step["test"])
                for part in parts:
                    first, end = part["columns"]
                    self.assertEqual(line[first - 1:end - 1], part["text"])
                self.assertGreater(step["upstream"], step["line"])
            bodies = snippets(self.effective[rule["name"]], original)
            for block, (file, code) in zip(rule["generated"], bodies, strict=True):
                self.assertEqual(block["file"], file.name)
                self.assertEqual(generated[block["file"]][block["start"] - 1:block["end"] - 1], code.splitlines())
        self.assertIn("GetValue step 3.4", source_map.uses(self.index, "[[Get]]"))
        equality = next(r for r in self.index["rules"] if r["name"] == "IsLooselyEqual")
        self.assertEqual([b["file"] for b in equality["generated"]],
                         [LOOSE_OPERATIONS.name, LOOSE_UNFOLD.name])
        self.assertIn("assertions 4.1", source_map.uses(self.index, "[[Delete]]"))
        self.assertIn("normal_string", source_map.uses(self.index, "ToString"))
        self.assertIn("JSString::index_calls by 2", source_map.uses(self.index, "ToString"))
        self.assertIn("JSString::index_calls", source_map.uses(self.index, "ToNumber"))
        with self.assertRaisesRegex(ValueError, "unknown interface"):
            source_map.uses(self.index, "Unreviewed")

    def test_numeric_parse_goals_require_their_own_success_path(self):
        for name, op, target, wrong in (
                ("StringToBigInt", "MV", "StringIntegerLiteral", "StringNumericLiteral"),
                ("StringToNumber", "StringNumericValue", "StringNumericLiteral", "StringIntegerLiteral")):
            r = self.named[name]
            self.assertIn(f"{target}|SyntaxErrors → {target} by 1, 2", source_map.uses(self.index, op))
            mixed = (r.steps[0].replace(target, wrong), *r.steps[1:])
            with self.subTest(goal=wrong), self.assertRaisesRegex(ValueError, "expected " + target):
                check_rule(replace(r, steps=mixed), self.interfaces)
            with self.assertRaisesRegex(ValueError, "cannot refine _literal_"):
                check_rule(replace(r, steps=(r.steps[0], *r.steps[2:])), self.interfaces)
            with self.assertRaisesRegex(ValueError, "step 1"):
                emit(replace(r, steps=mixed))
        rule = self.named["ToNumber"]
        for before, after in (("~number~", "~string~"), ("is not an Object", "is an Object"),
                              ("? ToNumber", "! ToNumber"), ("*1*<sub>", "*0*<sub>"),
                              ("*+0*<sub>", "*-0*<sub>"), ("a BigInt", "a Number")):
            with self.subTest(change=after), self.assertRaisesRegex(ValueError, "sec-tonumber"):
                emit(replace(rule, steps=tuple(line.replace(before, after) for line in rule.steps)))

    def test_review_looks_below_the_numeric_caller(self):
        for old, new in [("after the 20th", "after the 19th"), ("_e_ - _n_", "_e_ + _n_"),
                         ("the MV of |StrIntegerLiteral|", "0"), ("StrIntegerLiteral StrWhiteSpace?",
                                                                "StrIntegerLiteral StrWhiteSpace")]:
            self.assertIn(old, SNAPSHOT)
            with self.subTest(change=new), self.assertRaises(ValueError):
                agreement(SNAPSHOT.replace(old, new, 1).encode())
        grammars = clauses(SNAPSHOT, {"sec-tonumber-applied-to-the-string-type": None})
        wrapper, = grammars.values()
        self.assertEqual(SNAPSHOT.count(wrapper), 1)
        misplaced = SNAPSHOT.replace(wrapper, "") + wrapper
        with self.assertRaisesRegex(ValueError, "nested clause|misplaced"):
            read_algorithms(misplaced)

    def test_interfaces_and_pins(self):
        data = json.loads(self.declarations)
        self.assertEqual(len(data["interfaces"]), 66)
        self.assertIn("BindingClassDeclarationEvaluation", data["interfaces"])
        cls = self.interfaces["BindingClassDeclarationEvaluation"]
        self.assertEqual((cls.kind, cls.receiver, cls.inputs, cls.result, cls.completion),
                         ("syntax", "Node", (), "Function", True))
        start, suspend = (self.interfaces[name] for name in ("GeneratorStart", "GeneratorYield"))
        self.assertEqual((start.inputs, start.result, start.completion),
                         (("Generator", "FunctionBody|Closure0"), "Unused", False))
        self.assertEqual((suspend.inputs, suspend.declared_result, suspend.result, suspend.completion),
                         (("IteratorResult",), "Value", "Value|Empty", True))
        for op in scope_grammar.OPS:
            contract = self.interfaces[op]
            result = "List<String>" if op.endswith("Names") else "List<Node>"
            self.assertEqual((contract.kind, contract.receiver, contract.inputs, contract.result, contract.completion),
                             ("syntax", "Node", (), result, False))
        part = self.interfaces[part_grammar.OP]
        self.assertEqual((part.kind, part.receiver, part.inputs, part.result, part.completion),
                         ("syntax", "Node", (), "Node", False))
        constant = self.interfaces[constant_grammar.OP]
        self.assertEqual((constant.kind, constant.receiver, constant.inputs, constant.result, constant.completion),
                         ("syntax", "Node", (), "Boolean", False))
        names = self.interfaces["BoundNames"]
        self.assertEqual((names.kind, names.receiver, names.inputs, names.result, names.completion),
                         ("syntax", "Node", (), "List<String>", False))
        for name in (*parameter_grammar.OPS, *expression_grammar.OPS):
            entry = self.interfaces[name]
            self.assertEqual((entry.kind, entry.receiver, entry.inputs, entry.completion),
                             ("syntax", "Node", (), False))
            self.assertEqual(entry.result, "Index" if name == parameter_grammar.COUNT else "Boolean")
        keys = self.interfaces["[[OwnPropertyKeys]]"]
        self.assertEqual((keys.receiver, keys.inputs, keys.result, keys.completion), ("Object", (), "List<Key>", True))
        batch = self.interfaces["ObjectDefineProperties"]
        self.assertEqual((batch.inputs, batch.result, batch.completion), (("Object", "Value"), "Object", True))
        for name in ("IsAccessorDescriptor", "IsDataDescriptor", "IsGenericDescriptor"):
            self.assertNotIn(name, data["interfaces"])
            self.assertEqual(self.interfaces[name].inputs, ("Descriptor",))
        self.assertNotIn("BigInt::toString", data["interfaces"])
        self.assertIn("Number::toString", data["interfaces"])
        method = self.interfaces["[[Set]]"]
        self.assertEqual((method.receiver, method.inputs, method.result),
                         ("Object", ("Key", "Value", "Value"), "Boolean"))
        self.assertEqual(self.interfaces["Call"].required, 2)
        self.assertEqual(self.interfaces["Call"].inputs, ("Value", "Value", "List<Value>"))
        with self.assertRaisesRegex(ValueError, "unmodified"):
            contracts.capture(b"tampered", self.rules)
        with TemporaryDirectory(dir=TARGET) as tmp:
            changed = Path(tmp) / "contracts.json"
            changed.write_text(self.declarations + "\n", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "changed contracts"):
                contracts.pinned(changed)
        data["interfaces"]["HasBinding"]["header"] = "HasBinding ( _N_: a Boolean, ): a Boolean"
        with self.assertRaisesRegex(ValueError, "incompatible environment"):
            contracts.catalog(json.dumps(data), self.rules)
        del data["interfaces"]["HasBinding"]
        with self.assertRaisesRegex(ValueError, "interface selection"):
            contracts.catalog(json.dumps(data), self.rules)

    def test_correct_only_one_repeated_step(self):
        r = self.named["SameValueNonNumber"]
        before = "  1. Return *false*."
        after = "  1. Return *true*."
        fix = Correction(*r.key, before, after, "Boolean case.", (5, 2))
        steps = dict(numbered(correct([r], [fix])[0]))
        self.assertEqual((steps[4, 2], steps[5, 2]), (before, after))
        for path in (None, (4, 1), (9,), (), (0,), (-1,), (True,), (5, "2"), [5, 2]):
            with self.subTest(path=path), self.assertRaises(ValueError):
                correct([r], [replace(fix, path=path)])
        with self.assertRaisesRegex(ValueError, "conflicting"):
            correct([r], [fix, replace(fix, reason="Other reason.")])
        # Both branches are broken in this artificial input. Keeping the
        # addresses separate must preserve both explanations.
        source = SNAPSHOT
        for i, (path, line) in enumerate(numbered(r), 1):
            if path in ((4, 2), (5, 2)):
                source = change_step(r, i, after, source)
        rules = read_algorithms(source)
        boolean = replace(fix, before=after, after=before)
        string = replace(boolean, path=(4, 2), reason="String case.")
        edits = [*CORRECTIONS, boolean, string]
        generated = generate(rules, edits)
        report = explain(r.name, rules, edits, generated)
        self.assertLess(report.index("String case."), report.index("Boolean case."))
        index = source_map.build(source, self.declarations, rules, edits, generated, snippets)
        rule = next(a for a in index["rules"] if a["name"] == r.name)
        repaired = {s["path"]: (s["text"], s["corrected"], s["reason"]) for s in rule["steps"] if "reason" in s}
        self.assertEqual(repaired, {(4, 2): (after, before, string.reason), (5, 2): (after, before, boolean.reason)})

    def test_nested_calls_lists_and_markers(self):
        step = dict(numbered(self.named["HasBinding"]))[6, 1]
        outer, inner = calls(step)
        self.assertEqual((outer.name, outer.marker, inner.name, inner.marker), ("ToBoolean", "", "Get", "?"))
        self.assertEqual(outer.args, ("? Get(_unscopables_, _N_)",))
        self.assertEqual(step[inner.start:inner.end], "Get(_unscopables_, _N_)")
        method, nested = calls(dict(numbered(self.named["PutValue"]))[3, 4])
        self.assertEqual(method.identity, ("method", "[[Set]]", "?", 3))
        self.assertEqual(method.args[-1], "GetThisValue(_V_)")
        self.assertEqual(nested.identity, ("operation", "GetThisValue", "", 1))
        self.assertEqual(calls("? Call(_F_, _V_, « _a_, _b_ »)")[0].args, ("_F_", "_V_", "« _a_, _b_ »"))
        for text in ("? <unknown>Get(_O_, _P_)", "! ? Get()", "Foo(,)", "Foo(Call(_x_)", "[[Get]](_P_)",
                     "Foo(« _x_ )", "Foo(_x_,)"):
            with self.subTest(text=text), self.assertRaises(ValueError):
                calls(text)
        rule = self.named["HasBinding"]
        actual = [c.identity for line in rule.steps for c in calls(line)]
        compare_calls(rule, actual)
        for wrong in (list(reversed(actual)), actual[:-1], [*actual, actual[0]]):
            with self.assertRaisesRegex(ValueError, "call"):
                compare_calls(rule, wrong)

    def test_structured_call_coverage_counts_sites_and_targets_separately(self):
        rule = self.named["HasBinding"]
        actual = tuple(c.identity for line in rule.steps for c in calls(line))
        n = len(actual)
        self.assertGreater(n, 1)
        def report(*args, checked=n):
            return coverage([rule], {rule.key: args}, checked)

        self.assertIn(f"{n}/{n} source calls", report(actual))
        self.assertIn(f"adds {n} comparisons", report(actual, actual, checked=2*n))
        gap = report(actual[1:], checked=n-1)
        self.assertIn(f"{n-1}/{n} source calls", gap)
        self.assertIn(f"HasBinding ({actual[0][2]}{actual[0][1]})", gap)
        for cases in ((), (actual, actual[1:]), (tuple(reversed(actual)),), (actual + actual,), (actual, actual)):
            with self.assertRaises(ValueError):
                report(*cases)
        with self.assertRaisesRegex(ValueError, "source body"):
            coverage([rule], {}, 0)

    def test_internal_method_implementations_and_postconditions(self):
        usage = source_map.uses(self.index, "[[IsExtensible]]")
        self.assertIn("for an ordinary object: OrdinaryObject.[[IsExtensible]]", usage)
        self.assertIn("for a Proxy exotic object: ProxyExoticObject.[[IsExtensible]]", usage)
        queries = source_map.uses(self.index, "IsExtensible")
        self.assertIn("ProxyExoticObject.[[OwnPropertyKeys]] step 10", queries)
        self.assertIn("ProxyExoticObject.[[GetOwnProperty]] step 10.3", queries)
        self.assertIn("ProxyExoticObject.[[GetOwnProperty]] step 11", queries)
        self.assertEqual(queries.count("_target_  Object|Null → Object by 1, 2"), 5)
        rule = self.named["ProxyExoticObject.[[IsExtensible]]"]
        # A second call before copying the slot invalidates the reasoning
        # from validation. It could have revoked the proxy.
        changed = rule.steps[:1] + ("1. Perform ? IsExtensible(_O_).",) + rule.steps[1:]
        with self.assertRaisesRegex(ValueError, "cannot refine"):
            check_rule(replace(rule, steps=changed), self.interfaces)
        data = json.loads(self.declarations)
        data["interfaces"]["[[IsExtensible]]"]["header"] = "( ) → Object | Null"
        with self.assertRaisesRegex(ValueError, "incompatible internal method"):
            contracts.catalog(json.dumps(data), self.rules)

    def test_reject_bad_interfaces_and_missing_refinements_before_emission(self):
        def check(name, before, after, error):
            rule = self.named[name]
            changed = tuple(s.replace(before, after) for s in rule.steps)
            self.assertNotEqual(changed, rule.steps)
            with self.subTest(name=name, before=before, after=after), self.assertRaisesRegex(ValueError, error):
                check_rule(replace(rule, steps=changed), self.interfaces)

        check("HasBinding", "ToBoolean(? Get", "? ToBoolean(? Get", "marker")
        check("HasBinding", "ToBoolean(? Get", "ToBoolean(Get", "missing completion marker for Get")
        check("HasBinding", "? HasProperty", "! HasProperty", "normal completion")
        check("HasBinding", "_bindingObject_, _N_", "_N_, _bindingObject_", "expected Object")
        check("HasBinding", "_bindingObject_, _N_", "_bindingObject_", "expects")
        check("HasBinding", "Get(_bindingObject_", "Get(_notBound_", "unbound")
        check("HasBinding", "_unscopables_ is an Object", "_unscopables_ is a Number", "cannot refine")
        check("HasBinding", "Get(_bindingObject_", "GetX(_bindingObject_", "unknown")
        check("SameValue", "If _x_ is a Number", "If _x_ is a Boolean", "cannot refine")
        check("SameValue", "SameType(_x_, _y_) is *false*", "SameType(_x_, _y_) is *true*", "cannot refine")
        check("ToString", "(_argument_, 10)", "(_argument_, 37)", "no interface type")
        check("GetValue", "IsPrivateReference(_V_)", "IsSuperReference(_V_)", "cannot refine")
        check("MakeSuperPropertyReference", "is a Function Environment Record", "is an Environment Record", "cannot refine")
        check("Call", "IsCallable(_F_) is *false*", "IsCallable(_F_) is *true*", "cannot refine")
        check("PrivateGet", "If _entry_ is ~empty~", "If _entry_ is not ~empty~", "cannot read")
        check("DefineField", "_initializer_ is not ~empty~", "_initializer_ is ~empty~", "cannot refine")
        check("DefineField", "Let _initValue_ be *undefined*", "Let _v_ be *undefined*", "unbound")
        check("DefineField", "is a Private Name", "is a property key", "cannot refine")
        check("InitializeInstanceElements", "[[PrivateMethods]]", "[[Fields]]", "list of PrivateElement")
        check("ToPropertyKey", "a Symbol", "a Number", "non-Symbol primitive")
        check("ToPropertyKey", "! ToString", "? ToString", "normal completion")
        check("ToPropertyKey", "ToString(_key_)", "ToString(_argument_)", "normal completion")
        check("GetSuperBase", "is an ordinary object", "is an Object", "requires an ordinary object")
        check("ToPrimitive", "_hint_ be *\"number\"*", "_lost_ be *\"number\"*", "unbound")


def invoke(name, *args):
    return {"InvokeAbstractOperationExpression": {"name": name, "args": list(args), "tag": {"None": {}}}}


def marked(check, expr):
    return {"ReturnIfAbruptExpression": {"check": check, "expr": expr}}


class TextEncoder(unittest.TestCase):
    def test_reproduce_encoder_and_switch(self):
        text = text_encoder.snapshot()
        verify(text_encoder.generate(text))
        handler, into = text_encoder.rules(text)
        self.assertEqual([row["start"] for row in handler["rows"]], [128, 2048, 65536])
        self.assertEqual([row["offset"] for row in handler["rows"]], [192, 224, 240])
        self.assertEqual([into[key] for key in ("boundary", "short", "long")], [65535, 1, 2])
        with self.assertRaisesRegex(ValueError, "unmodified"):
            encoding_reader.extract({"encoding": b""})

    def test_order_and_nesting_matter(self):
        shape = {"1": "If A:", "1.1": "Do x.", "1.2": "Otherwise, stop.", "2": "Return."}
        body = "<ol><li>If <var>A</var>:<ol><li>Do x.<li>Otherwise, stop.</ol><li>Return.</ol>"
        self.assertEqual(web_steps.read(web_steps.steps(body), shape), {})
        for bad in (body.replace("<li>Otherwise, stop.</ol>", "</ol><li>Otherwise, stop."),
                    body.replace("Do x.", "Do y."), body.replace("</ol>", "", 1),
                    body.replace("<li>Return.", "<li>Do x.<li>Return."),
                    body.replace("Do x.", "<ol></ol>"), body.replace("Do x.", "Do x.</li></li>")):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                web_steps.read(web_steps.steps(bad), shape)

    def test_every_capacity_and_partial_writes(self):
        cases = list(encoding_probes.cases())
        self.assertEqual(len(cases), 898)
        self.assertEqual(len(set(cases)), len(cases))
        units = (0x41, 0xd83d, 0xde80, 0xd800)
        full = [0x41, 0xf0, 0x9f, 0x9a, 0x80, 0xef, 0xbf, 0xbd]
        for space, read, written in [(0, 0, 0), (4, 1, 1), (5, 3, 5), (7, 3, 5), (8, 4, 8), (9, 4, 8)]:
            dest = full[:written] + [0xa5] * (space - written)
            self.assertEqual(encoding_probes.predict(encoding_probes.Case(units, space)),
                             encoding_probes.observation([full, read, written, dest]))

    def test_byte_observations_require_unsigned_integers(self):
        for row in [None, [[], 0, 0], [[256], 1, 1, [0]], [[], True, 0, []], [[], 0, -1, []],
                    [[], 0, 0, [1.0]], [[], 0, 0, [-1]], [[], 0, 2**32, []]]:
            with self.subTest(row=row), self.assertRaises(ValueError):
                encoding_probes.observation(row)

    def test_encoder_rejects_gaps_overlaps_and_changed_control_flow(self):
        for key, field, wrong in (("handler", "mask", 31), ("handler", "width", 5),
                                  ("encode", "mode", "replacement"), ("encodeInto", "test", "greater than"),
                                  ("encodeInto", "partial", "skip"), ("process", "bytes", "discard"),
                                  ("interface", "source", "DOMString")):
            data = json.loads(text_encoder.snapshot())
            data["encoding"]["facts"][key][field] = wrong
            with self.subTest(key=key, field=field), self.assertRaises(ValueError):
                text_encoder.generate(json.dumps(data))
        for field, bad in (("start", 2047), ("start", 2049), ("count", 1), ("offset", 256)):
            data = json.loads(text_encoder.snapshot())
            data["encoding"]["facts"]["handler"]["rows"][1][field] = bad
            with self.subTest(field=field, bad=bad), self.assertRaises(ValueError):
                text_encoder.generate(json.dumps(data))

    def test_extracted_constants_drive_generation(self):
        data = json.loads(text_encoder.snapshot())
        facts = data["encoding"]["facts"]
        facts["handler"]["rows"][2]["offset"] = 241
        facts["encodeInto"]["long"] = 3
        changed = text_encoder.generate(json.dumps(data))
        self.assertIn("bytes(word(c), 3, 0xf1)", changed[text_encoder.ENCODER])
        self.assertIn("{ 3 } else { 1 }", changed[text_encoder.BUFFER])


class URLBytes(unittest.TestCase):
    def test_reproduce_path_and_form(self):
        text = opaque_model.snapshot()
        verify(opaque_model.generate(text))
        url, infra, alpha, keep = opaque_model.rules(text)
        self.assertEqual(len(alpha), 62)
        self.assertEqual(set(keep) - set(alpha), set(map(ord, "*-._")))
        self.assertEqual(infra["controls"]["last"], 31)
        self.assertEqual(url["state"]["final"], "%20")
        with self.assertRaisesRegex(ValueError, "unmodified"):
            opaque_reader.extract({"url": b"", "infra": b"", "encoding": b""})

    def test_code_labels_and_ranges(self):
        self.assertEqual(url_sets.points("U+0020 SPACE, and U+002A (*) to U+002C (,), inclusive"),
                         [32, 42, 43, 44])
        for bad in ("U+002A (+)", "U+002A (*) or U+002B (+)", "U+002A (*) to U+002B (+)",
                    "U+002B (+) to U+002A (*), inclusive", "U+002A (*), U+002A (*)",
                    "U+0100 (Ā)", "U+002A (*)!"):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                url_sets.points(bad)

    def test_changes_in_definitions_and_steps(self):
        for key, field, wrong in (("state", "beforeQuery", 35), ("state", "final", "+"),
                                  ("percent", "hex", "lower"), ("escaped", "inside", "copy"),
                                  ("serialize", "order", "value then name"), ("serialize", "join", 42),
                                  ("update", "field", "path"), ("update", "empty", "string")):
            data = json.loads(opaque_model.snapshot())
            data["url"]["facts"][key][field] = wrong
            with self.subTest(key=key, field=field), self.assertRaises(ValueError):
                opaque_model.generate(json.dumps(data))
        for key, field, value in (("path", "extends", "C0 control"), ("component", "add", [])):
            data = json.loads(opaque_model.snapshot())
            data["url"]["facts"]["sets"][key][field] = value
            with self.subTest(key=key, field=field), self.assertRaises(ValueError):
                opaque_model.generate(json.dumps(data))
        data = json.loads(opaque_model.snapshot())
        data["url"]["facts"]["serialize"]["join"] = 33
        self.assertIn("[0x21, ..output]", opaque_model.generate(json.dumps(data))[opaque_model.FORM_DATA])

    def test_opaque_and_form_cases(self):
        paths = list(opaque_probes.cases())
        self.assertEqual(len(set(paths)), 56)
        for suffix in ("?test", "?test#test"):
            case = opaque_probes.Case("space", 4, suffix)
            self.assertIn(case, paths)
            self.assertEqual(opaque_probes.path(case), "space   %20")
        self.assertEqual(opaque_probes.path(opaque_probes.Case("🚀", 0, "?")), "%F0%9F%9A%80")
        rows = list(form_probes.cases())
        self.assertEqual(len(rows), 249)
        self.assertEqual(len(set(rows)), len(rows))
        self.assertEqual(form_probes.component(tuple(map(ord, " +*~-%"))), "+%2B*%7E-%25")
        self.assertEqual(form_probes.component((0xd800,)), "%EF%BF%BD")
        self.assertEqual(form_probes.predict(form_probes.Case((((), ()), ((), ())))),
                         form_probes.observation("=&="))
        for bad in (None, False, 0, ["x"], [{"a": "b"}, "y"]):
            with self.assertRaises(ValueError):
                form_probes.observation(bad)
            with self.assertRaises(ValueError):
                opaque_probes.observation(bad)


class URLMethods(unittest.TestCase):
    def test_pinned_list_operations_and_bindings(self):
        text = url_methods.snapshot()
        verify(url_methods.generate(text))
        rules = url_methods.rules(text)
        self.assertEqual(len(rules), 8)
        self.assertEqual(rules["set"]["params"], ["name", "value"])
        self.assertEqual(rules["delete"]["params"], ["name", "optional value"])
        self.assertEqual(sum(rule["steps"][-1] == "update" for rule in rules.values()), 4)
        with self.assertRaisesRegex(ValueError, "unmodified"):
            url_reader.extract({"url": b""})
        for name, rule in rules.items():
            for step in range(len(rule["steps"])):
                source = json.loads(text)
                del source["url"]["facts"]["rules"][name]["steps"][step]
                with self.subTest(name=name, step=step), self.assertRaises(ValueError):
                    url_methods.generate(json.dumps(source))

    def test_branches_and_argument_types_are_not_interchangeable(self):
        for spec, path, wrong in [
                ("url", ("initial",), ["empty", "attached"]),
                ("url", ("detachedUpdate",), "serialize"),
                ("url", ("iterable",), ["value", "name"]),
                ("url", ("argumentType",), "DOMString"),
                ("url", ("rules", "set", "params"), ["value", "name"]),
                ("url", ("rules", "has", "params"), ["name", "value"]),
                ("url", ("rules", "getAll", "result"), "USVString?"),
                ("webidl", ("arity",), ["truncate"]),
                ("webidl", ("convert",), ["right to left"]),
                ("webidl", ("unsignedBits",), 16),
                ("infra", ("compare",), ["code points"]),
                ("infra", ("requires",), ["permutation", "nondecreasing"])]:
            data = json.loads(url_methods.snapshot())
            record = data[spec]["facts"]
            for key in path[:-1]:
                record = record[key]
            record[path[-1]] = wrong
            with self.subTest(path=path), self.assertRaises(ValueError):
                url_methods.generate(json.dumps(data))

    def test_source_steps_and_nesting(self):
        source = ("<p>The <dfn method for=URLSearchParams><code>append(name, value)</code></dfn> "
                  "method steps are:\n<ol><li>Append (name, value) to this's list.\n<li>Update this.</ol></div>")
        args = ["name", "value"]
        self.assertEqual(url_reader.algorithm(source, "append", args), ([1, 3], ["append name value", "update"]))
        for bad in [source.replace("Append (name, value)", "Append (value, name)"),
                    source.replace("Update", "Update and clear"), source + source,
                    source.replace("append(name, value)", "append(value, name)")]:
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                url_reader.algorithm(bad, "append", args)
        text = "    1.  If unreachable:\n        1.  Return.\n    1.  Done.</div>"
        for indent, expected in [("        ", ["If unreachable:", "Done."]),
                                 ("    ", ["If unreachable:", "Return.", "Done."])]:
            _, steps = url_reader.numbered(text.replace("        ", indent), "    1.  If", "</div>")
            self.assertEqual(list(url_reader.reached(steps, {"If unreachable:"})), expected)


class ArrayIndex(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        rules = read_algorithms(SNAPSHOT)
        cls.rules = {r.name: r for r in rules if r.clause in SIZE_HEADERS}
        cls.catalog = contracts.catalog(contracts.pinned(), rules)

    def edit(self, name, old, new):
        rule = self.rules[name]
        self.assertIn(old, "\n".join(rule.steps))
        return replace(rule, steps=tuple(x.replace(old, new) for x in rule.steps))

    def test_dependencies_and_variables(self):
        self.assertEqual(set(self.rules), {"ToLength", "ToIndex", "LengthOfArrayLike", "Array.prototype.at"})
        for rule in self.rules.values():
            with self.subTest(rule.name):
                check_rule(rule, self.catalog)
                for i in range(len(rule.steps)):
                    with self.assertRaises(ValueError):
                        emit(replace(rule, steps=rule.steps[:i] + rule.steps[i+1:]))
                rename = lambda s: re.sub(r"_(\w+)_", r"_fresh\1_", s)
                renamed = replace(rule, steps=tuple(map(rename, rule.steps)),
                                  parameters=tuple((rename(v), formal) for v, formal in rule.parameters))
                self.assertEqual(emit(renamed), emit(rule))
                check_rule(renamed, self.catalog)

    def test_width_is_read_from_the_spec(self):
        for name in ("ToLength", "ToIndex"):
            smaller = self.edit(name, ">53<", ">52<")
            code, _ = emit(smaller)
            self.assertIn("JSSize::maximum(52)", code)
            self.assertNotIn("JSSize::maximum(53)", code)
            check_rule(smaller, self.catalog)
            with self.assertRaisesRegex(ValueError, "embed"):
                emit(self.edit(name, ">53<", ">54<"))

    def test_reject_different_effects_and_interval(self):
        for name, before, after in (
                ("ToLength", "*+0*", "*-0*"), ("ToLength", "min(", "max("),
                ("ToIndex", "from 0", "from 1"), ("ToIndex", "*RangeError*", "*TypeError*"),
                ("LengthOfArrayLike", "? ToLength(", "! ToLength("), ("LengthOfArrayLike", '"length"', '"size"'),
                ("LengthOfArrayLike", "ℝ(", "𝔽("), ("Array.prototype.at", "? ToObject", "! ToObject"),
                ("Array.prototype.at", "_len_ + _relativeIndex_", "_len_ - _relativeIndex_"),
                ("Array.prototype.at", "_k_ ≥", "_k_ >"),
                ("Array.prototype.at", "! ToString", "? ToString"),
                ("Array.prototype.at", "𝔽(_k_)", "𝔽(_relativeIndex_)")):
            with self.subTest(name=name, before=before), self.assertRaises(ValueError):
                emit(self.edit(name, before, after))

    def test_normal_key_requires_the_bounds_check(self):
        r = self.rules["Array.prototype.at"]
        with self.assertRaisesRegex(ValueError, "bounds"):
            check_rule(replace(r, steps=r.steps[:-2] + r.steps[-1:]), self.catalog)
        with self.assertRaisesRegex(ValueError, "bounds"):
            check_rule(self.edit(r.name, "𝔽(_k_)", "𝔽(_relativeIndex_)"), self.catalog)
        with self.assertRaisesRegex(ValueError, "! ToString"):
            check_rule(self.edit(r.name, "! ToString", "? ToString"), self.catalog)
        with self.assertRaisesRegex(ValueError, "integral Number"):
            check_rule(self.edit("LengthOfArrayLike", "? ToLength(", "? ToNumber("), self.catalog)

    def test_only_reviewed_result_types_are_reported(self):
        for name in ("ToIndex", "LengthOfArrayLike", "ToLength"):
            rule = self.rules[name]
            exact, broad = ("a non-negative integral Number", "a Number") if name == "ToLength" else (
                "a non-negative integer", "a math value")
            header = rule.header.replace(exact, broad)
            self.assertIn("refined ECMA-262", check_header(rule, header))
            with self.assertRaisesRegex(ValueError, "signature mismatch"):
                check_header(rule, header, strict=True)
            with self.assertRaisesRegex(ValueError, "signature mismatch"):
                check_header(rule, header.replace("throw", "abrupt"))

    def test_candidate_array_runs_both_new_helpers(self):
        raw = draft.INDEX_SNAPSHOT.read_text(encoding="utf-8")
        rules = read_algorithms(raw, headers=draft.SIZES, productions={})
        rendered = draft.compare_sizes(rules)
        for call in ("candidate_to_absolute_index(", "candidate_length_of_array_like(", "candidate_size("):
            self.assertIn("<- " + call if "size" not in call else "\n        " + call, rendered)
        self.assertIn(".map(candidate_clamp)", rendered)
        self.assertNotIn("vm.length_of_array_like(", rendered)
        a, b, c = rules
        with self.assertRaises(ValueError):
            draft.compare_sizes([replace(a, steps=tuple(s.replace("between 0", "between 1") for s in a.steps)), b, c])
        with self.assertRaises(ValueError):
            draft.compare_sizes([a, b, replace(c, steps=tuple(s.replace("! ToString", "? ToString") for s in c.steps))])


class StringIndex(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        all_rules = read_algorithms(SNAPSHOT)
        cls.rules = {r.name.removeprefix("String.prototype."): r for r in all_rules if r.clause in INDEX_HEADERS}
        cls.catalog = contracts.catalog(contracts.pinned(), all_rules)

    def edited(self, name, before, after):
        rule = self.rules[name]
        self.assertIn(before, "\n".join(rule.steps))
        return replace(rule, steps=tuple(s.replace(before, after) for s in rule.steps))

    def test_binding_names_and_each_required_step(self):
        self.assertEqual(set(self.rules), {"ToIntegerOrInfinity", "at", "charAt", "charCodeAt", "codePointAt"})
        for rule in self.rules.values():
            with self.subTest(rule.name):
                check_rule(rule, self.catalog)
                for i in range(len(rule.steps)):
                    with self.assertRaises(ValueError):
                        emit(replace(rule, steps=rule.steps[:i] + rule.steps[i+1:]))
                rename = lambda s: re.sub(r"_(\w+)_", r"_new\1_", s)
                renamed = replace(rule, steps=tuple(map(rename, rule.steps)),
                                  parameters=tuple((rename(v), formal) for v, formal in rule.parameters))
                self.assertEqual(emit(renamed), emit(rule))
                check_rule(renamed, self.catalog)

    def test_unknown_bounds_or_changed_operand(self):
        for name, before, after in (
                ("ToIntegerOrInfinity", "return -∞", "return +∞"),
                ("ToIntegerOrInfinity", "*-0*", "*+0*"),
                ("ToIntegerOrInfinity", "truncate(", "floor("),
                ("at", "_len_ + _relativeIndex_", "_len_ - _relativeIndex_"),
                ("at", "Let _k_ be _len_", "Let _other_ be _len_"),
                ("at", "_relativeIndex_ ≥ 0", "_relativeIndex_ > 0"),
                ("at", "_k_ ≥ _len_", "_k_ > _len_"),
                ("at", "_k_ + 1", "_k_ + 2"),
                ("charAt", "the empty String", "*null*"),
                ("charCodeAt", "_position_ within", "_size_ within"),
                ("codePointAt", "CodePointAt(_S_, _position_)", "CodePointAt(_S_, _pos_)"),
                ("codePointAt", "_position_ &lt; 0", "_position_ ≤ 0"),
                ("codePointAt", "[[CodePoint]]", "[[CodeUnitCount]]")):
            with self.subTest((name, before)), self.assertRaises(ValueError):
                emit(self.edited(name, before, after))

    def test_in_bounds_and_miss_are_read_separately(self):
        a = self.rules["charCodeAt"]
        b = self.rules["charAt"]
        self.assertIn("None => Str(JSString::units([]))", emit(self.edited("charCodeAt", "*NaN*", "the empty String"))[0])
        change, _ = emit(replace(a, steps=(*a.steps[:-1], b.steps[-1])))
        self.assertIn("Some(k) => Str(JSString::singleton(", change)
        self.assertIn("None => Number(JSNumber::nan)", change)

    def test_mathematical_equation_is_part_of_the_input(self):
        for before, after in (("towards zero", "upwards"), ("-floor(-_x_)", "floor(_x_)"),
                              ('id="eqn-truncate"', 'id="other"')):
            with self.subTest(before), self.assertRaisesRegex(ValueError, "truncate"):
                read_algorithms(SNAPSHOT.replace(before, after))

    def test_position_literals_and_signature_discrepancy(self):
        self.assertEqual(unicode_tree.number(-0.0), "*-0*<sub>𝔽</sub>")
        self.assertEqual(unicode_tree.number(0.0), "*+0*<sub>𝔽</sub>")
        for n in (0, False, 1.0, "0"):
            with self.assertRaises(ValueError):
                unicode_tree.number(n)
        rule = self.rules["ToIntegerOrInfinity"]
        omitted = rule.header.replace(INTEGER_RANGE + ",", "an integer")
        self.assertIsNone(check_header(rule, rule.header, strict=True))
        self.assertIn("omits both infinities", check_header(rule, omitted))
        with self.assertRaisesRegex(ValueError, "signature mismatch"):
            check_header(rule, omitted, strict=True)
        with self.assertRaisesRegex(ValueError, "signature mismatch"):
            check_header(rule, omitted.replace("integer", "integral Number"))
        with self.assertRaisesRegex(ValueError, "signature mismatch"):
            check_header(self.rules["at"], omitted)

    def test_draft_uses_the_candidate_helper(self):
        excerpt = draft.INDEX_SNAPSHOT.read_text(encoding="utf-8")
        self.assertEqual(draft.indices(excerpt), draft.INDEX_OUTPUT.read_text(encoding="utf-8"))
        with self.assertRaises(ValueError):
            draft.indices(excerpt + "\n")
        helper, method = read_algorithms(excerpt, headers=draft.INDICES, productions={})
        pair = draft.compare_index(helper, method)
        self.assertIn("let k <- candidate_to_absolute_index(", pair)
        self.assertIn("candidate_absolute_agrees", pair)
        with self.assertRaises(ValueError):
            draft.compare_index(replace(helper, steps=tuple(s.replace(" + ", " - ") for s in helper.steps)), method)


class IdentifierUnicode(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = unicode_id.pinned()
        cls.spans = unicode_id.runs(cls.raw)

    def test_each_code_point_matches_the_emitted_tree(self):
        u = unicode_id
        code = u.generate(self.raw)
        verify({u.OUTPUT: code})
        spans = u.emitted(code)
        self.assertEqual(len(spans), 1084)
        self.assertEqual(sum(s.hi - s.lo for s in spans), 149240)
        self.assertEqual(sum(s.hi - s.lo for s in spans if s.starts), 145916)
        self.assertEqual(len(list(u.intervals(self.raw))), 2194)
        with self.assertRaisesRegex(ValueError, "DerivedCoreProperties"):
            u.extract(self.raw.encode())
        with self.assertRaisesRegex(ValueError, "ID_Start differs at U\\+0030"):
            u.check(self.raw, u.emitted(code.replace("0x30, 0x3a, false", "0x30, 0x3a, true")))
        with self.assertRaisesRegex(ValueError, "subtree"):
            u.emitted(code.replace("part_6_0, ", "gap(), ", 1))
        with self.assertRaisesRegex(ValueError, "subtree"):
            u.emitted(code.replace("span(", "other(", 1))

    def test_probe_terms_preserve_the_selected_code_point_and_property(self):
        u = unicode_id
        for spelling, n in (("U+0000", 0), ("U+10FFFF", u.TOP - 1), ("U+200c", 0x200c)):
            self.assertEqual(u.point(spelling), n)
        for bad in ("U+000", "U+110000", "U+_FFF", "1F4D6"):
            with self.assertRaises(argparse.ArgumentTypeError):
                u.point(bad)
        self.assertTrue(u.arguments(self.spans, 0x200c).endswith("⟨0x200c, 0x200e, false, true⟩, 0x200c"))
        self.assertEqual(u.arguments(self.spans, 0xd801), "[], ⟨0xd800, 0xe000, false, false⟩, 0xd801")

    def test_intervals_must_be_ordered_scalar_and_nested_by_property(self):
        u = unicode_id
        body = ("1 0041..005A ; ID_Start\n2 0061..007A ; ID_Start\n"
                "3 0041..0042 ; ID_Continue\n4 0043..005A ; ID_Continue\n5 0061..007A ; ID_Continue\n")
        self.assertEqual(u.runs(u.HEADER + body), [u.Span(65, 91, True), u.Span(97, 123, True)])
        for old, new in (("005A", "D800"), ("007A", "110000"), ("0043", "0042"),
                         ("0043", "0044"), ("0061", "0080"), ("ID_Start", "XID_Start"),
                         ("5 0061", "3 0061"), ("4 0043", "4 005B")):
            with self.subTest(change=new), self.assertRaises(ValueError):
                u.runs(u.HEADER + body.replace(old, new))

    def test_witnesses_cover_every_interval_and_the_gaps(self):
        u = unicode_id
        points = {0, 0xd800, 0xdfff, 0xe000, u.TOP - 1}
        expect = bytearray(u.TOP)
        for s in self.spans:
            points.update((s.lo - 1, s.lo, s.hi - 1, s.hi))
            expect[s.lo:s.hi] = bytes([1 + s.starts]) * (s.hi - s.lo)
        for n in sorted(points):
            path, lo, hi, start, part = u.locate(self.spans, n)
            self.assertTrue(lo <= n < hi)
            self.assertEqual((start, part), (expect[n] == 2, expect[n] >= 1))
            self.assertLessEqual(len(path), 11)
        for n in (-1, u.TOP):
            with self.assertRaisesRegex(ValueError, "outside"):
                u.locate(self.spans, n)


class Unicode(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        all_rules = read_algorithms(SNAPSHOT)
        cls.rules = {r.name: r for r in all_rules if r.clause in UNICODE_HEADERS}
        cls.catalog = contracts.catalog(contracts.pinned(), all_rules)

    def edited(self, name, before, after):
        rule = self.rules[name]
        self.assertIn(before, "\n".join(rule.steps))
        return replace(rule, steps=tuple(s.replace(before, after) for s in rule.steps))

    def test_independent_web_inputs(self):
        source = web_strings.snapshot()
        verify(web_strings.generate(source))
        for spec, key, value in (
                ("ecma", "unitBits", 8), ("ecma", "lengthBits", 32),
                ("infra", "trail", [0xdc00, 0xdffe]), ("infra", "max", 0x10fffe),
                ("infra", "replace", 0x003f), ("webidl", "usv", ["DOMString"]),
                ("webidl", "dom", ["LegacyNullToEmptyString", "! ToString", "same code units"])):
            data = json.loads(source)
            data[spec]["facts"][key] = value
            with self.subTest((spec, key)), self.assertRaises(ValueError):
                web_strings.generate(json.dumps(data))
        with self.assertRaisesRegex(ValueError, "unmodified"):
            usv_reader.extract({"ecma": b""})

    def test_all_positions_and_binding_names(self):
        self.assertEqual(self.rules.keys(), unicode_model.READERS.keys())
        for rule in self.rules.values():
            with self.subTest(rule.name):
                check_rule(rule, self.catalog)
                for i in range(len(rule.steps)):
                    with self.assertRaises(ValueError):
                        emit(replace(rule, steps=rule.steps[:i] + rule.steps[i+1:]))
                rename = lambda s: re.sub(r"_(\w+)_", r"_new\1_", s)
                renamed = replace(rule, steps=tuple(map(rename, rule.steps)),
                                  parameters=tuple((rename(v), formal) for v, formal in rule.parameters))
                self.assertEqual(emit(renamed), emit(rule))
                check_rule(renamed, self.catalog)

    def test_reject_semantic_drift_before_generation(self):
        for name, source, changed in (
                ("UTF16EncodeCodePoint", "floor(", "ceil("),
                ("UTF16EncodeCodePoint", "modulo 0x400", "modulo 0x401"),
                ("UTF16EncodeCodePoint", "_cu1_ and _cu2_", "_cu2_ and _cu1_"),
                ("UTF16SurrogatePairToCodePoint", "× 0x400", "× 0x200"),
                ("UTF16SurrogatePairToCodePoint", "_trail_ -", "_lead_ -"),
                ("CodePointsToString", "of _text_", "of _result_"),
                ("CodePointAt", "nor a trailing", "or a trailing"),
                ("CodePointAt", "_first_ is a trailing surrogate or", "_second_ is a trailing surrogate or"),
                ("CodePointAt", "[[CodeUnitCount]]: 2", "[[CodeUnitCount]]: 1"),
                ("CodePointAt", "[[IsUnpairedSurrogate]]: *false*", "[[IsUnpairedSurrogate]]: *true*"),
                ("CodePointAt", "(_first_, _second_)", "(_second_, _first_)"),
                ("StringToCodePoints", "_cp_.[[CodeUnitCount]]", "1"),
                ("IsStringWellFormedUnicode", "return *false*", "return *true*"),
                ("RequireObjectCoercible", "*null*", "*false*"),
                ("String.prototype.isWellFormed", "Perform ?", "Perform !"),
                ("String.prototype.toWellFormed", "0xFFFD", "0xFFFE"),
                ("String.prototype.toWellFormed", "_k_ + _cp_", "_strLen_ + _cp_")):
            with self.subTest((name, source)), self.assertRaises(ValueError):
                emit(self.edited(name, source, changed))

    def test_bounds_types_and_effects(self):
        for name, source, changed in (
                ("CodePointAt", "_position_ + 1 = _size_", "_position_ = _size_"),
                ("CodePointAt", "_position_ &lt; _size_", "_position_ ≤ _size_"),
                ("CodePointAt", "index _position_ within", "index _size_ within"),
                ("StringToCodePoints", "CodePointAt(_string_, _position_)", "CodePointAt(_string_, _size_)"),
                ("StringToCodePoints", "Append _cp_.[[CodePoint]]", "Append _cp_.[[CodeUnitCount]]"),
                ("String.prototype.toWellFormed", "UTF16EncodeCodePoint(_cp_.[[CodePoint]])",
                 "UTF16EncodeCodePoint(_cp_.[[IsUnpairedSurrogate]])"),
                ("String.prototype.isWellFormed", "Perform ?", "Perform !"),
                ("String.prototype.isWellFormed", "? ToString", "ToString")):
            with self.subTest((name, source)), self.assertRaises(ValueError):
                check_rule(self.edited(name, source, changed), self.catalog)

    def test_arithmetic_is_structural(self):
        a = {"DecimalMathValueLiteral": {"n": 4}}
        b = {"DecimalMathValueLiteral": {"n": 2}}
        expr = {"BinaryExpression": {"left": a, "op": {"Sub": {}}, "right": b}}
        division = {"BinaryExpression": {"left": expr, "op": {"Div": {}}, "right": b}}
        self.assertEqual(unicode_tree.term(division), "(4 - 2) / 2")
        division["BinaryExpression"]["op"] = {"Mod": {}}
        self.assertEqual(unicode_tree.term(division), "((4 - 2) modulo 2)")
        division["BinaryExpression"]["op"] = {"Subtract": {}}
        with self.assertRaises(ValueError):
            unicode_tree.term(division)
        with self.assertRaisesRegex(ValueError, "unreviewed"):
            unicode_tree.unicode_steps("CodePointAt", {}, ["a different rule"])

    def test_string_repair_spans_both_generated_files(self):
        rules = read_algorithms(SNAPSHOT)
        explanation = explain(unicode_model.REPAIR, rules, CORRECTIONS, generate(rules))
        for needle in ("code_points.hthr:", "well_formed.hthr:", "fn Calls::to_well_formed", "fn UTF16::repair"):
            self.assertIn(needle, explanation)


class Collections(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        rules = read_algorithms(SNAPSHOT)
        cls.rules = {r.name: r for r in rules}
        cls.interfaces = contracts.catalog(contracts.pinned(), rules)

    def changed(self, name, before, after):
        rule = self.rules[name]
        self.assertIn(before, "\n".join(rule.steps))
        return replace(rule, steps=tuple(s.replace(before, after) for s in rule.steps))

    def test_live_callback_arguments_are_derived_from_the_guard(self):
        for owner in ("Map", "Set"):
            name = f"{owner}.prototype.forEach"
            sites = check_rule(self.rules[name], self.interfaces)
            _, ((_, data),) = sites[7, 3, 1]
            a, b, receiver = data["arguments"][2]["items"]
            for arg in (a, b):
                self.assertEqual((arg["inferred"], arg["refined"], arg["evidence"]),
                                 ("Value|Empty", "Value", [(7, 3)]))
            self.assertFalse(receiver["refine"])
            for before, after, error in [
                ("_index_]", "_numEntries_]", "missing bound"),
                ("Set _numEntries_ to", "Set _index_ to", "cannot refresh"),
                ("is not ~empty~", "is ~empty~", "cannot refine"),
                ("If _e_.[[Key]]" if owner == "Map" else "If _e_", "If _callback_", "cannot refine"),
            ]:
                with self.subTest(owner=owner, change=after), self.assertRaisesRegex(ValueError, error):
                    check_rule(self.changed(name, before, after), self.interfaces)

    def test_for_each_reads_the_arguments_and_requires_a_fresh_length(self):
        name = "Map.prototype.forEach"
        rule = self.changed(name, "_e_.[[Value]], _e_.[[Key]]", "_e_.[[Key]], _e_.[[Value]]")
        self.assertIn("[key, item, receiver]", visit_model.read(rule).emit())
        renamed = self.changed(name, "_numEntries_", "_limit_")
        self.assertEqual(visit_model.read(renamed), visit_model.read(self.rules[name]))
        for before, after in [
            ("_thisArg_, «", "_M_, «"),
            ("_index_ + 1", "_index_ + 2"),
            ("Perform ? Call", "Perform ! Call"),
            ("Set _numEntries_ to the number of elements in _entries_", "Set _numEntries_ to _index_"),
            ("[[MapData]]", "[[SetData]]"),
            ("Return *undefined*", "Return _M_"),
        ]:
            with self.subTest(change=after), self.assertRaises(ValueError):
                visit_model.read(self.changed(name, before, after))

    def test_slots_loop_bounds_and_short_circuit_evidence(self):
        for name, before, after, error in [
            ("Map.prototype.set", "[[MapData]])", "[[SetData]])", "missing RequireInternalSlot"),
            ("Map.prototype.get", "_p_.[[Key]] is not ~empty~ and ", "", "cannot refine"),
            ("Set.prototype.has", "_e_ is not ~empty~ and ", "", "cannot refine"),
            ("Set.prototype.has", "_e_ is not ~empty~", "_value_ is not ~empty~", "cannot refine"),
            ("SetDataIndex", "[_index_]", "[_size_]", "missing bound"),
            ("SetDataIndex", "elements in _setData_", "elements in _value_", "Set data length"),
            ("SetDataIndex", "&lt; _size_", "&lt; _index_", "index and list length"),
            ("Set.prototype.add", "[[SetData]])", "*undefined*)", "expected SlotName"),
        ]:
            with self.subTest(name=name, change=after), self.assertRaisesRegex(ValueError, error):
                check_rule(self.changed(name, before, after), self.interfaces)
        sites = check_rule(self.rules["Map.prototype.getOrInsertComputed"], self.interfaces)
        for path in ((5, 1), (8, 1)):
            _, ((_, data),) = sites[path]
            key = data["arguments"][0]
            self.assertEqual((key["inferred"], key["refined"], key["evidence"]), ("Value|Empty", "Value", [path]))

    def test_upsert_observes_callback_then_rescans(self):
        name = "Map.prototype.getOrInsertComputed"
        rule = self.rules[name]
        code, _ = emit(rule)
        self.assertEqual(code.count("rt.vm.call("), 1)
        self.assertEqual(code.count("Collections::read_map"), 2)
        before, after = code.split("rt.vm.call(")
        self.assertIn("Rows::locate(initial,", before)
        self.assertLess(after.index("Collections::read_map"), after.index("Rows::locate(rows,"))
        for begin, end in [(2, 3), (4, 6), (5, 6), (6, 7), (7, 11), (9, 10)]:
            with self.subTest(skip=begin), self.assertRaises(ValueError):
                emit(replace(rule, steps=rule.steps[:begin] + rule.steps[end:]))
        for old, new in [("« _key_ »", "« _M_ »"), ("*undefined*, «", "_M_, «"),
                         ("? Call", "! Call"), ("_callback_) is *false*", "_callback_) is *true*"),
                         ("SameValue(_p_.[[Key]]", "SameValue(_p_.[[Value]]")]:
            with self.subTest(edit=new), self.assertRaises(ValueError):
                emit(self.changed(name, old, new))

    def test_entry_updates_keep_the_right_fields(self):
        for name, before, after in [
            ("Map.prototype.set", "[[Key]]: _key_", "[[Key]]: _value_"),
            ("Map.prototype.set", "Append _p_", "Append _M_"),
            ("Map.prototype.delete", "Set _p_.[[Value]]", "Set _p_.[[Key]]"),
            ("Map.prototype.delete", "Return *true*.", "Return _p_.[[Value]]."),
            ("Map.prototype.clear", "of _M_.[[MapData]]", "of _M_.[[SetData]]"),
            ("Set.prototype.clear", "whose value is _e_", "whose value is _S_"),
            ("Set.prototype.delete", "whose value is _e_", "whose value is _value_"),
            ("SetDataIndex", "_index_ + 1", "_index_ + 2"),
            ("SetDataHas", "~not-found~", "~empty~"),
        ]:
            with self.subTest(name=name, change=after), self.assertRaises(ValueError):
                emit(self.changed(name, before, after))
        fresh, _ = emit(self.changed("Map.prototype.set", "    1. Return _M_.", "    1. Return _p_.[[Value]]."))
        self.assertIn(".map(λ _ => value)", fresh)
        alternative, _ = emit(self.changed("Map.prototype.has", "return *true*.", "return *false*."))
        self.assertNotEqual(alternative, emit(self.rules["Map.prototype.has"])[0])
        self.assertEqual(alternative.count("Eval::pure(Boolean(false))"), 2)


class Ordering(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        rules = read_algorithms(SNAPSHOT)
        cls.interfaces = contracts.catalog(contracts.pinned(), rules)
        cls.rules = {r.name: r for r in rules}

    def changed(self, name, before, after):
        rule = self.rules[name]
        self.assertIn(before, "\n".join(rule.steps))
        return replace(rule, steps=tuple(s.replace(before, after) for s in rule.steps))

    def test_both_bounds_and_suppression_need_the_right_evidence(self):
        for before, after, message in [
            ("min(_lx_, _ly_)", "min(_lx_, _lx_)", "missing bound.*_py_"),
            ("min(_lx_, _ly_)", "min(_ly_, _ly_)", "missing bound.*_px_"),
            ("length of _px_", "length of _x_", "String length"),
            ("ToNumeric(_px_)", "ToNumeric(_x_)", "can run user code"),
            ("ToNumeric(_py_)", "ToNumeric(_y_)", "can run user code"),
            ("_nx_ is *undefined*", "_nx_ is *null*", "inconsistent type"),
            ("_nx_ is *undefined*", "_nx_ is a BigInt", "cannot refine"),
        ]:
            rule = self.changed("IsLessThan", before, after)
            with self.subTest(change=after), self.assertRaisesRegex(ValueError, message):
                check_rule(rule, self.interfaces)
        rule = self.changed("ToNumeric", "ToNumber(_primValue_)", "ToNumber(_value_)")
        with self.assertRaisesRegex(ValueError, "can run user code"):
            check_rule(rule, self.interfaces)
        for name, paths in [("IsLessThan", [[(1, 1), (2, 3)], [(1, 2), (2, 2)]]),
                            ("ToNumeric", [[(1,), (2,)]])]:
            sites = check_rule(self.rules[name], self.interfaces)
            evidence = [data["primitive_from"] for _, cs in sites.values()
                        for _, data in cs if "no_user_code" in data]
            self.assertEqual(evidence, paths)

    def test_nonfinite_values_cannot_reach_the_mathematical_comparison(self):
        for name, before, after in [
            ("Number::lessThan", "_x_ is *+∞*", "_x_ is *-∞*"),
            ("IsLessThan", "_nx_ or _ny_ is *NaN*", "_nx_ is *NaN*"),
            ("IsLessThan", "_ny_ is *+∞*", "_ny_ is *-∞*"),
        ]:
            with self.subTest(name=name, change=after), self.assertRaisesRegex(ValueError, "non-finite"):
                emit(self.changed(name, before, after))

    def test_exact_control_flow_and_earlier_syntax(self):
        for name, before, after in [
            ("IsLessThan", "ascending order", "descending order"),
            ("IsLessThan", "0 ≤ _i_ &lt;", "0 ≤ _i_ ≤"),
            ("IsLessThan", "ToPrimitive(_y_", "ToPrimitive(_x_"),
            ("IsLessThan", "BigInt::lessThan(_nx_, _py_)", "BigInt::lessThan(_py_, _nx_)"),
            ("IsLessThan", "suppress-effects", "effects"),
            ("BigInt::lessThan", "ℝ(_y_)", "ℝ(_x_)"),
            ("ToNumeric", "is a BigInt", "is a Number"),
            ("<=", "either *true* or *undefined*", "either *false* or *undefined*"),
            (">", "IsLessThan(_rVal_, _lVal_", "IsLessThan(_lVal_, _lVal_"),
        ]:
            with self.subTest(name=name, change=after), self.assertRaises(ValueError):
                emit(self.changed(name, before, after))
        for name in ("Number::lessThan", "BigInt::lessThan", "<", ">="):
            rule = self.rules[name]
            last = rule.steps[-1].removeprefix("1. Return ")
            earlier = (*rule.steps[:-2], rule.steps[-2] + " Otherwise, return " + last)
            self.assertEqual(emit(replace(rule, steps=earlier)), emit(rule))

    def test_structured_integer_loop_and_effect_annotation(self):
        def ref(name):
            return {"ReferenceExpression": {"ref": {"Variable": {"name": name, "nt": None}}}}

        def block(*items):
            return {"BlockStep": {"block": {"StepBlock": {
                "steps": [{"SubStep": {"step": s, "directive": None}} for s in items]}}}}

        high = {"MathFuncExpression": {"op": {"Min": {}}, "args": [ref("lx"), ref("ly")]}}
        loop = {"variable": ref("i")["ReferenceExpression"]["ref"], "ascending": True, "lowInclusive": True,
                "highInclusive": False, "low": {"DecimalMathValueLiteral": {"n": 0}}, "high": high, "body": block()}
        call = invoke("ToNumeric", ref("p"))
        call["InvokeAbstractOperationExpression"]["tag"] = {"AfterCall": {"c": "suppress-effects"}}
        steps = block({"ForEachIntegerStep": loop}, {"ReturnStep": {"expr": marked(True, call)}})
        self.assertEqual(order_tree.order_steps("IsLessThan", steps, []), (
            "1. For each integer _i_ such that 0 ≤ _i_ &lt; min(_lx_, _ly_), in ascending order, do",
            '1. Return ? <emu-meta suppress-effects="user-code">ToNumeric(_p_)</emu-meta>.',
        ))
        for key in ("ascending", "lowInclusive", "highInclusive"):
            loop[key] = not loop[key]
            with self.subTest(flag=key), self.assertRaisesRegex(ValueError, "half-open"):
                order_tree.order_steps("IsLessThan", steps, [])
            loop[key] = not loop[key]
        high["MathFuncExpression"]["op"] = {"Max": {}}
        with self.assertRaisesRegex(ValueError, "minimum"):
            order_tree.order_steps("IsLessThan", steps, [])


class LooseComparison(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rules = read_algorithms(SNAPSHOT)
        cls.original = next(rule for rule in cls.rules if rule.name == "IsLooselyEqual")
        cls.rule, = correct([cls.original], CORRECTIONS)

    def test_ordered_unfolding_preserves_each_completion_marker(self):
        body, *modes = loose_unfold.read(self.original, WEB_HOST)
        self.assertEqual(modes, ["AssertNormal", "AssertNormal"])
        for x in (False, True):
            for y in (False, True):
                with self.subTest(left=x, right=y):
                    fixes = [fix for fix, apply in zip(CORRECTIONS, (x, y), strict=True) if apply]
                    edited, = correct([self.original], fixes)
                    self.assertEqual(loose_unfold.read(edited, WEB_HOST),
                                     (body, *["Propagate" if flag else "AssertNormal" for flag in (x, y)]))
        for before, after in [("! ToNumber(_x_)", "? ToNumber(_x_)"),
                              ("? ToPrimitive(_x_)", "! ToPrimitive(_x_)"),
                              ("! IsLooselyEqual(_y_, _x_)", "? IsLooselyEqual(_y_, _x_)"),
                              ("*undefined*, return *true*.", "*undefined*, return *false*.")]:
            changed = replace(self.rule, steps=tuple(s.replace(before, after) for s in self.rule.steps))
            with self.subTest(change=after), self.assertRaisesRegex(ValueError, "confined"):
                loose_unfold.generate(self.original, changed, WEB_HOST)
        steps = list(self.rule.steps)
        steps[2], steps[3] = steps[3], steps[2]
        with self.assertRaises(ValueError):
            loose_unfold.read(replace(self.rule, steps=tuple(steps)), WEB_HOST)

    def test_each_boolean_assertion_has_an_independent_counterexample(self):
        interfaces = contracts.catalog(contracts.pinned(), self.rules)
        for keep, pair, path in [(0, "Object', 'Boolean", 10), (1, "Boolean', 'Object", 9)]:
            partly, = correct([self.original], [CORRECTIONS[keep]])
            with self.subTest(step=path):
                with self.assertRaisesRegex(ValueError, pair + ".*can throw"):
                    emit(partly)
                with self.assertRaisesRegex(ValueError, f"step {path}: ! IsLooselyEqual can throw"):
                    check_rule(partly, interfaces)
        facts = check_rule(self.rule, interfaces)
        normal = [(path, site.name) for path, (_, sites) in facts.items()
                  for site, data in sites if "normal" in data and data["normal_from"]]
        self.assertEqual(len(normal), 10)
        self.assertIn(((7, 3), "IsLooselyEqual"), normal)
        self.assertIn(((9,), "ToNumber"), normal)
        self.assertNotIn(((9,), "IsLooselyEqual"), normal)

    def test_exact_adoption_of_each_edit_in_another_edition(self):
        text = SNAPSHOT
        for fix in CORRECTIONS:
            text = text.replace(fix.before, fix.after)
            with self.assertRaisesRegex(ValueError, "stale"):
                translate(text)
            self.assertNotIn(fix.reason, agreement(text.encode()))
        self.assertNotIn("// Correction:", agreement(text.encode()))
        with self.assertRaisesRegex(ValueError, "stale"):
            agreement(text.replace(CORRECTIONS[0].after, CORRECTIONS[0].after.replace("_x_", "_y_")).encode())

    def test_every_tag_pair_and_recursive_cycle(self):
        table = loose.specialize(self.rule, WEB_HOST)
        self.assertEqual(len(table), 64)
        self.assertEqual(sum(v == "web" for v in table.values()), 4)
        self.assertEqual(sum(isinstance(v, loose.Read) for v in table.values()), 10)
        self.assertEqual(table["Boolean", "Object"].other.tag, "Number")
        self.assertTrue(table["Object", "Symbol"].left)
        for before, after, message in [
            ("! IsLooselyEqual(_y_, _x_)", "! IsLooselyEqual(_x_, _y_)", "non-decreasing"),
            ("_n_ is *undefined*", "_n_ is *null*", "StringToBigInt"),
            ("? ToPrimitive(_y_)", "! ToPrimitive(_y_)", "unsupported"),
            ("ℝ(_x_) = ℝ(_y_)", "ℝ(_x_) = ℝ(_x_)", "mathematical"),
            ("_x_ is not finite", "_x_ is finite", "non-finite"),
            ("_x_ has an [[IsHTMLDDA]]", "_y_ has an [[IsHTMLDDA]]", "HTMLDDA"),
        ]:
            self.assertIn(before, "\n".join(self.rule.steps))
            changed = tuple(line.replace(before, after) for line in self.rule.steps)
            with self.subTest(change=after), self.assertRaisesRegex(ValueError, message):
                emit(replace(self.rule, steps=changed))

    def test_structured_numeric_call_keeps_both_markers(self):
        x = {"ReferenceExpression": {"ref": {"Variable": {"name": "x", "nt": None}}}}
        call = invoke("IsLooselyEqual", marked(False, invoke("ToNumber", x)), x)
        self.assertEqual(loose_tree.condition({"PredicateCondition": {"expr": x, "negation": True,
                                                                       "op": {"Finite": {}}}}), "_x_ is not finite")
        for flag, marker in [(False, "!"), (True, "?")]:
            step = {"ReturnStep": {"expr": marked(flag, call)}}
            block = {"StepBlock": {"steps": [{"SubStep": {"directive": None, "step": step}}]}}
            self.assertEqual(reference_steps({"BlockStep": {"block": block}}),
                             (f"1. Return {marker} IsLooselyEqual(! ToNumber(_x_), _x_).",))

    def test_operand_order_and_negation_are_checked(self):
        for name in ("==", "!="):
            rule = next(a for a in self.rules if a.name == name)
            with self.assertRaisesRegex(ValueError, "unexpected step"):
                emit(replace(rule, steps=tuple(s.replace("_rVal_, _lVal_", "_lVal_, _rVal_") for s in rule.steps)))
        with self.assertRaisesRegex(ValueError, "expected negation"):
            emit(replace(rule, steps=(*rule.steps[:5], rule.steps[5].replace("*false*", "*true*"), rule.steps[6])))


class Dependencies(unittest.TestCase):
    def test_structured_reverse_iteration_is_rejected(self):
        loop = {"ForEachStep": {"ty": "a Private Element", "forward": False}}
        block = {"BlockStep": {"block": {"StepBlock": {"steps": [{"SubStep": {"directive": None, "step": loop}}]}}}}
        with self.assertRaisesRegex(ValueError, "forward iteration"):
            reference_steps(block)

    def test_reference_nodes_preserve_the_target_name_and_marker(self):
        field = {"Access": {"base": {"Variable": {"name": "V", "nt": None}}, "name": "ReferencedName",
                            "kind": {"Field": {}}, "form": {"Dot": {}}}}
        call = invoke("ToPropertyKey", {"ReferenceExpression": {"ref": field}})
        assignment = {"SetStep": {"ref": field, "expr": marked(True, call)}}
        sub = {"SubStep": {"step": assignment, "directive": None}}
        body = {"BlockStep": {"block": {"StepBlock": {"steps": [sub]}}}}
        self.assertEqual(reference_steps(body),
                         ("1. Set _V_.[[ReferencedName]] to ? ToPropertyKey(_V_.[[ReferencedName]]).",))
        assignment["SetStep"]["expr"] = marked(False, call)
        with self.assertRaisesRegex(ValueError, "expected"):
            reference_steps(body)

    def test_structured_receiver_lookup_and_assertion(self):
        obj = {"Variable": {"name": "O", "nt": None}}
        key = {"Variable": {"name": "P", "nt": None}}
        field = {"Access": {"base": obj, "name": "GetOwnProperty", "kind": {"Field": {}}, "form": {"Dot": {}}}}
        method = {"access": field, "args": [{"ReferenceExpression": {"ref": key}}],
                  "tag": {"AfterCall": {"c": "effects"}}}
        read = {"InvokeMethodExpression": method}
        step = {"LetStep": {"variable": {"Variable": {"name": "desc", "nt": None}}, "expr": marked(True, read)}}
        expected = 'Let _desc_ be ? <emu-meta effects="user-code">_O_.[[GetOwnProperty]](_P_)</emu-meta>'
        self.assertEqual(object_steps("OrdinaryGet", step), ((Step(1, expected),), []))
        method["tag"] = {"None": {}}
        with self.assertRaisesRegex(ValueError, "effect tag"):
            object_steps("OrdinaryGet", step)
        prose = {"YetExpression": {"str": "_Receiver_ does not currently have a property _P_", "block": None}}
        step = {"AssertStep": {"cond": {"ExpressionCondition": {"expr": prose}}}}
        self.assertEqual(len(object_steps("OrdinarySetWithOwnDescriptor", step)[1]), 1)
        prose["YetExpression"]["str"] = "_Receiver_ is extensible"
        with self.assertRaisesRegex(ValueError, "unreviewed"):
            object_steps("OrdinarySetWithOwnDescriptor", step)

    def test_removal_prose_requires_the_exact_key_object_and_context(self):
        text = "Remove the own property with name _P_ from _O_."
        prose = {"str": text, "block": None}
        step = {"YetStep": {"expr": {"YetExpression": prose}}}
        self.assertEqual(object_steps("OrdinaryDelete", step)[0], (Step(1, text[:-1]),))
        with self.assertRaisesRegex(ValueError, "unsupported"):
            object_steps("OrdinaryGet", step)
        for other in ("_P_", "_O_", "own "):
            prose["str"] = text.replace(other, "")
            with self.assertRaisesRegex(ValueError, "unreviewed removal"):
                object_steps("OrdinaryDelete", step)
        prose.update(str=text, block={})
        with self.assertRaisesRegex(ValueError, "unreviewed removal"):
            object_steps("OrdinaryDelete", step)

    def test_assignment_calls_and_guard_come_from_the_structured_body(self):
        rule = next(a for a in read_algorithms(SNAPSHOT) if a.name == "||=")
        var = {"ReferenceExpression": {"ref": {"Variable": {"name": "old", "nt": None}}}}
        pred = {"left": [invoke("ToBoolean", var)], "right": [{"FalseLiteral": {}}], "negation": False}
        node = {"IsAreCondition": pred}
        self.assertEqual(assignment_guard(node, "old"), ("! host.to_boolean(read.value)", True))
        with self.assertRaises(ValueError):
            assignment_guard(node, "other")
        pred.update(left=[var], right=[{"UndefinedLiteral": {}}, {"NullLiteral": {}}], negation=True)
        self.assertEqual(assignment_guard(node, "old"), ("! (read.value == Undefined || read.value == Null)", False))
        write = invoke("PutValue", var, var)
        audit(rule, scan(marked(True, write)), {})
        for bad in [write, marked(False, write), marked(True, invoke("PutValue", var))]:
            with self.assertRaises(ValueError):
                audit(rule, scan(bad), {})
        read_only = next(a for a in read_algorithms(SNAPSHOT) if a.name == "||")
        with self.assertRaises(ValueError):
            audit(read_only, scan(marked(True, write)), {})

    def test_structured_evaluation_uses_the_grammar_target_and_the_exact_read(self):
        rule = next(a for a in read_algorithms(SNAPSHOT) if a.name == "void")
        grammar = """UnaryExpression[Yield, Await] :
  `!` UnaryExpression[?Yield, ?Await]
  `void` UnaryExpression[?Yield, ?Await]
"""
        target = {"lhsName": "UnaryExpression", "idx": 1, "subIdx": 0}
        op = {"methodName": "Evaluation", "isStatic": False, "withParams": [], "retTy": "unknown",
              "target": {"Target": target}}
        nt = {"name": "UnaryExpression", "flags": [], "ordinal": None}
        call = {"name": "Evaluation", "args": [], "base": {"NonterminalLiteral": nt},
                "prefix": None, "tag": {"None": {}}}
        ref = {"Variable": {"name": "result", "nt": None}}
        read = {"Variable": {"name": "result", "nt": None}}
        get = marked(True, invoke("GetValue", {"ReferenceExpression": {"ref": read}}))
        steps = [
            {"LetStep": {"variable": ref, "expr": marked(True, {"InvokeSyntaxDirectedOperationExpression": call})}},
            {"PerformStep": {"expr": get}},
            {"ReturnStep": {"expr": {"UndefinedLiteral": {}}}},
        ]
        block = {"StepBlock": {"steps": [{"SubStep": {"directive": None, "step": s}} for s in steps]}}
        parsed = {"head": {"SyntaxDirectedOperationHead": op}, "body": {"BlockStep": {"block": block}}}
        self.assertIn("Take(p0, λ _ => Yield(Undefined))", witness(rule, parsed, grammar))
        for obj, key, change, error in [
            (target, "idx", 0, "unexpected production"),
            (target, "idx", -1, "invalid alternative"),
            (target, "subIdx", 1, "unexpected optional symbols"),
            (op, "isStatic", True, "unexpected Evaluation header"),
            (read["Variable"], "name", "other", "preceding reference"),
            (get["ReturnIfAbruptExpression"], "check", False, r"expected \?"),
        ]:
            with self.subTest(change=key):
                previous, obj[key] = obj[key], change
                with self.assertRaisesRegex(ValueError, error):
                    witness(rule, parsed, grammar)
                obj[key] = previous

    def test_the_structured_reader_preserves_both_zeros(self):
        for x, sign in [(-0.0, "-"), (0.0, "+")]:
            self.assertEqual(term({"NumberLiteral": {"double": x}}), f"*{sign}0*<sub>𝔽</sub>")
        with self.assertRaisesRegex(ValueError, "unexpected Number"):
            term({"NumberLiteral": {"double": 1.0}})

    def test_an_unparsed_condition_needs_an_exact_interpretation_in_its_operation(self):
        test = "_x_ and _y_ have the same length and the same code units in the same positions"
        raw = {"str": f"If {test}, return *true*.", "block": None}
        node = {"YetStep": {"expr": {"YetExpression": raw}}}
        steps, reviewed = value_steps("SameValueNonNumber", node)
        self.assertEqual(steps, (Step(1, test, (Step(1, "Return *true*"),)),))
        self.assertEqual(reviewed, ["UTF-16 sequence equality"])
        with self.assertRaisesRegex(ValueError, "unreviewed prose"):
            value_steps("ToBoolean", node)
        raw["str"] = raw["str"].replace("code units", "code points")
        with self.assertRaisesRegex(ValueError, "unreviewed prose"):
            value_steps("SameValueNonNumber", node)

    def test_arity_and_markers_belong_to_their_immediate_calls(self):
        rule = next(a for a in read_algorithms(SNAPSHOT) if a.name == "!")
        arities = {"ToBoolean": 1}
        read = invoke("GetValue", {})
        body = invoke("ToBoolean", marked(True, read))
        calls = scan(body)
        self.assertEqual(calls.named, [Call("ToBoolean", 1, ""), Call("GetValue", 1, "?")])
        audit(rule, calls, arities)
        for bad in [read, marked(False, read), marked(True, invoke("GetValue")),
                    marked(True, body), invoke("ToBoolean", {}, {}), invoke("ToNumber", {}),
                    {"InvokeMethodExpression": {}}, {"YetOther": {}}]:
            with self.subTest(node=bad), self.assertRaises(ValueError):
                audit(rule, scan(bad), arities)

    def test_planner_can_start_at_builtins_without_resolving_abstract_calls_to_them(self):
        def base(name):
            return {"Base": {"name": name}}

        def names(path):
            return entry_names({"BuiltinHead": {"path": path}})

        constructor = names(base("Set"))
        self.assertEqual(constructor, ("Set", "INTRINSICS.Set"))
        symbol = {"SymbolAccess": {"base": base("Array"), "symbol": "species"}}
        self.assertEqual(names({"Getter": {"base": symbol}})[0], "get Array[Symbol.species]")
        receiver = {"Param": {"ty": "an Ordinary Object"}}
        head = {"InternalMethodHead": {"receiver": receiver, "methodName": "OwnPropertyKeys"}}
        self.assertEqual(entry_names(head), ("OrdinaryObject.[[OwnPropertyKeys]]",))
        access = {"Access": {"kind": {"Field": {}}, "name": "Set"}}
        method = marked(True, {"InvokeMethodExpression": {"access": access, "args": []}})
        entries = {k: invoke("Set") for k in constructor}
        entries["Missing"] = invoke("Wrong")
        operations = {"Set": [method, invoke("Missing")]}
        report = plan("INTRINSICS.Set", operations, {}, entries=entries)
        for note in ("INTRINSICS.Set → Set", "Set → Missing", "dispatch 1 × ?[[Set]]", "Missing: no named body"):
            self.assertIn(note, report)
        self.assertNotIn("Wrong", report)
        report = plan("Set", operations, {}, entries=entries)
        self.assertIn("dispatch 1 × ?[[Set]]", report)
        self.assertNotIn("INTRINSICS.Set", report)

    def test_recursive_plan_stops_at_implemented_operations_and_reports_open_calls(self):
        operations = {
            "A": [invoke("Ready"), marked(False, invoke("B", marked(True, invoke("A"))))],
            "B": {"YetStep": {"expr": {"YetExpression": {
                "str": "An unparsed guard", "block": [{"InvokeMethodExpression": {}}, invoke("Missing")],
            }}}},
            "Ready": invoke("NotNeeded"),
        }
        report = plan("A", operations, {"Ready"})
        self.assertEqual(report.count("  A →"), 1)
        for text in ["3 names", "!B", "?A", "1 × !", "1 unparsed", "InvokeMethodExpression",
                     "Missing: no named body", "Already modeled: Ready"]:
            self.assertIn(text, report)
        self.assertNotIn("NotNeeded", report)
        with self.assertRaisesRegex(ValueError, "no abstract operation"):
            plan("Missing", operations, {})

    def test_numeric_signature_and_calls_preserve_the_receiver_type(self):
        args = [{"Param": {"name": n, "ty": "a Number", "kind": {"Normal": {}}}} for n in "xy"]
        head = {"NumericMethodHead": {"baseTy": "a Number", "name": "equal", "params": args,
                                      "retTy": "a Boolean"}}
        self.assertEqual(signature(head), "Number::equal ( _x_: a Number, _y_: a Number, ): a Boolean")
        call = {"InvokeNumericMethodExpression": {"base": "Number", "name": "equal", "args": [{}, {}]}}
        self.assertEqual(scan(call).named, [Call("Number::equal", 2, "")])
        args[1]["Param"]["kind"] = {"Optional": {}}
        with self.assertRaisesRegex(ValueError, "parameter kind"):
            signature(head)


class SharedAllocationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.texts = [shared_allocation.snapshot(p) for p in shared_allocation.PINS]
        cls.early, cls.release, cls.draft = cls.texts
        cls.catalog = shared_allocation.interfaces()

    def read(self, text, proposal=False):
        return shared_allocation.read(text, proposal=proposal, catalog=self.catalog)

    def test_publication_and_unmerged_event_are_separate(self):
        for path, result in shared_allocation.checked(self.texts, self.catalog).items():
            self.assertEqual(result.encode(), path.read_bytes())
        for text in self.texts:
            block, invalid = self.read(text)
            self.assertIsNone(invalid.event)
            with self.assertRaisesRegex(ValueError, "bare Shared Data Block"):
                shared_allocation.emit_allocation(invalid)
            alternative = LENGTH.compare(text)
            self.assertTrue(shared_allocation.review(text, full=True, catalog=self.catalog))
            self.assertEqual(self.read(alternative, True)[0], block)
            with self.assertRaises(ValueError):
                self.read(alternative)
            with self.assertRaises(ValueError):
                self.read(text, True)
            with self.assertRaises(ValueError):
                LENGTH.compare(text + text)
        self.assertFalse(shared_allocation.review(SNAPSHOT))
        with self.assertRaises(ValueError):
            shared_allocation.review(SNAPSHOT, full=True, catalog=self.catalog)

    def test_no_other_diagnostics_waived(self):
        name = "SetValueInBuffer"
        contract = self.catalog[name]
        for index, ty in ((0, "SharedBlock"), (0, "Object"), (1, "String"), (3, "Number"), (4, "BigInt"),
                          (5, "Unordered")):
            with self.subTest(position=index, expected=ty):
                inputs = list(contract.inputs)
                inputs[index] = ty
                wrong = self.catalog | {name: replace(contract, inputs=tuple(inputs))}
                with self.assertRaises(ValueError):
                    shared_allocation.read(self.release, catalog=wrong)
        abrupt = self.catalog | {name: replace(contract, completion=True)}
        with self.assertRaisesRegex(ValueError, "completion marker"):
            shared_allocation.read(self.release, catalog=abrupt)
        types = self.catalog["NumericToRawBytes"]
        wrong = self.catalog | {"NumericToRawBytes": replace(types, inputs=(*types.inputs[:2], "String"))}
        with self.assertRaisesRegex(ValueError, "LittleEndian"):
            shared_allocation.read(LENGTH.compare(self.release), proposal=True, catalog=wrong)

    def test_bound_names_order_sites_and_shapes(self):
        renamed = self.release.replace("_byteLengthBlock_", "_len_").replace("_byteLength_", "_n_")
        self.assertEqual(self.read(renamed), self.read(self.draft))
        for old, bad in (
            ("_eventsRecord_.[[EventList]]", "_execution_.[[EventList]]"),
            ("[[Block]]: _db_", "[[Block]]: _size_"),
            ("_size_ bytes", "_zero_ bytes"),
            ("_i_ of _db_", "_db_ of _db_"),
            ("_byteLength_ > _maxByteLength_", "_byteLength_ ≥ _maxByteLength_"),
            ("_maxByteLength_ is not ~empty~", "_maxByteLength_ is ~empty~"),
            ("? CreateSharedByteDataBlock(8)", "! CreateSharedByteDataBlock(8)"),
            ("CreateSharedByteDataBlock(8)", "CreateSharedByteDataBlock(4)"),
            ("_allocLength_ be _maxByteLength_", "_allocLength_ be _byteLength_"),
            ("[[ArrayBufferByteLengthData]] and", "[[ArrayBufferByteLength]] and"),
            ("SetValueInBuffer(_byteLengthBlock_", "SetValueInBuffer(_obj_"),
            ("_obj_.[[ArrayBufferData]] to _block_", "_obj_.[[ArrayBufferData]] to _obj_"),
        ):
            with self.subTest(old=old):
                self.assertIn(old, self.release)
                with self.assertRaises(ValueError):
                    self.read(self.release.replace(old, bad, 1))
        for old, bad in (
            ("[[LittleEndian]]", "[[BigEndian]]"), ("[[ElementSize]]: 8", "[[ElementSize]]: 1"),
            ("[[Payload]]: _rawBytes_", "[[Payload]]: _zero_"), ("ℤ(_byteLength_)", "ℤ(_maxByteLength_)"),
        ):
            with self.subTest(old=old):
                text = LENGTH.compare(self.release)
                self.assertIn(old, text)
                with self.assertRaises(ValueError):
                    self.read(text.replace(old, bad), True)

    def test_record_fields_survive_translation(self):
        text = self.release.replace("« 0 »", "« 1 »", 1)
        wrong, _ = self.read(text)
        self.assertIn("order.index(j), 1), [1]", shared_allocation.emit_block(wrong))
        with self.assertRaisesRegex(ValueError, "shared allocation changed"):
            shared_allocation.review(text, catalog=self.catalog)
        _, plan = self.read(LENGTH.compare(self.release).replace("~seq-cst~", "~unordered~"), True)
        self.assertIn("OrderUnordered, true, block, 0, 8", shared_allocation.emit_allocation(plan))


class IdentifierHistoryTests(unittest.TestCase):
    def test_id_rules_are_generated_from_six_editions(self):
        e = identifier_editions
        files = e.files()
        self.assertEqual(len(files), 7)
        for path, code in files.items():
            self.assertEqual(path.read_text(), code)
        for path in e.PINS:
            old = path in e.EARLIER
            initial, part = e.rules(files[path], old)
            self.assertEqual(initial.extras, (36, 95))
            self.assertEqual(part.extras, (36, 8204, 8205) if old else (36,))

    def test_old_named_controls_and_early_errors_are_not_interchangeable(self):
        e = identifier_editions
        path = DIRECTORY / "identifier-2024.html"
        text = e.snapshot(path)
        for old, new in (("U+200C", "U+200D"), ("&lt;ZWNJ&gt;", "&lt;ZWJ&gt;"),
                         ("is not some Unicode", "is some Unicode"),
                         ("matched by the |IdentifierStartChar|", "matched by the |IdentifierPartChar|"),
                         ("|IdentifierPart|", "|WhiteSpace|")):
            self.assertIn(old, text)
            with self.assertRaises(ValueError, msg=old):
                e.rules(text.replace(old, new, 1), True)
        with self.assertRaises(ValueError):
            e.snapshot(path, text.encode())
        snapshots = {p: e.snapshot(p) for p in e.PINS}
        snapshots[path] = text.replace("U+200C", "U+200B")
        with self.assertRaisesRegex(ValueError, "within an edition group"):
            e.render(snapshots)

    def test_all_four_membership_vectors_and_their_trees(self):
        u = unicode_updates
        rows = u.intervals(u.SOURCE.read_text())
        self.assertEqual([len(column) for column in rows.values()], [4, 40, 34])
        values = u.reconstruct(rows)
        self.assertEqual([values[v].count(3) for v in u.RELEASES], [136345, 136967, 141269, 145916])
        self.assertEqual([values[v][0x200c] for v in u.RELEASES], [0, 2, 2, 2])
        for i, v in enumerate(u.CHANGES):
            previous = list(u.RELEASES)[i]
            self.assertEqual(list(u.added(values[previous], values[v])), rows[v])
        self.assertEqual(u.generate(rows), u.OUTPUT.read_text())

    def test_reject_lost_membership_promotion_or_changed_edition(self):
        u = unicode_updates
        for a, b in ((2, 3), (2, 0), (3, 2), (0, 1)):
            with self.assertRaises(ValueError):
                list(u.added(bytes([a]), bytes([b])))
        text = u.SOURCE.read_text()
        for old, new in (("15.1.0 200C..200D", "15.1.0 200C..200C"),
                         ("16.0.0 1C89", "17.0.0 1C89"),
                         ("30FB..30FB ID_Continue", "30FB..30FB ID_Start ID_Continue"),
                         ("FF65..FF65", "FF65..FF64")):
            self.assertIn(old, text)
            with self.assertRaises(ValueError, msg=old):
                u.reconstruct(u.intervals(text.replace(old, new, 1)))
        with self.assertRaises(ValueError):
            u.original("15.0.0", text.encode())

    def test_joiners_distinguish_grammars_only_before_unicode_15_1(self):
        u = unicode_updates
        vectors = u.reconstruct(u.intervals(u.SOURCE.read_text()))
        combinations = u.profiles(vectors)
        self.assertEqual(len(combinations), 5)
        capture = Path(__file__).with_name("identifier-observations.txt")
        data = sweep_observations.read(capture.read_text())
        matches = [combinations[col] for col in sweep_observations.profiles(data)]
        self.assertEqual([list(match) for match in matches], [["16.0.0"], ["17.0.0"], ["15.0.0"]])
        self.assertEqual(matches[2]["15.0.0"], ["2022", "2023", "2024"])
        self.assertEqual(len(matches[1]["17.0.0"]), 6)
        old, new = [u.predictions(vectors["15.0.0"], identifier_editions.rules(
            (DIRECTORY / f"identifier-{year}.html").read_text(), year < 2025)) for year in (2024, 2025)]
        self.assertEqual([i for i, (x, y) in enumerate(zip(old, new, strict=True)) if x != y], [0x200c, 0x200d])


class SweepTests(unittest.TestCase):
    def test_block_boundaries_and_full_captures(self):
        o = sweep_observations
        block = o.Block(17, 21)
        self.assertEqual(o.decode(block, [[17, 3], [18, 10]]), bytearray([3, 10, 10, 10]))
        for bad in ([], [[17]], [[18, 0]], [[17, 16]], [[17, False]], [[17, 0], [21, 10]],
                    [[17, 0], [18, 0]], [[17, 3], [17, 5]], [[17, -1]], [[17.0, 0]]):
            with self.assertRaises(ValueError, msg=str(bad)):
                o.decode(block, bad)
        with self.assertRaises(ValueError):
            o.expand({"missing": [[[17, 3]]]})
        a = bytes(o.TOP)
        b = a[:-1] + bytes([15])
        samples = {"a": a, "b": b, "c": a}
        capture = o.encode(samples)
        self.assertEqual(o.read(capture), samples)
        self.assertEqual(len(o.profiles(samples)), 2)
        for old, new in ((o.FORMAT, "unknown"), ("000000 00", "000001 00"), ("10FFFF 0F", "10FFFF FF0"),
                         ("10FFFF 0F", "10FFFF 00"), ("110000 -", ""), ('"b"', '"a"')):
            self.assertIn(old, capture)
            with self.assertRaises(ValueError, msg=old):
                o.read(capture.replace(old, new))

    def test_recorded_identifier_results_are_complete(self):
        import hashlib
        p = sweep_probes
        data = Path(__file__).with_name("identifier-observations.txt").read_bytes()
        self.assertEqual(hashlib.sha256(data).hexdigest(), "7df80d47de592b418ee3a0af7a11e3281bb2e6cece22756206f4254312778966")
        samples = sweep_observations.read(data.decode())
        self.assertEqual(len(samples), 7)
        profiles = sweep_observations.profiles(samples)
        self.assertEqual(list(map(len, profiles.values())), [1, 5, 1])
        spans = unicode_id.runs(unicode_id.pinned())
        runs = list(sweep_proofs.partition(spans, profiles))
        p.audit(spans, runs, profiles)
        self.assertEqual(len(runs), 1915)
        for i, n in enumerate((4699, 0, 9758)):
            bad = list(p.differences(runs, i))
            self.assertEqual(sum(r.hi - r.lo for r in bad), n)
        self.assertEqual([column[0x200d] for column in profiles], [10, 10, 2])

    def test_timeout_subdivision_rejoins_a_run(self):
        from unittest.mock import patch
        o = sweep_observations

        def query(engine, prefix, blocks, decode):
            piece, = blocks
            if piece.hi - piece.lo > 512:
                raise subprocess.TimeoutExpired("test", 1)
            return [decode([[piece.lo, 3]])]

        with patch.object(shell_probes, "observe", query):
            self.assertEqual(o.shell("test", "sweep", [o.Block(0, 1024)], tuple), [([0, 3],)])

    def test_profile_changes_inside_a_gap_and_at_both_limits(self):
        p, g = sweep_probes, sweep_proofs
        spans = unicode_id.runs(unicode_id.pinned())
        expected = p.model(spans)
        self.assertEqual([expected[n] for n in (0, 36, 95, 0x200c, 0xd800, 0x10ffff)], [0, 3, 11, 10, 0, 0])
        self.assertEqual([sum(bool(x & (1 << i)) for x in expected) for i in range(4)],
                         [145918, 149241, 145916, 149240])
        column = bytearray(expected)
        for n in (0, 0x200c, 0x200d, 0xd800, 0xd801, 0x10ffff):
            column[n] ^= 8
        groups = sweep_observations.profiles({"a": expected, "b": bytes(column)})
        rows = list(g.partition(spans, groups))
        p.audit(spans, rows, groups)
        self.assertEqual(list(p.differences(rows, 0)), [])
        self.assertEqual([(r.lo, r.hi, r.changes[0]) for r in p.differences(rows, 1)],
                         [(0, 1, 8), (0x200c, 0x200e, 8), (0xd800, 0xd802, 8), (0x10ffff, 0x110000, 8)])
        for bad in (rows[1:], rows[:-1], [rows[0], *rows]):
            with self.assertRaises(ValueError):
                p.audit(spans, bad, groups)
        with self.assertRaises(ValueError):
            p.audit(spans, rows, tuple(groups)[::-1])

    def test_survey_cannot_change_a_boundary_special_case_or_answer(self):
        p, g = sweep_probes, sweep_proofs
        spans = unicode_id.runs(unicode_id.pinned())
        input_column = p.model(spans)
        runs = list(g.partition(spans, [input_column]))
        original = g.equations(spans, runs)
        with TemporaryDirectory(dir=TARGET) as tmp:
            path = Path(tmp) / "survey.hthr"
            path.write_text(original)
            result = probe_results.check(path)
            self.assertEqual(result.returncode, 0, result.stdout)
            for old, new in (("join(0x24,", "join(0x23,"),
                             ("true, false, answer_1", "false, false, answer_1"),
                             ("⟨bits_3, [bits_3], [bits_0]", "⟨bits_3, [bits_3], [bits_3]"),
                             ("⟨0xd800, 0xe000, false, false⟩", "⟨0xd800, 0xe000, false, true⟩")):
                self.assertIn(old, original)
                path.write_text(original.replace(old, new, 1))
                result = probe_results.check(path)
                self.assertNotEqual(result.returncode, 0, old)
                self.assertIn("survey.hthr:", result.stdout)


class IdentifierTests(unittest.TestCase):
    def test_roles_are_isolated_from_other_parses(self):
        g = identifier_cases
        a, b = g.cases(), g.cases(True)
        self.assertEqual((len(a), sum(not c.use for c in a), len(b)), (2176, 208, 858))
        self.assertEqual(len({c.input() for c in a + b}), len(a + b))
        self.assertTrue(all(c.use.module and c.use.strict for c in b))
        self.assertEqual({c.use.asynchronous for c in b if not c.use.nested}, {True})
        with self.assertRaises(ValueError):
            g.Use("Reference", True, False, False, False, module=True)
        with self.assertRaises(ValueError):
            g.Use("Binding", False, True, False, True, module=True)
        data = {c.input(): c.proposed() for c in a + b}
        self.assertEqual(data["key", "true"], ("key", (116, 114, 117, 101)))
        self.assertEqual(data["function", "({ true });"], ("syntax",))
        self.assertEqual(data["function", '"use strict"; ({ eval });'], ("compiled",))
        self.assertEqual(data["function", '"use strict"; var eval;'], ("syntax",))
        self.assertEqual(data["nested", r'function f() { "use strict"; var ev\u{61}l; }'], ("syntax",))
        self.assertEqual(data["module", r"function f() { var ev\u{61}l; }"], ("syntax",))
        self.assertEqual(data["function", '"use strict"; await: ;'], ("compiled",))
        self.assertEqual(data["async function", "await: ;"], ("syntax",))
        self.assertEqual(data["module", "function f() { await: ; }"], ("syntax",))
        self.assertEqual(data["module", "if (false) { await: ; }"], ("syntax",))
        self.assertEqual(data["function", r"var yi\u{65}ld;"], ("compiled",))
        self.assertEqual(data["function*", r"var yi\u{65}ld;"], ("syntax",))
        self.assertEqual(data["key", r"\u{10400}"], ("key", (0xd801, 0xdc00)))
        self.assertEqual(data["key", r"\uD801\uDC00"], ("syntax",))
        self.assertNotEqual(data["key", "\xe9"], data["key", "e\u0301"])
        for word in g.KEYWORDS:
            for role, strict, nested in product(g.ROLES, (False, True), (False, True)):
                site = g.Use(role, strict, False, False, nested)
                self.assertEqual(data[site.source(word)], data[site.source(g.escape(word))])

    def test_identifier_observation_format_and_module_sentinel(self):
        p = identifier_probes
        key, use, *_ = p.cases()
        self.assertEqual(p.decode(key, ["key", [0, 65535]]), ("key", (0, 65535)))
        self.assertEqual(p.decode(use, ["compiled"]), ("compiled",))
        for row in (["key", []], ["key", [True]], ["key", [0x10000]], ["key", [-1]],
                    ["key", [0] * 10], ["syntax", True], "compiled", ["compiled"]):
            with self.assertRaises(ValueError):
                p.decode(key, row)
        with self.assertRaises(ValueError):
            p.decode(use, ["key", [100]])
        with self.assertRaises(ValueError):
            p.observe_modules("node", p.MODULE.prefix, [use], lambda r: r)
        folders = shell_tests.GROUPS["identifiers"]
        self.assertEqual(len(folders), 4)
        self.assertTrue(set(folders) <= shell_tests.PINS.keys() & shell_tests.LABELS.keys())
        module = "flags: [module]\nnegative:\n  phase: parse\n  type: SyntaxError\n$DONOTEVALUATE();\nvar await;"
        self.assertTrue(shell_tests.module_negative(module))
        with self.assertRaisesRegex(ValueError, "sentinel"):
            shell_tests.module_negative(module.replace("$DONOTEVALUATE();", ""))
        with self.assertRaisesRegex(ValueError, "as a script"):
            shell_tests.test_source(module, True)

    def test_identifier_proofs_reject_changes_to_the_spelling_context_and_units(self):
        p = identifier_probes
        data = {c.input(): c for c in p.cases() + p.cases(True)}
        sample = [data[k] for k in (("key", r"\uD801\uDC00"), ("key", r"\u{10400}"), ("key", "a\u200d"),
                                    ("module", "function f() { await: ; }"),
                                    ("function", r'"use strict"; var ev\u{61}l;'))]
        rows = [(c, p.result(c.proposed())) for c in sample]
        with TemporaryDirectory(dir=TARGET) as tmp:
            path = Path(tmp) / "names.hthr"
            probe_results.equations(p.PROBE, path, rows, [(sample[-1], "Compiled")])
            result = probe_results.check(path)
            self.assertEqual(result.returncode, 0, result.stdout)
            original = path.read_text()
            for old, new in ((r'input("\\u{10400}")', r'input("\\u{10401}")'),
                             ("0xd801, 0xdc00, by omega", "0xd800, 0xdc00, by omega"),
                             ("in_module(false, false)", "script(ClassCode, false, false)"),
                             (r'"\"use strict\""', r'"\"be strict\""'),
                             ("Key([55297, 56320])", "Key([55297, 56321])")):
                self.assertIn(old, original)
                path.write_text(original.replace(old, new))
                result = probe_results.check(path)
                self.assertNotEqual(result.returncode, 0, old)
                self.assertIn("names.hthr:", result.stdout)


class ConflictProbeTests(unittest.TestCase):
    def test_policy_predictions_keep_all_parsing_goals_and_orders(self):
        p = conflict_cases
        bodies, modules = p.cases(), p.cases(True)
        self.assertEqual((len(bodies), len(modules)), (1140, 258))
        self.assertEqual([sum(c.proposed(k) for c in bodies) for k in p.POLICIES], [491, 499, 475])
        self.assertEqual([sum(c.proposed(k) for c in modules) for k in p.POLICIES], [117, 117, 117])
        data = {c.input(): tuple(c.proposed(k) for k in p.POLICIES) for c in bodies + modules}
        self.assertEqual(len(data), len(bodies) + len(modules))
        self.assertEqual({goal for goal, _ in data}, {"function", "async function", "module"})
        self.assertEqual(sum(g == "async function" for g, _ in data), 24)
        self.assertEqual(sum(v[0] != v[1] for v in data.values()), 8)
        self.assertEqual(sum(v[1] != v[2] for v in data.values()), 24)
        fn = "function x ( ) { }"
        self.assertEqual(data["function", f"{{ {fn} {fn} }}"], (False, True, True))
        self.assertEqual(data["function", f'"use strict" ; {{ {fn} {fn} }}'], (False,) * 3)
        self.assertEqual(data["function", r'try { } catch ( x ) { var \u0078 ; }'], (False, True, True))
        self.assertEqual(data["function", r'try { } catch ( [ x ] ) { var \u0078 ; }'], (False,) * 3)
        self.assertEqual(data["function", r'function f ( [ x ] , \u{078} , ) { var x ; }'], (True, True, False))
        self.assertEqual(data["function", r'function f ( [ x ] , \u{078} , ) { let \u0078 ; }'], (False,) * 3)
        for k, a, b in product(("function", "function *", "async function", "async function *"), p.SPELLINGS, p.SPELLINGS):
            fun, var = k + " " + a + " ( ) { }", "var " + b + " ;"
            expected = (a == "y") != (b == "y")
            for first, second in ((fun, var), (var, fun)):
                self.assertEqual(data["module", first + " " + second], (expected,) * 3)

    def test_scope_inputs_are_typed_and_observations_complete(self):
        p = conflict_probes
        with self.assertRaises(ValueError):
            conflict_cases.make("NonemptyBlock", conflict_cases.name("x"))
        with self.assertRaises(ValueError):
            conflict_cases.Fragment("StatementList", (";",))
        with self.assertRaises(ValueError):
            conflict_cases.Fragment("Expression", ())
        with self.assertRaises(ValueError):
            conflict_cases.Fragment("Expression", ("",))
        with self.assertRaises(ValueError):
            conflict_cases.make("Id", "x")
        with self.assertRaises(ValueError):
            conflict_cases.Case("each", (), conflict_cases.OK, mode="other")
        with self.assertRaises(ValueError):
            conflict_cases.Case("function", (), conflict_cases.OK, mode="Bare", flavor="Generator")
        a, b = p.cases()[:2]
        with self.assertRaises(ValueError):
            replace(a, category="unknown")
        with self.assertRaises(ValueError):
            a.proposed("auto")
        with self.assertRaises(ValueError):
            list(p.prelude([p.Reading(1, a, "web"), p.Reading(1, b, "core")]))
        for rows in ({}, {"engine": []}, {"engine": [["syntax"]]}, {"engine": [["bad"]]}):
            with self.assertRaises(ValueError):
                p.check(p.cases(True), rows, False, module=True)
        with self.assertRaises(ValueError):
            p.observe_modules("node", p.MODULE.prefix, [a], p.decode)

    def test_scope_test262_switches_keep_the_requested_mode(self):
        p = shell_tests
        folders = p.GROUPS["scope"]
        self.assertEqual(len(folders), 10)
        self.assertTrue(set(folders) <= p.LABELS.keys() & p.PINS.keys())
        self.assertEqual(p.modes("flags: [generated, onlyStrict]"), [True])
        self.assertEqual(p.modes("flags: [generated, noStrict]"), [False])
        with self.assertRaises(ValueError):
            p.modes("flags: [generated, noStrict, onlyStrict]")

    def test_scope_certificates_bind_the_goal_spelling_tree_policy_and_claim(self):
        p = conflict_probes
        data = {c.input(): c for c in p.cases() + p.cases(True)}
        rows = [
            data["function", "{ function x ( ) { } function x ( ) { } }"],
            data["function", r"try { } catch ( [ x ] ) { let \u0078 ; }"],
            data["function", r"function f ( [ x ] , \u{078} , ) { var x ; }"],
            data["async function", r"for await ( let [ x ] of [ ] ) { var \u{078} ; }"],
            data["module", "function x ( ) { } var x ;"],
        ]
        expected = p.predictions(rows)
        with TemporaryDirectory(dir=TARGET) as tmp:
            path = Path(tmp) / "scope.hthr"
            probe_results.equations(p.PROBE, path, [(r, p.bit(y)) for r, y in expected.items()],
                                    [(p.Reading(5, rows[4], "web"), "true")])
            result = probe_results.check(path)
            self.assertEqual(result.returncode, 0, result.stdout)
            original = path.read_text()
            self.assertEqual(original.count("theorem input_"), len(rows))
            self.assertEqual(original.count("theorem observation_"), 3 * len(rows))
            for before, after in (
                ('("async function", "for await', '("function", "for await'),
                (r'let \\u0078 ;', r'let x ;'),
                ('checked("x",', 'checked("y",'),
                ("block(false,", "block(true,"),
                ("sample_3.accept(amended)", "sample_3.accept(web)"),
                ("sample_5.accept(web) ≠\n        true", "sample_5.accept(web) ≠\n        false"),
            ):
                self.assertIn(before, original)
                path.write_text(original.replace(before, after))
                result = probe_results.check(path)
                self.assertNotEqual(result.returncode, 0, before)
                self.assertIn("scope.hthr:", result.stdout)


class LexicalTests(unittest.TestCase):
    def test_lexical_declaration_inputs_share_the_binding_grammar(self):
        p = lexical_cases
        a, b = p.cases(), p.cases(True)
        self.assertEqual(len(p.TREES), len(list(p.lists())))
        self.assertEqual((len(p.TREES), len(a), len(b)), (279, 1956, 798))
        self.assertEqual((sum(c.proposed() for c in a), sum(c.proposed() for c in b)), (879, 232))
        self.assertEqual({c.tree for c in a}, {c.tree for c in b})
        self.assertEqual({c.keyword.source() for c in a + b}, {"let", "const"})
        self.assertTrue(all(c.use.module and c.use.strict for c in b))
        data = {c.input(): c.proposed() for c in a + b}
        self.assertEqual(len(data), len(a) + len(b))
        for k in ("let", "const"):
            for pattern in ("[ , ]", "{ key : [ ] }"):
                self.assertTrue(data["function", f"{k} {pattern} = 0 , {pattern} = 0 ;"])
            self.assertFalse(data["function", k + r" a = 0 , [ \u0061 ] = 0 ;"])
            self.assertFalse(data["function", k + r" l\u{65}t = 0 ;"])
            self.assertTrue(data["function", k + " é = 0 , e\u0301 = 0 ;"])
            self.assertTrue(data["function", k + " a = 0 , A = 0 ;"])
            self.assertTrue(data["function", k + " await = 0 ;"])
            self.assertFalse(data["module", "if (false) { " + k + " await = 0 ; }"])
            self.assertTrue(data["function", k + r" ev\u{61}l = 0 ;"])
            self.assertFalse(data["nested", 'function f() { "use strict"; ' + k + r" ev\u{61}l = 0 ; }"])
            self.assertEqual(data["function", k + " a , b = 0 , c = 0 ;"], k == "let")
        with self.assertRaises(ValueError):
            replace(a[0], use=replace(a[0].use, role="Label"))
        with self.assertRaises(ValueError):
            replace(a[0], tree=p.bare("a"))
        with self.assertRaises(ValueError):
            p.Keyword(-1)

    def test_lexical_duplicate_positions(self):
        g = lexical_cases
        a, escaped = g.spellings("𐐀")
        b, c = g.spellings("b")[0], g.spellings("c")[0]
        tree = g.bindings(*(g.bare(n) for n in "wxyz"), w=b, x=a, y=c, z=escaped)
        self.assertEqual(lexical_probes.repeat(tree), "Inr(Inl(Inr(Inl(Refl()))))")
        self.assertIsNone(lexical_probes.repeat(g.bindings(g.bare("x"), g.bare("y"), x=a, y=b)))

    def test_lexical_probes_require_compilation_results(self):
        p = lexical_probes
        self.assertTrue(p.decode(["compiled"]))
        self.assertFalse(p.decode(["syntax"]))
        for answer in (["key", [1]], ["syntax", 1], ["error"], "compiled", True, None):
            with self.assertRaises(ValueError):
                p.decode(answer)
        for cases, observations in ((p.cases(True), {"js": []}), (p.cases(), {}), (p.cases(), {"js": [["syntax"]]})):
            with self.assertRaises(ValueError):
                p.check(cases, observations, False)
        with self.assertRaises(ValueError):
            p.observe_modules("node", p.MODULE.prefix, p.cases(), p.decode)

    def test_global_lexical_uses_before_initialization_really_execute(self):
        p = shell_tests
        folders = p.GROUPS["lexical"]
        self.assertEqual(len(folders), 6)
        self.assertTrue(set(folders) <= p.PINS.keys() & p.LABELS.keys())
        header = "/*---\nnegative:\n  phase: runtime\n  type: ReferenceError\n---*/\n"
        for statement in ("x; let x;", "x; const x = 1;", "let x = x + 1;", "const x = x + 1;"):
            script = p.test_source(header + statement, True)
            self.assertTrue(script.startswith('"use strict";'))
            self.assertLess(script.index('("running")'), script.index(header))
            self.assertTrue(script.endswith(statement))
            self.assertNotIn("eval", script)
            self.assertIn("runInThisContext", p.test_source(header + statement, False, node=True))
        with self.assertRaisesRegex(ValueError, "unreviewed"):
            p.test_source(header + "missing;", False)
        message = "ReferenceError: cannot access before initialization"
        for prefix in ("", "path/run.js:12:7 "):
            self.assertEqual(p.exception_result(1, "running\n", prefix + message, "ReferenceError"), "ok")
        for status, output, diagnostic in ((0, "running", message), (-9, "running", message),
                                           (2, "", message), (1, "running\nok", message),
                                           (3, "running", "TypeError: ReferenceError: no"),
                                           (3, "running", "SyntaxError: unexpected\n" + message)):
            self.assertNotEqual(p.exception_result(status, output, diagnostic, "ReferenceError"), "ok")

    def test_lexical_certificates_check_order_spelling_validity_and_context(self):
        p = lexical_probes
        data = {c.input(): c for c in p.cases() + p.cases(True)}
        sample = [data[k] for k in (("function", "let a = 0 , A = 0 ;"), ("function", "const a , b = 0 , c = 0 ;"),
                                    ("module", "if (false) { let await = 0 ; }"),
                                    ("function", r"let a = 0 , [ \u0061 ] = 0 ;"),
                                    ("nested", r'function f() { "use strict"; const ev\u{61}l = 0 ; }'))]
        rows = [(c, "Compiled" if c.proposed() else "SyntaxError") for c in sample]
        with TemporaryDirectory(dir=TARGET) as tmp:
            path = Path(tmp) / "lexical.hthr"
            probe_results.equations(p.PROBE, path, rows, [(sample[-1], "Compiled")])
            result = probe_results.check(path)
            self.assertEqual(result.returncode, 0, result.stdout)
            original = path.read_text()
            leaves = "[leaf_text_61, leaf_text_41]"
            for old, new in ((leaves, "[leaf_text_41, leaf_text_61]"), (leaves, "[leaf_text_61]"),
                             ("Inl(Inl(Refl()))", "Inr(Inl(Inl(Refl())))"),
                             (r'input("\\u0061")', r'input("\\u0062")'),
                             ("false, true), text_6576", "false, false), text_6576"),
                             ("LexName(", "LexInit("),
                             ("in_module(false, true)", "script(DynamicCode(Some([])), false, false)"),
                             (r'"\"use strict\""', r'"\"be strict\""')):
                self.assertIn(old, original)
                path.write_text(original.replace(old, new))
                result = probe_results.check(path)
                self.assertNotEqual(result.returncode, 0, old)
                self.assertIn("lexical.hthr:", result.stdout)


class ParameterTests(unittest.TestCase):
    def test_parameter_cases_follow_the_grammar_in_source_and_proof(self):
        p, t = parameter_probes, parameter_cases
        rows = p.cases()
        self.assertEqual(len(p.VARIANTS), 83)
        self.assertEqual(len({ps.source() for ps in p.VARIANTS}), 83)
        self.assertEqual(len(rows), 2060)
        self.assertEqual(len({r.input() for r in rows}), len(rows))
        self.assertEqual(len({p.Reading(c, e).term() for e in p.EDITIONS for c in rows}), 2 * len(rows))
        self.assertEqual(sum(p.proposal(c, "Published") != p.proposal(c, "Proposed") for c in rows), 230)
        self.assertEqual(sum(p.proposal(c, "Proposed") == ["syntax"] for c in rows), 902)
        self.assertEqual({c.context.kind for c in rows}, {"expression", "declaration", "object", "class", "setter",
                                                          "class-setter", "bare", "arrow", "async-bare", "async-arrow"})
        # Parameter binding alternatives apart from yield and await,
        # whose lexical restrictions depend on the containing code.
        def tags(tree):
            if not isinstance(tree, t.Tree):
                return set()
            return {tree.tag}.union(*(tags(child) for child in tree.children))
        seen = set().union(*(tags(ps) for ps in p.VARIANTS))
        self.assertEqual(len(seen), 48)
        self.assertEqual(sum(p.contains(ps) for ps in p.VARIANTS), 20)
        for ps in p.VARIANTS:
            self.assertEqual(ps.source(), " ".join(p.phrase(ps).tokens))
        for kind in ("IdentifierKey", "StringKeyName", "NumberKeyName", "ExpressionKey"):
            ps = t.formals(t.item(t.obj(t.key("a", kind=kind))))
            self.assertIn(ps, p.VARIANTS)
            self.assertEqual((list(ps.names()), p.profile(ps), p.contains(ps)),
                             (["a"], (False, 1, False), kind == "ExpressionKey"))
        nodes = {t.CASES[tag][0].node for tag in seen}
        self.assertEqual({tag for tag, (alt, _) in t.CASES.items() if alt.node in nodes} - seen, {"AwaitId", "YieldId"})
        ps = t.formals(t.item(t.obj(t.key(t.array(t.item("a"), t.make("AfterHoles", t.item("b", True)))),
                                    end="z")), end=t.array(t.item("w")))
        self.assertIn(ps, p.VARIANTS)
        self.assertEqual(ps.source(), "{ key : [ a , , b = 0 ] , ... z } , ... [ w ]")
        self.assertEqual(list(ps.names()), ["a", "b", "z", "w"])
        self.assertEqual(p.profile(ps), (False, 1, False))
        self.assertIn("AfterHoles(", ps.term())
        for thunk in (lambda: t.make("Formals", t.item("a")), lambda: t.formals(end="x", comma=True),
                      lambda: t.identifier("a;b").source(), lambda: p.Context("bare").argument(ps),
                      lambda: p.Context("setter").argument(ps), lambda: p.check(rows[1:], {}, False)):
            with self.assertRaises(ValueError):
                thunk()

    def test_parameter_comparison_keeps_local_and_inherited_strictness_separate(self):
        p, t = parameter_probes, parameter_cases
        x = t.item("a")
        ok = ["length", 2, False, False, True]
        rejected = ["syntax"]
        plain = t.formals(x, t.item(r"\u0061"), comma=True)
        other = t.formals(x, t.item("b", True))
        sloppy = p.Context("expression")
        inherited = p.Context("expression", strict=True)
        local = p.Context("expression", body="directive")
        self.assertIn(r"\u0061", sloppy.script(plain))
        self.assertEqual(plain.term().count("IdentifierText::checked("), 2)
        self.assertIn('IdentifierText::checked("\\\\u0061",', plain.term())
        self.assertEqual([x.source() for x in plain.bindings()], ["a", r"\u0061"])
        self.assertIn("Initial(Identifiers::code(97))", plain.term())
        self.assertIn("InitialEscape(DigitValue::short(D0, D0, D6, D1))", plain.term())
        self.assertIn("DigitValue::braced(Next(Next(Next(Next(One(D0), D0), D0), D7), UpperA))",
                      t.identifier(r"\u{0007A}").term().replace("DigitValue::Digits::", ""))
        for text in (r"\u007", r"\u{}", r"\u{110000}", r"\u00ZZ", "a;b", r"\u003b"):
            with self.assertRaises(ValueError):
                t.identifier(text).term()
        for edition in p.EDITIONS:
            self.assertEqual(p.proposal(p.Case(sloppy, plain), edition), ok)
            for ctx in (inherited, local, p.Context("object"), p.Context("arrow"), p.Context("async-arrow")):
                self.assertEqual(p.proposal(p.Case(ctx, plain), edition), rejected)
            self.assertEqual(p.proposal(p.Case(local, other), edition), rejected)
            self.assertEqual(p.proposal(p.Case(inherited, other), edition), ["length", 1, False, False, True])
        rest = p.Case(sloppy, t.formals(x, end="a"))
        self.assertEqual(p.proposal(rest, "Published"), ["length", 1, False, False, True])
        self.assertEqual(p.proposal(rest, "Proposed"), rejected)
        self.assertEqual(p.decode(ok), "Length(2, false, false, true)")
        self.assertEqual(p.decode(rejected), "InvalidSyntax")
        for bad in (["syntax", None], ["type"], ["length", 0], ["length", 2, 0, False, True],
                    *(["length", n, False, False, True] for n in (-1, False, -0.0, 2**53))):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                p.decode(bad)

    def test_parameter_certificates_require_the_context_names_length_and_attributes(self):
        p, t = parameter_probes, parameter_cases
        a = t.item("a")
        sloppy = p.Context("expression")
        strict = p.Context("expression", strict=True)
        computed = t.formals(t.item(t.obj(t.key("a", kind="ExpressionKey"))))
        cases = [
            p.Case(sloppy, t.formals(a, end="a")),
            p.Case(strict, t.formals(a, a)),
            p.Case(sloppy, t.formals(t.item(r"\u0061"), end=r"\u{61}")),
            p.Case(p.Context("class-setter"), t.formals(t.item("a", True))),
            p.Case(p.Context("bare", body="escaped"), t.formals(a)),
            p.Case(p.Context("async-arrow"), t.formals(a, end=t.array(end="b"))),
            p.Case(sloppy, computed),
            p.Case(p.Context("object", "AsyncGenerator"), t.formals(a, t.item("b", True), t.item("z"))),
        ]
        rows = [(p.Reading(c, e), p.decode(p.proposal(c, e))) for c in cases for e in p.EDITIONS]
        wrong = [(rows[1][0], rows[0][1]), (rows[0][0], rows[1][1]),
                 (rows[-1][0], "Length(2, false, false, true)"), (rows[4][0], "Length(0, true, false, true)")]
        with TemporaryDirectory(dir=TARGET) as tmp:
            path = Path(tmp) / "length_test.hthr"
            probe_results.equations(p.PROBE, path, rows, wrong)
            run = probe_results.check(path)
            self.assertEqual(run.returncode, 0, run.stdout)
            source = path.read_text()
            test = f"Expressions::formals({p.name(computed)})"
            for old, new in (("Context::mk(false, true, true)", "Context::mk(false, false, true)"),
                             ('source() = "{ [ 0 ] : a }"', 'source() = "{ 0 : a }"'),
                             (f"{test} = true", f"{test} = false"),
                             ('IdentifierText::checked("a",', 'IdentifierText::checked("z",'),
                             (r'checked("\\u0061",', r'checked("\\u0062",'),
                             ("Initial(Identifiers::code(97))", "Initial(Identifiers::code(98))"),
                             ("Length(1, false, false, true)", "Length(1, false, true, true)")):
                self.assertIn(old, source)
                path.write_text(source.replace(old, new, 1))
                self.assertIn(": error:", probe_results.check(path).stdout)
            probe_results.equations(p.PROBE, path, rows, [rows[0]])
            self.assertIn(": error:", probe_results.check(path).stdout)

    def test_parameter_test262_pins_include_async_completion(self):
        folders = shell_tests.GROUPS["parameters"]
        self.assertEqual(len(folders), 20)
        for folder in folders:
            self.assertIn(folder, shell_tests.PINS)
            self.assertIn(folder, shell_tests.LABELS)
            self.assertEqual(shell_tests.SELECT[folder], shell_tests.PARAMETER_CASES)
            self.assertIn(shell_tests.DONE, shell_tests.HELPERS[folder])
        source = "/*---\nflags: [generated, async]\n---*/\n$DONE();"
        self.assertEqual(modes(source), [False, True])
        with self.assertRaisesRegex(ValueError, "completion handler"):
            test_source(source, False)
        self.assertEqual(test_source(source, False, done="handler();"), "handler();" + source)
        with self.assertRaisesRegex(ValueError, "flags"):
            modes("flags: [generated, async, module]")


class DirectiveTests(unittest.TestCase):
    def test_matrix_separates_modes_rejections_and_real_continuations(self):
        p = directive_probes
        cases = p.cases()
        self.assertEqual(len(cases), 1288)
        self.assertEqual(len({c.term() for c in cases}), len(cases))
        self.assertEqual(len({json.dumps(c.input()) for c in cases}), len(cases))
        self.assertEqual([sum(p.predict(c) is b for c in cases) for b in (True, False, None)], [819, 329, 140])
        for name in ("asi", "cr", "crlf", "ls", "ps", "lf-comment", "ps-comment", "before-write", "before-bang"):
            self.assertTrue(p.directive(name))
        for name in ("space", "same-line", "nbsp-gap", "nel-comment", "missing-first", "missing-late"):
            with self.subTest(name=name), self.assertRaises(SyntaxError):
                p.directive(name)
        self.assertEqual(p.source("asi"), '"use strict"\nvoid 0;\n')
        self.assertEqual(p.source("before-write"), '"use strict"\n')
        self.assertEqual(p.source("before-block"), '"use strict"\n{}')
        self.assertEqual(p.source("explicit-block"), '"use strict";{}')
        self.assertIn("Continued(", p.parts("indexed"))
        self.assertIn("Unmarked(", p.parts("before-write"))
        self.assertIn("Written(", p.parts("split"))
        self.assertFalse(p.directive("indexed"))
        self.assertTrue(p.directive("split"))
        for kind in ("arrow", "closure", "direct", "indirect", "dynamic", "class"):
            self.assertEqual(p.predict(p.Case("Locked", "double", ((kind, "empty"),))),
                             kind not in ("indirect", "dynamic"))
        with self.assertRaises(ValueError):
            p.check(cases[1:], {"engine": []}, False)
        with self.assertRaises(ValueError):
            p.layer("class", "double")

    def test_parse_failure_keeps_initial_heap_and_skips_the_rhs(self):
        p = directive_probes
        def send(scene, script):
            return p.proposal(p.Case(scene, script, ()))

        self.assertEqual(send("LockOnRight", "space"), ["SyntaxError", [], ["data", False, True, False, False]])
        self.assertEqual(send("LockOnRight", "double"),
                         ["TypeError", ["right"], ["data", False, False, False, False]])
        self.assertEqual(send("Writable", "double"), [True, ["right"], ["data", True, True, False, False]])
        self.assertEqual(send("FailSetter", "double"),
                         ["null", ["right", ["setter", True, [True]]], ["accessor", True, True, False, False]])
        self.assertEqual(send("FailRight", "asi"),
                         ["undefined", ["right"], ["accessor", True, True, False, False]])
        for bad in ([], [0, [], None], ["Error", [], None], [True, True, []], [True, [[1, True, []]], None],
                    [True, [["setter", True, [1]]], None], [True, [], ["data", True, True, 1, False]],
                    [True, [], ["field", True, True, False, False]]):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                p.decode(bad)

    def test_equations_check_the_parse_the_write_and_the_record(self):
        p = directive_probes
        cases = [p.Case("LockOnRight", name, ()) for name in ("ps-comment", "same-line", "indexed")]
        cases += [p.Case("FailSetter", "ps-comment", ()), p.Case("Setter", "double", (("dynamic", "asi"),))]
        rows = [(c, p.decode(p.proposal(c))) for c in cases]
        differences = []
        for c in cases:
            changed = p.proposal(c)
            changed[0] = "null" if changed[0] is True else True
            differences.append((c, p.decode(changed)))
        changed = p.proposal(cases[1])
        changed[2][2] = False
        differences.append((cases[1], p.decode(changed)))
        changed = p.proposal(cases[3])
        changed[1][1][2] = []
        differences.append((cases[3], p.decode(changed)))
        with TemporaryDirectory(dir=TARGET) as tmp:
            path = Path(tmp) / "directives_test.hthr"
            probe_results.equations(p.PROBE, path, rows, differences)
            result = probe_results.check(path)
            self.assertEqual(result.returncode, 0, result.stdout)
            for wrong in ('Some(true)', 'None', 'Some(false)'):
                source = path.read_text()
                old = " = " + wrong + " { Refl() }"
                self.assertIn(old, source)
                new = "Some(false)" if wrong == "Some(true)" else "Some(true)"
                path.write_text(source.replace(old, " = " + new + " { Refl() }", 1))
                self.assertIn(": error:", probe_results.check(path).stdout)
                path.write_text(source)
            for wrong in (differences[:1], differences[-2:-1], differences[-1:]):
                probe_results.equations(p.PROBE, path, wrong)
                self.assertIn(": error:", probe_results.check(path).stdout)
            probe_results.equations(p.PROBE, path, rows, rows[:1])
            self.assertIn(": error:", probe_results.check(path).stdout)

    def test_test262_raw_prologues_and_runtime_throws(self):
        groups = shell_tests.GROUPS["directives"]
        self.assertEqual(tuple(p.split("/")[-1] for p in groups), ("directive-prologue", "asi", "line-terminators"))
        self.assertTrue(set(groups) <= shell_tests.PINS.keys())
        raw = ('/*---\nnegative:\n  phase: parse\n  type: SyntaxError\nflags: [raw]\n---*/\n"use strict"\n'
               'throw "Test262: This statement should not be evaluated.";\nvar public = 1;')
        self.assertEqual(modes(raw), [False])
        script = test_source(raw, False, harness="throw 100;")
        self.assertNotIn("throw 100;", script)
        self.assertIn(json.dumps(raw), script)
        self.assertIn("instanceof SyntaxError", script)
        with self.assertRaisesRegex(ValueError, "verbatim"):
            test_source(raw, True)
        with self.assertRaisesRegex(ValueError, "raw"):
            modes(raw.replace("throw", "print"))
        runtime = "/*---\nnegative:\n  phase: runtime\n  type: Test262Error\n---*/\n// comment\rthrow new Test262Error();"
        self.assertEqual(modes(runtime), [False, True])
        script = test_source(runtime, True)
        self.assertIn(json.dumps('"use strict";\n' + runtime), script)
        self.assertIn("instanceof Test262Error", script)
        self.assertNotIn("instanceof SyntaxError", script)
        with self.assertRaisesRegex(ValueError, "negative"):
            test_source(runtime.replace("throw", "return"), False)


class StringIteratorTests(unittest.TestCase):
    def test_retained_results_and_call_counts(self):
        p = string_iterator_probes
        inputs = list(p.cases())
        self.assertEqual(len(inputs), 114)
        self.assertEqual(len({case.term() for case in inputs}), 114)
        self.assertEqual(len({json.dumps(case.input()) for case in inputs}), 114)
        for text, chunks in (((), []), ((0xd800, 0xd800, 0xdc00), [[0xd800], [0xd800, 0xdc00]]),
                             ((0xd800, 0xdc00, 0xdfff), [[0xd800, 0xdc00], [0xdfff]]),
                             ((0x61, 0x301), [[0x61], [0x301]])):
            case = p.Case(text)
            self.assertEqual(case.calls(), len(chunks) + 1)
            rows = [["Result", xs, False] for xs in chunks] + [["Result", "Undefined", True]]
            self.assertEqual(p.predict(case), p.decode(rows))
        self.assertNotEqual(p.decode([["Result", [], False]]), p.decode([["Result", "Undefined", False]]))
        self.assertIn("UnexpectedResult", p.decode([["Wrong"]]))
        for bad in (None, [], [True], [["Result", ["0"], False]], [["Result", [True], True]],
                    [["Result", [65536], False]], [["Result", [-1], False]], [["Result", "Undefined", 1]]):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                p.decode(bad)

    def test_partition_requires_exact_values_and_count(self):
        p = string_iterator_probes
        pair, lone = p.Case((0xd800, 0xdc00)), p.Case((0xdc00,))
        rows = [(c, p.predict(c)) for c in (pair, lone, p.Case(()))]
        wrong = [(pair, p.decode([["Result", [0xd800], False], ["Result", "Undefined", True]])),
                 (lone, p.decode([["Result", [0xfffd], False], ["Result", "Undefined", True]]))]
        with TemporaryDirectory(dir=TARGET) as tmp:
            path = Path(tmp) / "stringiter_test.hthr"
            probe_results.equations(p.PROBE, path, rows, wrong)
            result = probe_results.check(path)
            self.assertEqual(result.returncode, 0, result.stdout)
            source = path.read_text()
            self.assertIn(", 2, s) =", source)
            path.write_text(source.replace(", 2, s) =", ", 3, s) =", 1))
            self.assertIn(": error:", probe_results.check(path).stdout)
            probe_results.equations(p.PROBE, path, wrong)
            self.assertIn(": error:", probe_results.check(path).stdout)


class GeneratorEntryTests(unittest.TestCase):
    def test_prototype_write_and_both_stages_of_failure(self):
        p = generator_entry_probes
        rows = list(p.cases())
        self.assertEqual(len(rows), 432)
        self.assertEqual(len({x.term() for x in rows}), len(rows))
        self.assertEqual(len({json.dumps(x.input()) for x in rows}), len(rows))
        c = p.Case("Abrupt", "throw", "Explicit", "next", "return")
        cell = ["Object", True, False, False]
        self.assertEqual(p.predict(c), p.decode([cell, ["AtCall", 1]]))
        self.assertEqual(sum(p.predict(x) != p.predict(x, early=True) for x in rows), 162)
        methods = ["AtMethods", 2, ["Throw", 0], ["Result", 5, True]]
        self.assertEqual(p.predict(replace(c, default="Object")), p.decode([cell, methods]))
        for arg in ("Single", "Extra"):
            self.assertEqual(p.predict(replace(c, arg=arg)), p.decode([
                ["Original", True, False, False], ["AtMethods", 1, ["Throw", 2], methods[3]],
            ]))
        for kind, value in (("Null", "Null"), ("Primitive", 3)):
            self.assertEqual(p.predict(replace(c, default=kind, arg="Missing", first="return")), p.decode([
                [value, True, False, False], ["AtMethods", 3, ["Result", 4, True], methods[3]],
            ]))
        group, = shell_tests.GROUPS["generatorEntry"]
        self.assertIn(group, shell_tests.PINS.keys() & shell_tests.LABELS.keys() & shell_tests.HELPERS.keys())
        self.assertIn("language/statements/generators/generator-created-after-decl-inst.js", shell_tests.SELECT[group])

    def test_prototype_and_results_reject_ambiguous_tokens_and_flags(self):
        p = generator_entry_probes
        call = ["AtCall", 1]
        cell = ["Null", True, False, False]
        row = ["Result", 0, True]
        self.assertEqual(p.decode([None, ["BadCall"]]), "(None, BadCall)")
        for value in ([], [cell], [cell, ["AtCall", False]], [cell, ["AtCall", "Null"]],
                      [[1, True, 0, False], call], [[True, True, False, False], call],
                      [cell, ["AtMethods", 1, row]], [cell, ["AtMethods", 0, row, row]],
                      [cell, ["AtMethods", True, row, row]], [cell, ["AtMethods", 2, row, ["Throw", 7]]]):
            with self.subTest(value=value), self.assertRaises(ValueError):
                p.decode(value)

    def test_proofs_require_write_on_throw_parent_and_final_results(self):
        p = generator_entry_probes
        c = p.Case("Abrupt", "return", "Missing", "next", "throw")
        d = replace(c, default="Primitive")
        e = replace(c, arg="Extra")
        rows = [(x, p.predict(x)) for x in (c, d, e)]
        changes = [(c, "Object(2)", "Object(1)"), (c, "AtCall(Symbol(1))", "BadCall"),
                   (c, "true, false, false", "true, false, true"), (d, "Parent(3)", "Parent(1)"),
                   (d, "SawThrow(Symbol(5))", "UnexpectedResult"), (e, "Symbol(2)", "Symbol(0)")]
        wrong = [(x, p.predict(x).replace(old, new, 1)) for x, old, new in changes]
        with TemporaryDirectory(dir=TARGET) as tmp:
            path = Path(tmp) / "entry_check.hthr"
            probe_results.equations(p.PROBE, path, rows, wrong)
            good = probe_results.check(path)
            self.assertEqual(good.returncode, 0, good.stdout)
            positions = probe_results.equations(p.PROBE, path, wrong)
            rejected = probe_results.check(path)
            self.assertNotEqual(rejected.returncode, 0, rejected.stdout)
            for line in positions:
                self.assertIn(f"entry_check.hthr:{line - 1}:", rejected.stdout)
            self.assertEqual(rejected.stdout.count("`Refl()` proves an equality only"), len(wrong))


class GeneratorTests(unittest.TestCase):
    def test_live_and_completed_generators_have_distinct_predictions(self):
        p = generator_probes
        inputs = list(p.cases())
        self.assertEqual(len(inputs), 240)
        self.assertEqual(sum(x.started for x in inputs), 144)
        self.assertEqual(len({x.term() for x in inputs}), len(inputs))
        self.assertEqual(len({json.dumps(x.input()) for x in inputs}), len(inputs))
        self.assertFalse(any(not x.started and x.first == "next" for x in inputs))
        for x in inputs:
            self.assertEqual(p.predict(x).count(", false)"), 2 if x.started else 0)
        c = p.Case(True, "throw", "Extra", "next", "Single")
        prefix = [["Result", 0, False], ["Result", 1, False]]
        self.assertEqual(p.predict(c), p.decode(prefix + [["Throw", 4]]))
        self.assertEqual(p.predict(replace(c, second="return")), p.decode(prefix + [["Result", 5, True]]))
        self.assertEqual(p.predict(replace(c, second="throw")), p.decode(prefix + [["Throw", 5]]))
        self.assertEqual(p.predict(replace(c, started=False)),
                         p.decode([["Throw", 4], ["Result", "Undefined", True]]))
        for mode in ("Missing", "Explicit"):
            self.assertEqual(p.predict(replace(c, first_args=mode)), p.decode(prefix + [["Throw", "Undefined"]]))
        group = shell_tests.GROUPS["generators"]
        self.assertEqual({p.rsplit("/", 1)[1] for p in group}, {"GeneratorPrototype", "next", "return", "throw"})
        self.assertTrue(set(group) <= shell_tests.PINS.keys() & shell_tests.LABELS.keys() & shell_tests.HELPERS.keys())

    def test_generator_decode_checks_symbol_and_done_bit(self):
        p = generator_probes
        self.assertEqual(p.decode([["Wrong"], ["Throw", 0]]), "[UnexpectedResult, SawThrow(Symbol(0))]")
        for bad in ([], [0], [["Wrong"]] * 4, [[], []], [["Throw", True]] * 2, [["Throw", 7]] * 2,
                    [["Result", -1, False]] * 2, [["Result", "Undefined", 1]] * 2, [["Result", 1]] * 2,
                    [["Result", "Symbol(2)", True]] * 2):
            with self.subTest(row=bad), self.assertRaises(ValueError):
                p.decode(bad)

    def test_generator_samples_require_exact_heap_and_exception(self):
        p = generator_probes
        c = p.Case(True, "throw", "Single", "next", "Extra")
        d = replace(c, started=False)
        cases = [c, d, replace(c, first="next"), replace(c, second="return"),
                 replace(d, first="return", first_args="Missing", second="throw")]
        rows = [(x, p.predict(x)) for x in cases]
        changes = [(c, "Symbol(1)", "Symbol(0)"), (c, "false", "true"), (c, "SawThrow(Symbol(4))", "UnexpectedResult"),
                   (c, "Symbol(4)", "Symbol(5)"), (d, "Undefined", "Symbol(5)")]
        wrong = [(x, p.predict(x).replace(old, new, 1)) for x, old, new in changes]
        with TemporaryDirectory(dir=TARGET) as tmp:
            path = Path(tmp) / "generator_check.hthr"
            probe_results.equations(p.PROBE, path, rows, wrong)
            good = probe_results.check(path)
            self.assertEqual(good.returncode, 0, good.stdout)
            for case, bad in wrong:
                self.assertNotEqual(bad, p.predict(case))
                probe_results.equations(p.PROBE, path, [(case, bad)])
                reject = probe_results.check(path)
                self.assertNotEqual(reject.returncode, 0, reject.stdout)
                self.assertIn("generator_check.hthr:", reject.stdout)


class IteratorTests(unittest.TestCase):
    def test_reachable_step_and_close_cases(self):
        p = iterator_probes
        rows = list(p.cases())
        self.assertEqual(len(rows), 112)
        self.assertEqual(len({json.dumps(x.input()) for x in rows}), len(rows))
        self.assertEqual(len({x.term() for x in rows}), len(rows))
        self.assertEqual(sum(x.twice for x in rows), 54)
        for x in rows:
            result = p.predict(x)
            self.assertEqual(result.count("ReadNext"), int(x.action not in ("FactoryThrows", "BadFactory")))
            if x.action in p.YIELD:
                self.assertEqual(result.count("NextCall"), 1 + x.twice)
                self.assertEqual(result.count("ReadReturn"), 1)
                self.assertEqual(result.count("ReturnCall"), int(x.closing.startswith("Return")))
                self.assertEqual(result.startswith("(ThrewBody,"), x.exit == "ByThrow")
            else:
                self.assertNotIn("ReadReturn", result)
                self.assertNotIn("ReturnCall", result)
        folder, = shell_tests.GROUPS["iterators"]
        self.assertIn(folder, shell_tests.PINS)
        self.assertEqual(shell_tests.SELECT[folder], ("statements/for-of/iterator-*.js", "statements/for-of/generator-*.js"))

    def test_done_is_read_before_value_and_an_undefined_result_is_visible(self):
        p = iterator_probes
        for stop in ("StopTrue", "StopObject"):
            self.assertEqual(p.predict(p.Case(stop)), "(Ended, [Factory, ReadNext, NextCall, ReadDone])")
        self.assertEqual(p.predict(p.Case("MethodThrows")), "(ThrewMethod, [Factory, ReadNext])")
        self.assertEqual(p.predict(p.Case("ValueThrows")),
                         "(ThrewValue, [Factory, ReadNext, NextCall, ReadDone, ReadValue])")
        c = p.Case("YieldUndefined", "ReturnUndefined", "ByReturn", True)
        expected = ["Factory", "ReadNext", "NextCall", "ReadDone", "ReadValue", "BodyTrue",
                    "NextCall", "ReadDone", "ReadValue", "BodyUndefined", "ReadReturn"]
        self.assertEqual(p.predict(c), p.decode(["TypeFault", expected + ["ReturnCall"]]))
        self.assertEqual(p.predict(replace(c, exit="ByThrow")), p.decode(["ThrewBody", expected + ["ReturnCall"]]))
        self.assertEqual(p.predict(replace(c, closing="NoReturn")), p.decode(["Returned", expected]))
        self.assertEqual(p.predict(replace(c, closing="LookupThrows")), p.decode(["ThrewLookup", expected]))
        for bad in (None, [], ["Ended"], ["TypeFault", None], ["error", []], [1, []],
                    ["Broke", ["ReadNext)", "NextCall"]], ["Broke", ["Factory"] * 33]):
            with self.assertRaises(ValueError):
                p.decode(bad)

    def test_kernel_requires_the_saved_method_the_effects_and_the_right_exception(self):
        p = iterator_probes
        case = p.Case("YieldTrue", "ReturnThrows", "ByThrow", True)
        inputs = [case, p.Case("BadFactory"), p.Case("BadMethod"), p.Case("ValueThrows"),
                  p.Case("StopObject", twice=True), p.Case("YieldUndefined", "ReturnTrue", "ByReturn")]
        rows = [(x, p.predict(x)) for x in inputs]
        wrong = rows[0][1].replace("ThrewBody", "ThrewReturn")
        with TemporaryDirectory(dir=TARGET) as tmp:
            path = Path(tmp) / "iterator_check.hthr"
            probe_results.equations(p.PROBE, path, rows, [(case, wrong)])
            good = probe_results.check(path)
            self.assertEqual(good.returncode, 0, good.stdout)
            for old, new in (("BodyTrue, NextCall", "BodyTrue, ReadNext, NextCall"),
                             ("ReadReturn, ReturnCall", "ReadReturn"), ("ThrewBody", "ThrewReturn")):
                bad = rows[0][1].replace(old, new)
                self.assertNotEqual(bad, rows[0][1])
                probe_results.equations(p.PROBE, path, [(case, bad)])
                reject = probe_results.check(path)
                self.assertNotEqual(reject.returncode, 0, reject.stdout)
                self.assertIn("iterator_check.hthr:", reject.stdout)


class ArgumentsTests(unittest.TestCase):
    def test_inputs_cover_each_creation_path_and_both_receivers(self):
        c, a = arguments_cases, arguments_predictions
        rows = list(c.cases())
        self.assertEqual(len(rows), 1680)
        self.assertEqual(len({json.dumps(x.input()) for x in rows}), len(rows))
        self.assertEqual(len({x.term() for x in rows}), len(rows))
        self.assertEqual({a.start(x.call).link for x in rows}, {None, 10, 12, 14})
        self.assertEqual(set(c.DESCRIPTORS), set(a.EDITS))
        for x in rows:
            report = a.answer(x)
            self.assertEqual(len(report[1]), len(x.edits))
            self.assertEqual(arguments_probes.predict(x), arguments_probes.decode(report))
        folders = shell_tests.GROUPS["arguments"]
        self.assertEqual(len(set(folders)), 3)
        self.assertTrue(set(folders) <= shell_tests.PINS.keys() & shell_tests.LABELS.keys())
        self.assertIn(shell_tests.DONE, shell_tests.HELPERS[shell_tests.ARGUMENTS])
        self.assertTrue(all("propertyHelper.js" in shell_tests.HELPERS[p] for p in folders))

    def test_empty_duplicate_pinned_index_and_foreign_receiver(self):
        c, a = arguments_cases, arguments_predictions
        def run(h, count, i, *edits, away=False):
            return a.answer(c.Case(c.Call(h, count, i), edits, away))

        self.assertEqual(run("Twice", 1, 0)[0], "7")
        self.assertEqual(run("Twice", 1, 1)[:4], ["u", [], "11", None])
        self.assertEqual(run("Twice", 2, 1)[0], "11")
        for h in ("StrictFn", "RestFn", "Defaulted"):
            self.assertEqual(run(h, 1, 0)[-3:], ["12", ["13", True, True, True], None])
        together = run("Single", 1, 0, "pin", "override")
        split = run("Single", 1, 0, "pin", "value", "lock")
        self.assertEqual(together[2:], split[2:])
        self.assertEqual(together[2:5], ["23", ["23", False, True, False], "23"])
        self.assertEqual(run("Single", 1, 0, "pin", "lock")[2:5], ["11", ["11", False, True, False], "11"])
        self.assertEqual(run("Single", 1, 0, "pin", "clear")[2:5], ["u", ["u", False, True, False], "u"])
        self.assertEqual(run("FirstOfThree", 3, 0, "pin", "drop", away=True),
                         ["11", [True, False], "11", ["11", True, True, False], "12", True,
                          "12", ["12", True, True, False], ["13", True, True, True]])
        self.assertEqual(run("Right", 2, 1, "getter", "setter", away=True)[4:7], ["31", True, "19"])
        self.assertEqual(run("Right", 2, 1, "drop", "put")[2:5], ["11", ["17", True, True, True], "17"])

    def test_reports_preserve_presence_method_identity_and_flags(self):
        p = arguments_probes
        self.assertNotEqual(p.cell(None), p.cell(["u", False, False, False]))
        self.assertIn("Some(4), None", p.cell(["accessor", True, False, True, True]))
        self.assertIn("None, Some(5)", p.cell(["accessor", False, True, True, True]))
        for d in ([None, False, True, True], [1, False, True, True], ["x", True, True, True],
                  ["007", False, True, True], ["accessor", 1, False, False, True], {}, []):
            with self.assertRaises(ValueError):
                p.cell(d)
        row = arguments_predictions.answer(next(arguments_cases.cases()))
        for bad in (row[:-1], [None, *row[1:]], [row[0], [1], *row[2:]], [*row[:5], 0, *row[6:]]):
            with self.assertRaises(ValueError):
                p.decode(bad)

    def test_kernel_requires_builder_intermediate_steps_and_final_report(self):
        c, p = arguments_cases, arguments_probes
        together = c.Case(c.Call("Single", 1, 0), ("pin", "override"), False)
        split = replace(together, edits=("pin", "value", "lock"))
        calls = [together, split, c.Case(c.Call("Apart", 3, 2), ("pin", "drop", "access", "put"), True),
                 c.Case(c.Call("StrictFn", 1, 0), ("access",), True),
                 c.Case(c.Call("Twice", 1, 1), ("put",), False),
                 c.Case(c.Call("FirstOfThree", 3, 0), ("put", "lock"), False)]
        rows = [(x, p.predict(x)) for x in calls]
        wrong = arguments_predictions.answer(together)
        wrong[2] = "11"
        other = (together, p.decode(wrong))
        with TemporaryDirectory(dir=TARGET) as tmp:
            path = Path(tmp) / "arguments_check.hthr"
            probe_results.equations(p.PROBE, path, rows, [other])
            good = probe_results.check(path)
            self.assertEqual(good.returncode, 0, good.stdout)
            source = path.read_text()
            for old, new in (("Some(14)", "Some(12)"), ("number(23), Some(false)", "number(17), Some(false)")):
                self.assertIn(old, source)
                path.write_text(source.replace(old, new))
                failed = probe_results.check(path)
                self.assertNotEqual(failed.returncode, 0, failed.stdout)
                self.assertIn("arguments_check.hthr:", failed.stdout)
            for predicted, differences in (([other], []), (rows, rows[:1])):
                probe_results.equations(p.PROBE, path, predicted, differences)
                failed = probe_results.check(path)
                self.assertNotEqual(failed.returncode, 0, failed.stdout)
                self.assertIn("arguments_check.hthr:", failed.stdout)


class OwnershipTests(unittest.TestCase):
    def test_matrix_and_pins(self):
        c, p = ownership_cases, ownership_probes
        rows = c.cases()
        self.assertEqual(len(rows), 541)
        self.assertEqual(len({json.dumps(x.input()) for x in rows}), len(rows))
        self.assertEqual(len({x.term() for x in rows}), len(rows))
        self.assertEqual(sum(p.outcome(x) == "TypeError" for x in rows), 407)
        self.assertEqual(sum(p.outcome(x) is None for x in rows), 12)
        for x in rows:
            self.assertIn("Observation::mk(", p.predict(x))
        folders = shell_tests.GROUPS["ownership"]
        self.assertEqual(len(set(folders)), 4)
        self.assertTrue(set(folders) <= shell_tests.PINS.keys() & shell_tests.DESCRIPTOR_FOLDERS)
        self.assertTrue(set(folders) <= shell_tests.HELPERS.keys() & shell_tests.LABELS.keys())

    def test_identity_and_partial_descriptors(self):
        c, p = ownership_cases, ownership_probes
        for x, y in (("pos", "neg"), ("nan", "undef"), ("s", "t"), ("a", "b"), (False, "nil")):
            trial = c.Case("symbol", True, c.data(x), c.data(y))
            self.assertEqual(p.answer(trial), ["TypeError"] * 5)
            self.assertEqual(p.outcome(replace(trial, action=c.data(x))), c.data(x))
        old = c.accessor("first", "second")
        for change in (c.Fields(get="first"), c.Fields(set="second"), c.accessor("second", "first")):
            self.assertEqual(p.outcome(c.Case("word", False, old, change)), "TypeError")
        self.assertNotEqual(c.Fields().term(), c.Fields(val="undef").term())
        self.assertNotEqual(c.Fields().complete(), c.Fields(get="undef").complete())
        self.assertNotEqual(c.Fields(get="undef").term(), c.Fields(set="undef").term())
        with self.assertRaises(ValueError):
            c.Fields(val="undef", set="undef")
        with self.assertRaises(ValueError):
            c.Case("word", True, c.Fields(), "Hide")
        with self.assertRaises(ValueError):
            c.Fields(set="b")

    def test_decoder_preserves_all_five_results_and_field_flags(self):
        c, p = ownership_cases, ownership_probes
        row = p.answer(c.Case("word", True, None, c.Fields(val="s", configurable=True)))
        expected = p.decode(row)
        for i in range(5):
            changed = row[:]
            changed[i] = "TypeError"
            self.assertNotEqual(p.decode(changed), expected)
        for side in (3, 4):
            for change in (None, ["accessor", "first", "second", True, True],
                           ["s", False, True, True], ["s", True, False, True],
                           ["s", True, True, False], ["t", True, True, True]):
                changed = row[:]
                changed[side] = [change, *row[side][1:]]
                self.assertNotEqual(p.decode(changed), expected)
        for bad in (row[:-1], [1, *row[1:]], [*row[:4], row[4][:-1]], [*row[:4], "undefined"],
                    [*row[:4], [["third", True, True, True], *row[4][1:]]],
                    [*row[:4], [["a", True, True, 1], *row[4][1:]]]):
            with self.assertRaises(ValueError):
                p.decode(bad)

    def test_kernel_checks_each_observation_and_disagreement(self):
        c, p = ownership_cases, ownership_probes
        frozen = c.Case("symbol", False, c.data("pos"), c.data("neg"))
        same = c.Case("symbol", False, c.data("nan"), c.data("nan"))
        method = c.Case("word", True, c.accessor("first", "undef"), c.Fields(get="first"))
        show = c.Case("word", True, None, c.Fields(val=True, configurable=True))
        rows = [(x, p.predict(x)) for x in (frozen, same, method, show)]
        wrong = p.answer(show)
        wrong[4] = [[True, False, True, True], *wrong[4][1:]]
        different = [(show, p.decode(wrong)), (same, p.predict(frozen)),
                     (frozen, p.predict(replace(frozen, old=c.data("neg"))))]
        with TemporaryDirectory(dir=TARGET) as tmp:
            path = Path(tmp) / "ownership_check.hthr"
            probe_results.equations(p.PROBE, path, rows, different)
            good = probe_results.check(path)
            self.assertEqual(good.returncode, 0, good.stdout)
            for predictions, differences in ((different, []), (rows, [rows[0]])):
                probe_results.equations(p.PROBE, path, predictions, differences)
                rejected = probe_results.check(path)
                self.assertNotEqual(rejected.returncode, 0, rejected.stdout)
                self.assertIn("ownership_check.hthr:", rejected.stdout)


class DeclarationProbeTests(unittest.TestCase):
    def test_matrix_covers_lookup_close_and_escaped_read(self):
        p = declaration_probes
        rows = list(p.cases())
        self.assertEqual(len(rows), 74)
        self.assertEqual(len({r.term() for r in rows}), len(rows))
        self.assertEqual(len({tuple(r.input()) for r in rows}), len(rows))
        for case in rows:
            self.assertIn("verified(", "\n".join(p.certificate(case)))
        outer = p.Case("sync", "absent", "earlier", "finish")
        self.assertEqual(p.predict(outer), p.decode([["get-2", "read-outer", "call-2"], [], "outer", "x"]))
        earlier = p.Case("async", "reject", "earlier", "throw")
        self.assertEqual(p.predict(earlier), p.decode([
            ["get-1", "get-2", "read-a", "call-2", "call-1"], [["a", "x"], True], "outer", "x"]))
        early = p.Case("fallback", "throw", "forward", "finish")
        self.assertEqual(p.predict(early), p.decode([
            ["get-1", "missing", "get-2", "call-1"], [["a", "tdz"], True], "outer", "tdz"]))

    def test_reject_incomplete_or_untyped_declaration_results(self):
        for row in (None, [], [[], [], "outer"], [[], [], "outer", None],
                    [["get"], [], "outer", "x"], [[False], [], "outer", "x"],
                    [[], [["tdz"], False], "outer", "x"], [[], [["other"], 1], "a", "x"],
                    [[], [[], True], "outer", "x"], [[], [["a", "x"], "yes"], "outer", "x"],
                    [[], [["x", 0], True], "outer", "x"], [[], [], 0, "tdz"]):
            with self.subTest(row=row), self.assertRaises(ValueError):
                declaration_probes.decode(row)

    def test_checks_each_getter_and_the_live_closure_in_the_kernel(self):
        p = declaration_probes
        examples = [p.Case(*args) for args in (
            ("sync", "absent", "self", "finish"), ("sync", "absent", "earlier", "throw"),
            ("async", "finish", "call", "reject"), ("async", "reject", "forward", "finish"),
            ("fallback", "throw", "earlier", "throw"), ("fallback", "absent", "call", "finish"),
            ("fallback", "throw", "self", "finish"),
        )]
        rows = [(c, p.predict(c)) for c in examples]
        edits = [("Outside, Waiting", "Outside, Second"), ("Got(Outside)", "Got(First)"),
                 ("Call(2)", "Call(2), Call(2)"), ("[1, 4]", "[4, 1]"),
                 ("NoAsync, ", ""), ("Outside, Second", "Second, Outside"), ("Waiting", "SameError")]
        wrong = [(c, answer.replace(old, new)) for (c, answer), (old, new) in zip(rows, edits, strict=True)]
        self.assertTrue(all(good != bad for good, bad in zip(rows, wrong, strict=True)))
        with TemporaryDirectory(dir=TARGET) as tmp:
            path = Path(tmp) / "declaration_check.hthr"
            probe_results.equations(p.PROBE, path, rows, wrong)
            good = probe_results.check(path)
            self.assertEqual(good.returncode, 0, good.stdout)
            correct = path.read_text()
            for old, new in (("reserve(seed, x)", "reserve(seed, a)"),
                             ("written(initial, a, 1)", "written(initial, a, 2)"),
                             ("Some(Err(Symbol(2)))", "Some(Ok(Undefined))"),
                             ("Ok(Object(34))", "Ok(Object(32))")):
                with self.subTest(witness=old):
                    self.assertIn(old, correct)
                    path.write_text(correct.replace(old, new, 1))
                    rejected = probe_results.check(path)
                    self.assertNotEqual(rejected.returncode, 0, rejected.stdout)
                    self.assertIn(path.name + ":", rejected.stdout)
            probe_results.equations(p.PROBE, path, wrong)
            rejected = probe_results.check(path)
            self.assertNotEqual(rejected.returncode, 0, rejected.stdout)
            self.assertEqual(rejected.stdout.count(": error:"), len(wrong), rejected.stdout)


class DisposalProbeTests(unittest.TestCase):
    def test_trial_matrix_and_diagnostics(self):
        p = disposal_probes
        rows = list(p.cases())
        self.assertEqual(len(rows), 315)
        self.assertEqual(len({r.term() for r in rows}), len(rows))
        self.assertEqual(len({tuple(r.input()) for r in rows}), len(rows))
        for case in rows:
            self.assertIn("Refl()", "\n".join(p.certificate(case)))
        log = [["sync", 1], ["async", 2], ["body", 0], ["call", 2], ["call", 1]]
        c = p.Case("ok", "throw", "null", "return")
        self.assertEqual(p.predict(c), p.decode([log, ["throw", [2], True, False]]).term)
        doubled = log[:-1] + log[-2:]
        twice = p.decode([doubled, ["throw", [2, 2], True, False]])
        self.assertNotEqual(p.predict(c), twice.term)
        message = p.decode([doubled, ["throw", [2, 2], True, True]])
        self.assertEqual(message.term, twice.term)
        self.assertTrue(message.wrapped and message.message)
        self.assertFalse(twice.message)
        bare = p.Case("ok", "none", "null", "normal")
        self.assertEqual(p.predict(bare), "([ReadSync(1), BodyRan, Called(1)], Done)")
        self.assertIn("Threw([1, 2, 3, 0], true)", p.predict(p.Case("throw", "syncThrow", "reject", "throw")))
        self.assertIn("Threw([1, 4], true)", p.predict(p.Case("throw", "badBackup", "throw", "throw")))

    def test_decoder_rejects_malformed_observations(self):
        for events in (None, [[0, 1]], [["sync", True]], [["call", 4]], [["body", 2]], [["other", 1]]):
            with self.subTest(events=events), self.assertRaises(ValueError):
                disposal_probes.decode([events, ["normal"]])
        for answer in (None, [], ["throw", [], True, False], ["throw", [0], False, False],
                       ["throw", [0], True, True], ["throw", [0, True], True, False],
                       ["throw", [1, 2], 0, False], ["throw", [1, 2], True, 0],
                       ["return", 5], ["return", False], ["normal", 0]):
            with self.subTest(answer=answer), self.assertRaises(ValueError):
                disposal_probes.decode([[], answer])

    def test_async_shell_requires_a_result_per_input(self):
        from unittest.mock import patch
        p = disposal_probes
        case = p.Case("ok", "none", "null", "normal")
        script = []

        def pending(engine, path):
            script.append(path.read_text())
            return ""

        with patch("shell_probes.shell", pending), self.assertRaises(ValueError):
            shell_probes.observe("engine", p.PROBE.prefix, [case], p.decode)
        self.assertIn(".map(disposalCase)).then(", script[0])
        with patch("shell_probes.shell", return_value="[]"), self.assertRaisesRegex(ValueError, "one result"):
            shell_probes.observe("engine", p.PROBE.prefix, [case], p.decode)

    def test_prove_differences_and_reject_false_witnesses(self):
        p = disposal_probes
        examples = [p.Case(*args) for args in (
            ("ok", "throw", "null", "return"), ("throw", "syncThrow", "reject", "throw"),
            ("ok", "none", "undefined", "normal"), ("throw", "missing", "throw", "throw"),
            ("ok", "viaSync", "none", "return"), ("none", "primitive", "throw", "throw"),
        )]
        rows = [(c, p.predict(c)) for c in examples]
        changes = [(0, "Called(2)", "Called(2), Called(2)"), (1, "[1, 2, 3, 0]", "[3, 2, 1, 0]"),
                   (2, "Called(1)", "Called(1), ReadThen(1)"), (3, "[1, 4]", "[4, 1]"),
                   (4, "ReadSync(2), ", ""), (5, "Threw([4], true)", "Done")]
        wrong = [(examples[i], rows[i][1].replace(old, new)) for i, old, new in changes]
        with TemporaryDirectory(dir=TARGET) as tmp:
            path = Path(tmp) / "disposal_check.hthr"
            probe_results.equations(p.PROBE, path, rows, wrong)
            good = probe_results.check(path)
            self.assertEqual(good.returncode, 0, good.stdout)
            correct = path.read_text()
            for old, new in (("Ok(Object(34))", "Ok(Object(42))"),
                             ("Some(Err(Symbol(2)))", "Some(Ok(Undefined))"),
                             ("Object(100)", "Object(101)"),
                             ("Some(2), DirectDispose(22)", "Some(1), DirectDispose(22)")):
                self.assertIn(old, correct)
                path.write_text(correct.replace(old, new, 1))
                rejected = probe_results.check(path)
                self.assertNotEqual(rejected.returncode, 0, rejected.stdout)
                self.assertIn("Refl()", rejected.stdout)
            probe_results.equations(p.PROBE, path, wrong)
            rejected = probe_results.check(path)
            self.assertNotEqual(rejected.returncode, 0, rejected.stdout)
            self.assertEqual(rejected.stdout.count(": error:"), len(wrong), rejected.stdout)


class ResourceTest262Tests(unittest.TestCase):
    def test_reviewed_groups_flags_and_modes(self):
        folders = shell_tests.GROUPS["disposal"]
        self.assertEqual(len(folders), 22)
        self.assertEqual(shell_tests.GROUPS["disposal-builtins"], folders[4:])
        self.assertTrue(set(folders) <= shell_tests.PINS.keys() & shell_tests.LABELS.keys())
        self.assertIn("initializer-disposed-at-end-of-each-iteration-of-forofstatementjs",
                      shell_tests.SELECT[folders[0]])
        async_script = "/*---\nflags: [noStrict, async]\n---*/\n$DONE();\n"
        self.assertEqual(modes(async_script), [False])
        with self.assertRaisesRegex(ValueError, "completion handler"):
            test_source(async_script, False)
        self.assertEqual(test_source(async_script, False, done="H();"), "H();" + async_script)
        negative = "/*---\nnegative:\n  phase: parse\n  type: SyntaxError\n---*/\n$DONOTEVALUATE();\n"
        program = test_source(negative, True, node=True)
        self.assertIn("new Script(" + json.dumps('"use strict";\n' + negative) + ")", program)
        self.assertNotIn("eval", program)
        self.assertNotIn(".run", program)
        with self.assertRaisesRegex(ValueError, "negative"):
            test_source(negative.replace("$DONOTEVALUATE();", ""), True, node=True)
        header = "/*---\nnegative:\n  phase: runtime\n  type: ReferenceError\n---*/\n"
        for statement in ("{\n  x; using x = null;\n}", "{\n  using x = x + 1;\n}"):
            self.assertIn('"running"', test_source(header + statement, False))
        with self.assertRaisesRegex(ValueError, "unreviewed"):
            test_source(header + "using x = null;", False)

    def test_module_and_fixture_must_agree(self):
        part = "thing_FIXTURE.js"
        module = "/*---\nflags: [module]\n---*/\nimport { x } from './thing_FIXTURE.js';\n"
        self.assertTrue(resource_tests.module(module))
        self.assertFalse(resource_tests.module("flags: [async]"))
        for wrong in (module + "$DONE();", module.replace("[module]", "[module, async]"),
                      module + "negative:\n  phase: parse\n  type: SyntaxError"):
            with self.assertRaisesRegex(ValueError, "positive module"):
                resource_tests.module(wrong)
        tests = {"script.js": module, part: "export let x;"}
        self.assertEqual(resource_tests.fixtures(tests), {part})
        for name in tests:
            with self.assertRaisesRegex(ValueError, "fixture"):
                resource_tests.fixtures({name: tests[name]})
        with TemporaryDirectory(dir=TARGET) as tmp:
            with self.assertRaisesRegex(ValueError, "fixture name"):
                resource_tests.run_module("engine", tmp, False, module, "", None, {"../" + part: ""})

    def test_require_import_fulfillment_and_exactly_one_done(self):
        from unittest.mock import patch
        source = "/*---\nflags: [module, async]\n---*/\nimport { x } from './x_FIXTURE.js';\n$DONE();\n"
        parts = {"x_FIXTURE.js": "export let x;"}
        with TemporaryDirectory(dir=TARGET) as tmp, patch("resource_tests.subprocess.run") as run:
            def check(out, status=0, done="finish();"):
                run.return_value = subprocess.CompletedProcess([], status, out, "")
                return resource_tests.run_module("engine", tmp, True, source, "init();", done, parts)

            ok = "Test262:AsyncTestComplete\n"
            imported = "import complete\n"
            with self.assertRaisesRegex(ValueError, "pinned"):
                check(ok + imported, done=None)
            run.assert_not_called()
            self.assertIsNone(check(ok + imported))
            base = Path(tmp) / "modules"
            self.assertEqual((base / "case.mjs").read_text(), source)
            self.assertEqual((base / "x_FIXTURE.js").read_text(), parts["x_FIXTURE.js"])
            self.assertEqual(json.loads((base / "package.json").read_text()), {"type": "module"})
            driver = Path(run.call_args.args[0][1]).read_text()
            self.assertIn('import("./modules/case.mjs")', driver)
            self.assertIn("init();finish();", driver)
            for output in ("", ok, imported, ok + ok + imported, ok + "import failed: SyntaxError"):
                self.assertIsNotNone(check(output))
            self.assertIsNotNone(check(ok + imported, 1))
            with self.assertRaisesRegex(ValueError, "signal"):
                check(ok + imported, -1)


class RegistrationTests(unittest.TestCase):
    def test_regeneration_and_shorthand_bindings(self):
        text = disposal.snapshot()
        plan = registration.plan(text)
        self.assertEqual(plan, registration.Selection("dispose", "async_dispose", "dispose", 0))
        self.assertEqual(registration.render(plan), registration.OUTPUT.read_text())
        renamed = text
        for name in ("disposableResourceStack", "kind", "method", "resource", "value", "asyncMethod",
                     "syncMethod", "obj", "closure", "promiseCapability", "capability", "result"):
            renamed = renamed.replace(f"_{name}_", f"_{name}2_")
        self.assertEqual(registration.plan(renamed), plan)
        rules = registration.rules(text)
        self.assertEqual([len(rule.steps) for rule in rules], [13, 16, 5])
        lines = text.splitlines()
        for rule in rules:
            for i, step in enumerate(rule.steps):
                self.assertEqual(lines[rule.line(i) - 1].strip(), step.strip())

    def test_reject_bad_resource_or_promise_steps(self):
        text = disposal.snapshot()
        for old, wrong in (
            ("optional _method_", "_method_"),
            ("Assert: _value_ is *undefined*.", "Assert: _value_ is *null*."),
            ("[[ResourceValue]]: *undefined*", "[[ResourceValue]]: _value_"),
            ("[[Kind]]: ~async-dispose~", "[[Kind]]: ~sync-dispose~"),
            ("return ~unused~.", "return *undefined*."),
            ("? GetDisposeMethod(_value_, _kind_)", "! GetDisposeMethod(_value_, _kind_)"),
            ("If _method_ is *undefined*, throw", "If _method_ is not *undefined*, throw"),
            ("Append _resource_ to", "Append _value_ to"),
            ("If _value_ is not an Object", "If _value_ is an Object"),
            ("%Symbol.asyncDispose%", "%Symbol.iterator%"),
            ("? GetMethod(_value_", "! GetMethod(_value_"),
            ("return _asyncMethod_.", "return _value_."),
            ("captures _syncMethod_", "captures _asyncMethod_"),
            ("! NewPromiseCapability(%Promise%)", "! NewPromiseCapability(_value_)"),
            ("Completion(Call(_syncMethod_, _obj_))", "Completion(Call(_syncMethod_, _value_))"),
            ("IfAbruptRejectPromise(_result_", "IfAbruptRejectPromise(_value_"),
            ("« *undefined* »", "« _result_ »"),
            ('0, *""*, « »', '0, *"name"*, « »'),
            ("IfAbruptRejectPromise(_value_, _capability_)", "IfAbruptRejectPromise(_capability_, _value_)"),
            ("Perform ? Call(_capability_.[[Reject]]", "Perform ! Call(_capability_.[[Reject]]"),
            ("« _value_.[[Value]] »", "« _value_ »"),
            ("Return _capability_.[[Promise]].", "Return _value_."),
            ("Set _value_ to ! _value_.", "Set _value_ to ? _value_."),
        ):
            with self.subTest(old=old):
                self.assertIn(old, text)
                with self.assertRaises(ValueError):
                    registration.plan(text.replace(old, wrong))

    def test_lookup_keys_and_builtin_length_drive_translation(self):
        text = disposal.snapshot()
        plan = registration.plan(text)
        for prefix, name, before, after in (
            ("return ? GetMethod", "sync", "dispose", "asyncDispose"),
            ("_asyncMethod_ be ? GetMethod", "first", "asyncDispose", "dispose"),
            ("_syncMethod_ be ? GetMethod", "fallback", "dispose", "asyncDispose"),
        ):
            start = prefix + "(_value_, %Symbol."
            changed = registration.plan(text.replace(start + before, start + after))
            self.assertEqual(changed, replace(plan, **{name: registration.SYMBOLS[after]}))
            self.assertNotEqual(registration.render(changed), registration.render(plan))
        changed = registration.plan(text.replace("CreateBuiltinFunction(_closure_, 0", "CreateBuiltinFunction(_closure_, 1"))
        self.assertIn("Arg::anonymous(rt, id, 1)", registration.render(changed))
        self.assertIn("Arity(1)", registration.render(changed))

    def test_independent_registration_equations(self):
        keys = {"absent": "TypeError", "primitive": "TypeError", "sync": "dispose",
                "first": "async_dispose", "fallback": "dispose", "arity": 0}

        def fill(p):
            if isinstance(p, tree_patterns.Choice):
                return next(part for part, value in p.cases if value == keys[p.label])
            if isinstance(p, dict):
                return {k: fill(v) for k, v in p.items()}
            if isinstance(p, list):
                return list(map(fill, p))
            return p

        z = registration_tree
        algos = [{"head": head, "body": fill(body())}
                 for head, body in ((z.ADD, z.add), (z.GET, z.get), (z.REJECT, z.reject))]
        self.assertEqual(z.project(*algos), keys)
        proof = z.equations(*algos)
        self.assertIn("cap.reject", proof)
        data = json.dumps(algos)
        for old, new in (("Optional", "Normal"), ("DisposableResource Record", "Property Descriptor"),
                         ("AppendStep", "PrependStep"), ("ThisLiteral", "NullLiteral"),
                         ('"captured": [', '"captured": [{}, '), ('"n": 0', '"n": false'),
                         ("IfAbruptRejectPromise", "IfAbruptCloseIterator"), ("Reject", "Resolve"),
                         ('"check": true', '"check": false')):
            with self.subTest(old=old):
                self.assertIn(old, data)
                with self.assertRaises(ValueError):
                    z.equations(*json.loads(data.replace(old, new, 1)))
        other = data.replace('"sym": "asyncDispose"', '"sym": "dispose"')
        self.assertNotIn("c.keys.async_dispose", z.equations(*json.loads(other)))


class DisposalSourceTests(unittest.TestCase):
    def test_declarations_register_the_value_at_the_resolved_base_before_writing(self):
        model = resource_declaration
        text = disposal.snapshot()
        rules = model.rules(text)
        self.assertEqual(model.render(rules), model.OUTPUT.read_text())
        self.assertIn("plain_value(q, id", model.comparison(text))
        indexed = {r.name: r for r in rules}
        init = indexed["draft_value_binding"]
        for rule in rules:
            for i in range(len(rule.steps)):
                with self.subTest(rule=rule.name, removed=i + 1), self.assertRaises(ValueError):
                    model.definition(replace(rule, steps=rule.steps[:i] + rule.steps[i + 1:]))
        for name, i, a, b in (
            ("using_declaration", 1, "~sync-dispose~", "~async-dispose~"),
            ("await_using_declaration", 1, "~async-dispose~", "~normal~"),
            ("draft_comma_binding", 1, "the derived ", ""),
            ("draft_bare_binding", 1, "~normal~", "~sync-dispose~"),
            ("draft_pattern_binding", 1, "~normal~", "~async-dispose~"),
            ("draft_value_binding", 8, "is not", "is"),
            ("draft_value_binding", 9, "false", "true"),
            ("draft_value_binding", 10, "_lhs_", "_rhs_"),
            ("draft_value_binding", 11, "Declarative", "Object"),
            ("draft_value_binding", 12, "_base_", "_lhs_"),
            ("draft_value_binding", 12, "_value_, _kind_", "_kind_, _value_"),
            ("draft_value_binding", 13, "?", "!"),
            ("draft_value_binding", 14, "unused", "empty"),
        ):
            rule = indexed[name]
            lines = list(rule.steps)
            self.assertIn(a, lines[i - 1])
            lines[i - 1] = lines[i - 1].replace(a, b)
            with self.subTest(name=name, change=b), self.assertRaises(ValueError):
                model.definition(replace(rule, steps=tuple(lines)))
        lines = list(init.steps)
        lines[11], lines[12] = lines[12], lines[11]
        with self.assertRaises(ValueError):
            model.definition(replace(init, steps=tuple(lines)))
        self.assertEqual(model.render(model.rules(text.replace("_kind_", "_hint_"))), model.OUTPUT.read_text())

    def test_grammar_and_early_errors_constrain_the_draft_entry_points(self):
        text = disposal.snapshot()
        for old, wrong in (
            ("[+Pattern] BindingPattern", "BindingPattern"),
            ("[+Await] AwaitUsingDeclaration", "AwaitUsingDeclaration"),
            ("`await` [no LineTerminator here] `using`", "`await` `using`"),
            ("+Await, ~Pattern", "+Await, +Pattern"),
            ("| must cover an |AwaitUsingDeclarationHead|", "| must cover an |Identifier|"),
            ("BindingEvaluation (", "Evaluation ("),
            ("_kind_: ~normal~, ~sync-dispose~", "_kind_: ~normal~, ~async-dispose~"),
            ("UsingDeclaration : `using` BindingList `;`", "UsingDeclaration : `using` LexicalBinding `;`"),
        ):
            self.assertIn(old, text)
            with self.subTest(old=old), self.assertRaises(ValueError):
                resource_declaration.comparison(text.replace(old, wrong))
        for g, answer in ((bound_grammar, "the BoundNames of |BindingList|"), (constant_grammar, "*true*")):
            section = clauses(text, [g.CLAUSE])[g.CLAUSE]
            wrong = section.replace(f"Return {answer}.", "Return *false*.")
            with self.subTest(op=g.OP), self.assertRaises(ValueError):
                resource_declaration.rules(text.replace(section, wrong))

    def test_draft_correction_targets_the_binding_production_and_nested_step(self):
        source = disposal.snapshot()
        init, = (r for r in resource_declaration.rules(source) if r.name == "draft_value_binding")
        line = init.steps[11]
        fix = Correction(init.clause, init.production, line.replace("_base_", "_lhs_"), line,
                         "Use the resolved base's private stack.", (5, 4))
        wrong = source.replace(fix.after, fix.before)
        with self.assertRaises(ValueError):
            disposal.translate(wrong)
        files, index = disposal.translate(wrong, [fix])
        self.assertEqual(files[resource_declaration.OUTPUT].split("\n", 1)[1], resource_declaration.OUTPUT.read_text())
        trace = disposal.explain(index, init.name)
        self.assertIn("spec.html:21858  5.4", trace)
        self.assertIn(fix.reason, trace)
        self.assertIn("Declaration::draft_value_binding", trace)
        self.assertNotIn("using_declaration", trace)
        with self.assertRaises(ValueError):
            disposal.translate(source, [fix])
        with self.assertRaises(ValueError):
            disposal.translate(wrong, [replace(fix, production="LexicalBinding : BindingIdentifier")])

    def test_draft_binding_trees_keep_the_derived_child_and_every_argument(self):
        model, tree = resource_declaration, resource_declaration_tree
        grammar = "\n\n".join(model.heading(n) + "\n" + "\n".join("  " + rhs for rhs in rows)
                               for n, rows in model.SHAPES.items())
        targets = tree.targets(grammar)
        self.assertEqual(targets["LexicalBinding : BindingIdentifier Initializer"].target,
                         "LexicalBinding[0,1].BindingEvaluation")
        with self.assertRaises(ValueError):
            tree.targets(grammar.replace("[+Pattern]", "[~Pattern]"))
        kinds = {"draft_lexical": "normal", "using_declaration": "sync-dispose",
                 "await_using_declaration": "async-dispose"}
        for r in model.rules(disposal.snapshot()):
            alt = targets[r.production]
            body = tree.wrapper(kinds[r.name]) if r.name in kinds else tree.binding(r.name)
            obj = {"head": tree.header(alt), "body": body}
            self.assertIn("theorem tree_", tree.witness(r, alt, obj))
            for old, new in (('"isStatic": false', '"isStatic": true'), ("derived", "enclosing"),
                             ('"check": true', '"check": false'), ("DisposableResourceStack", "OuterEnv"),
                             ('"name": "value"', '"name": "rhs"'), ("Declarative Environment", "Object Environment"),
                             ('"name": "sync-dispose"', '"name": "async-dispose"'), ('"idx": 0', '"idx": 1')):
                data = json.dumps(obj)
                if old in data:
                    with self.subTest(rule=r.name, before=old), self.assertRaises(ValueError):
                        tree.witness(r, alt, json.loads(data.replace(old, new, 1)))

    def test_disposal_must_run_on_the_local_stack_before_restoring_the_outer_handle(self):
        text = disposal.snapshot()
        env, block = disposal.block_rules(text)
        self.assertEqual(disposal.render_block(env, block), disposal.BLOCKS.read_text())
        self.assertIn("release_agrees", statement_model.compare_resources(block))
        self.assertEqual(statement_model.block(block, resources=True).unwrap[8].origins, (6,))
        for i, old, wrong in ((5, "_blockEnv_", "_oldEnv_"), (5, "DisposableResourceStack", "OuterEnv"),
                              (5, "Completion(", "? "), (5, ", _blockValue_", ", _blockEnv_"),
                              (6, "_oldEnv_", "_blockEnv_"), (7, "?", "!")):
            lines = list(block.steps)
            self.assertIn(old, lines[i])
            lines[i] = lines[i].replace(old, wrong)
            with self.subTest(old=old), self.assertRaises(ValueError):
                statement_model.compare_resources(replace(block, steps=tuple(lines)))
        lines = list(block.steps)
        lines[5], lines[6] = lines[6], lines[5]
        with self.assertRaises(ValueError):
            statement_model.compare_resources(replace(block, steps=tuple(lines)))
        with self.assertRaises(ValueError):
            disposal.render_block(replace(env, steps=env.steps[:2] + env.steps[3:]), block)

    def test_draft_block_tree_requires_the_capture_slot_and_nonempty_production(self):
        t = tree_patterns
        arg = ("outerEnv", "an Environment Record or *null*", "Normal")
        env = {"head": registration_tree.header("NewDeclarativeEnvironment", [arg],
                                                 "a Declarative Environment Record"),
               "body": disposal_tree.environment()}
        target = t.node("Target", lhsName="Block", idx=0, subIdx=1)
        block = {"head": t.node("SyntaxDirectedOperationHead", target=target, methodName="Evaluation",
                                isStatic=False, withParams=[], retTy="unknown"),
                 "body": statement_tree.block(resources=True)}
        grammar = "Block[Yield, Await] :\n  `{` StatementList[?Yield, ?Await]? `}`\n\n"
        self.assertIn("draft_tree_block", disposal_tree.block_equations(env, block, grammar))
        for tree, old, wrong in ((env, "OuterEnv", "Environment"), (env, "EmptyList", "LiteralSyntax"),
                                 (block, "DisposableResourceStack", "OuterEnv"),
                                 (block, "DisposeResources", "Call"), (block, '"subIdx": 1', '"subIdx": 0'),
                                 (block, "Completion", "NormalCompletion")):
            data = json.dumps(tree)
            self.assertIn(old, data)
            changed = json.loads(data.replace(old, wrong, 1))
            with self.subTest(old=old), self.assertRaises(ValueError):
                if tree is env:
                    disposal_tree.block_equations(changed, block, grammar)
                else:
                    disposal_tree.block_equations(env, changed, grammar)

    def test_draft_locations_reach_the_source_and_generated_definitions(self):
        text = disposal.snapshot()
        files, index = disposal.translate(text)
        paths = (disposal.OUTPUT, registration.OUTPUT, disposal.BLOCKS, resource_declaration.OUTPUT)
        self.assertEqual(files, {p: p.read_text() for p in paths})
        self.assertEqual(index["revision"], draft.REVISION)
        rules = {rule["name"]: rule for rule in index["rules"]}
        self.assertEqual({key: len(v["steps"]) for key, v in rules.items()},
                         {"DisposeResources": 33, "AddDisposableResource": 13,
                          "GetDisposeMethod": 16, "IfAbruptRejectPromise": 5,
                          "NewDeclarativeEnvironment": 4, "block": 8, "draft_lexical": 2,
                          "using_declaration": 2, "await_using_declaration": 2, "draft_comma_binding": 2,
                          "draft_bare_binding": 4, "draft_value_binding": 14, "draft_pattern_binding": 5})
        lines = text.splitlines()
        for rule in rules.values():
            seen = set()
            for step in rule["steps"]:
                self.assertNotIn(step["path"], seen)
                seen.add(step["path"])
                i, j = step["columns"]
                self.assertEqual(lines[step["line"] - 1][i - 1:j - 1], step["text"])
                out = step["generated"]
                target = files[DIRECTORY / out["file"]].splitlines()[out["line"] - 1]
                self.assertRegex(target, r"^    fn " + out["name"].split("::")[1] + r"\b")
        fields = next(s for s in rules["DisposeResources"]["steps"] if s["path"] == (4, 5, 3, 1, 4))
        self.assertEqual((fields["upstream"], fields["generated"]["name"]), (7348, "Disposal::fields"))
        trace = disposal.explain(index, "GetDisposeMethod")
        self.assertIn("spec.html:7304  6  Let _syncMethod_", trace)
        self.assertNotIn("Registration::add", trace)
        with self.assertRaisesRegex(ValueError, "unknown operation"):
            disposal.explain(index, "GetMethod")

    def test_independent_edits_on_a_nested_step_and_a_shorthand(self):
        text = disposal.snapshot()
        before = "    1. Set _needsAwait_ to *false*."
        call = "  1. Perform ? Call(_capability_.[[Reject]], *undefined*, « _value_.[[Value]] »)."
        skip = Correction(disposal.DISPOSE, "", before.replace("false", "true"), before,
                          "Clear the pending wait after the barrier.", (4, 4, 2))
        reject = Correction(registration.REJECT, "", call.replace("Reject", "Resolve"), call,
                            "Reject the promise on abrupt completion.", (2, 1))
        bad = text.replace(before, skip.before).replace(call, reject.before)
        files, index = disposal.translate(bad, [skip, reject])
        self.assertEqual(disposal.translate(bad, [reject, skip]), (files, index))
        for fix in (skip, reject):
            rule, = [r for r in index["rules"] if r["clause"] == fix.clause]
            step, = [s for s in rule["steps"] if "corrected" in s]
            self.assertEqual((step["text"], step["corrected"], step["path"]), (fix.before, fix.after, fix.path))
            self.assertEqual(step["reason"], fix.reason)
            out = step["generated"]
            code = files[DIRECTORY / out["file"]]
            self.assertIn(fix.reason, code)
            self.assertIn(out["name"].split("::")[1], code.splitlines()[out["line"] - 1])
            self.assertEqual(code.split("\n", 1)[1], (DIRECTORY / out["file"]).read_text())
            self.assertIn(fix.reason, disposal.explain(index))
        with self.assertRaisesRegex(ValueError, "ambiguous"):
            disposal.translate(bad, [replace(skip, path=None), reject])
        with self.assertRaisesRegex(ValueError, "stale"):
            disposal.translate(text, [skip, reject])
        with self.assertRaisesRegex(ValueError, "conflicting"):
            disposal.translate(bad, [skip, reject, skip])
        for wrong in (replace(skip, after="    1. Unparsed step."), replace(skip, reason=""),
                      replace(skip, reason="a reason\nfn extra"), replace(skip, path=(4, 5, 2))):
            with self.subTest(wrong=wrong), self.assertRaises(ValueError):
                disposal.translate(bad, [wrong, reject])


class ModuleExitTests(unittest.TestCase):
    def test_module_patch_and_provenance(self):
        a = module_exit
        text = a.snapshot()
        files, draft, candidate = a.translate(text)
        self.assertEqual(files, {p: p.read_text() for p in (a.OUTPUT, a.PROPOSAL)})
        self.assertEqual(a.lower(text), a.Plan("false", "UseParseNode"))
        self.assertEqual(a.lower(files[a.PROPOSAL]), a.Plan("false", "UseCleanupClosure"))
        self.assertEqual((draft["revision"], candidate["revision"]), (a.draft.REVISION, a.MODULE.head))
        for index, n, line, fn in ((draft, 21, 29049, "as_written"), (candidate, 24, 29262, "proposed")):
            source = (DIRECTORY / index["source"]).read_text().splitlines()
            steps = [s for r in index["rules"] for s in r["steps"]]
            self.assertEqual(len(steps), n)
            for step in steps:
                left, right = step["columns"]
                self.assertEqual(source[step["line"] - 1][left - 1:right - 1], step["text"])
                generated = step["generated"]
                name = generated["name"].removeprefix("Module::")
                self.assertIn("fn " + name, files[a.OUTPUT].splitlines()[generated["line"] - 1])
            changed, = [s for s in steps if s["upstream"] == line]
            self.assertEqual((changed["path"], changed["generated"]["name"]), ((4, 2), "Module::" + fn))
        self.assertIn("4.2.2  Return ? DisposeResources", draft_steps.explain(candidate, "ExecuteModule"))
        self.assertNotIn("4.2.2", draft_steps.explain(draft, "ExecuteModule"))
        with self.assertRaisesRegex(ValueError, "changed"):
            a.MODULE.sides(a.MODULE.path.read_bytes().replace(b"DisposeResources", b"Dispose"))
        for changed in (text + text, files[a.PROPOSAL], text.replace("[[HasTLA]]", "[[Async]]")):
            with self.assertRaises(ValueError):
                a.proposal(changed)
        with self.assertRaisesRegex(ValueError, "expected spec.html"):
            a.check_patch(text.encode(), files[a.PROPOSAL].encode())

    def test_module_exit_checks_receiver_context_and_both_disposals(self):
        a = module_exit
        text = a.snapshot()
        for page in (text, a.proposal(text)):
            renamed = page
            for local in ("module", "capability", "result", "env", "envRecord", "outerEnv", "moduleContext", "closure"):
                renamed = renamed.replace(f"_{local}_", f"_{local}2_")
            self.assertEqual(a.lower(page), a.lower(renamed))
            self.assertEqual(a.lower(page.replace("is *false*", "is *true*")).sync, "true")
            for rule in a.rules(page):
                for i in range(len(rule.steps)):
                    lines = page.splitlines(keepends=True)
                    del lines[rule.line(i) - 1]
                    with self.subTest(step=i, rule=rule.name), self.assertRaises(ValueError):
                        a.lower("".join(lines))
            for old, new in (
                ("a Global Environment Record", "an Environment Record"),
                ("_envRecord_.[[OuterEnv]]", "_envRecord_.[[Environment]]"),
                ("a new empty List", "an empty List"),
                ("a Source Text Module Record", "a Cyclic Module Record"),
                ("Record _module_", "Record _capability_"),
                ("optional _capability_", "_capability_"),
                ("has been linked", "has been parsed"),
                ("_capability_ is not present", "_capability_ is present"),
                ("Push _moduleContext_", "Push _module_"),
                ("_env_.[[DisposableResourceStack]]", "_module_.[[DisposableResourceStack]]"),
                ("to Completion(DisposeResources", "to ? Completion(DisposeResources"),
                ("Suspend _moduleContext_", "Suspend _env_"),
                ("Return ? _result_", "Return ! _result_"),
                ("AsyncBlockStart(_capability_", "AsyncBlockStart(_module_"),
            ):
                self.assertIn(old, page)
                with self.subTest(old=old), self.assertRaises(ValueError):
                    a.lower(page.replace(old, new, 1))
        for old, new in (
            ("captures _module_", "captures _moduleContext_"),
            ("Return ? DisposeResources", "Return ! DisposeResources"),
            ("_module_.[[Environment]].[[DisposableResourceStack]]", "_env_.[[DisposableResourceStack]]"),
            ("_closure_, _moduleContext_", "_module_.[[ECMAScriptCode]], _moduleContext_"),
            ("with no parameters", "with parameters (_arg_)"),
        ):
            self.assertIn(old, page)
            with self.subTest(old=old), self.assertRaises(ValueError):
                a.lower(page.replace(old, new, 1))

    def test_module_exit_independent_branches(self):
        tree = module_exit_tree
        for closure, tag in [(False, "UseParseNode"), (True, "UseCleanupClosure")]:
            body = tree.execute(closure)
            condition = body["BlockStep"]["block"]["StepBlock"]["steps"][2]["SubStep"]["step"]["IfStep"]["cond"]
            condition["IsAreCondition"]["right"] = [tree_patterns.FALSE]
            obj = {"head": tree.header(), "body": body}
            raw = json.dumps(obj)
            self.assertEqual(tree.plan(obj), ("false", tag))
            for old, wrong in (
                ("Optional", "Normal"), ("Source Text Module", "Cyclic Module"), ("has been linked", "is new"),
                ('"name": "HasTLA"', '"name": "Context"'), ('"remove": true', '"remove": false'),
                ("ResumeTopContextStep", "PushContextStep"), ("AsyncBlockStart", "AsyncFunctionStart"),
                ('"check": true', '"check": false'), ("DisposableResourceStack", "Environment"),
            ):
                self.assertIn(old, raw)
                with self.subTest(old=old), self.assertRaises(ValueError):
                    tree.plan(json.loads(raw.replace(old, wrong)))
            if closure:
                with self.assertRaises(ValueError):
                    tree.plan(json.loads(raw.replace('"captured"', '"unbound"')))


class AsyncTests(unittest.TestCase):
    def test_pinned_async_source_and_alternate_protocol(self):
        a = async_context
        text = a.snapshot()
        output, index = a.translate(text)
        amended, diff = a.translate(text, amended=True)
        self.assertEqual(output, {path: path.read_text() for path in (a.OUTPUT, a.RESOLUTION)})
        self.assertEqual(output, amended)
        self.assertEqual(len(index["rules"]), 10)
        steps = [step for r in index["rules"] for step in r["steps"]]
        self.assertEqual(len(steps), 68)
        for step in steps:
            self.assertNotIn("corrected", step)
            left, right = step["columns"]
            self.assertEqual(text.splitlines()[step["line"] - 1][left - 1:right - 1], step["text"])
            generated = step["generated"]
            line = (DIRECTORY / generated["file"]).read_text().splitlines()[generated["line"] - 1]
            self.assertIn("fn " + generated["name"].split("::")[-1], line)
        self.assertFalse(any("signature" in r for r in index["rules"]))
        signature, = [r for r in diff["rules"] if "signature" in r]
        self.assertEqual(signature["name"], "RunCallerContext")
        self.assertIn(a.WIDEN, signature["signature"]["after"])
        sent, = [s for r in diff["rules"] for s in r["steps"] if "corrected" in s]
        self.assertEqual((sent["path"], sent["upstream"], sent["corrected"]), ((8,), 52534, a.EDIT.after))
        trace = draft_steps.explain(diff)
        self.assertIn("Async::amended", trace)
        self.assertEqual(trace.count(a.REASON), 2)
        with self.assertRaisesRegex(ValueError, "expected spec.html"):
            a.snapshot(text.encode())
        with self.assertRaisesRegex(ValueError, "stale"):
            a.translate(text.replace(a.EDIT.before, a.EDIT.after))

    def test_async_names_and_captures(self):
        a = async_context
        text = a.snapshot()
        renamed = text
        for name in ("arg", "value", "resolution", "resolutionCtor", "promiseCapability", "asyncBody",
                     "genContext", "closure", "result", "onRejected", "asyncContext", "reason", "rejectedClosure"):
            renamed = renamed.replace(f"_{name}_", f"_{name}2_")
        self.assertEqual(a.translate(text)[0], a.translate(renamed)[0])
        for old, new in (
            ("as the result of the operation", "as the input of the operation"),
            ("Suspend _callerContext_", "Suspend _context_"),
            ("_value_: an ECMAScript language value or ~empty~", "_value_: an ECMAScript language value"),
            ("Resume _callerContext_, passing NormalCompletion(_value_)", "Resume _genContext_, passing NormalCompletion(_value_)"),
            ("_arg_ does not have", "_arg_ has"),
            ("? Get(_resolution_", "! Get(_resolution_"),
            ("SameValue(_resolutionCtor_, _ctor_)", "SameValue(_resolutionCtor_, _resolution_)"),
            ("« _resolution_ »", "« _ctor_ »"),
            ("captures _promiseCapability_ and _asyncBody_", "captures _promiseCapability_ and _asyncContext_"),
            ("Completion(_asyncBody_())", "Completion(_asyncBody_(_result_))"),
            ("Let _result_ be Completion(_asyncBody_())", "Let _other_ be Completion(_asyncBody_())"),
            ("Remove _acAsyncContext_", "Remove _asyncContext_"),
            ("is a throw completion.", "is a return completion."),
            ("! RunSuspendedContext", "? RunSuspendedContext"),
            ("_result_ is ~unused~.", "_result_ is ~empty~."),
            ("? PromiseResolve", "! PromiseResolve"),
            ("(_reason_) that captures", "(_asyncContext_) that captures"),
            ("ThrowCompletion(_reason_)", "ThrowCompletion(_value_)"),
            ("_rejectedClosure_, 1", "_rejectedClosure_, 0"),
            ("_onFulfilled_, _onRejected_)", "_onFulfilled_, _onFulfilled_)"),
            ("? Evaluation of |UnaryExpression|", "! Evaluation of |UnaryExpression|"),
            ("? GetValue(_exprRef_)", "? GetValue(_value_)"),
            ("Return ? Await(_value_)", "Return Await(_value_)"),
        ):
            self.assertIn(old, text)
            with self.subTest(old=old), self.assertRaises(ValueError):
                a.translate(text.replace(old, new, 1))

    def test_async_all_steps_are_consumed(self):
        a = async_context
        text = a.snapshot()
        for rule in a.rules(text):
            for i in range(len(rule.steps)):
                lines = text.splitlines(keepends=True)
                del lines[rule.line(i) - 1]
                with self.subTest(rule=rule.label, i=i), self.assertRaises(ValueError):
                    a.translate("".join(lines))

    def test_async_trees_check_captures_arguments_and_transfers(self):
        picks = {"implicit": "resolve", "explicit": "resolve", "failure": "reject",
                 "onFulfilled": "Normal", "onRejected": "Throw", "handoff": "None"}

        def fill(p):
            if isinstance(p, tree_patterns.Choice):
                value, = [entry for entry, result in p.cases if result == picks[p.label]]
                return value
            if isinstance(p, dict):
                return {k: fill(v) for k, v in p.items()}
            if isinstance(p, list):
                return list(map(fill, p))
            return p

        observations = {}
        for name, pattern in async_tree.PATTERNS.items():
            observations.update(tree_patterns.project(fill(pattern()), pattern()))
        self.assertEqual(picks, observations)
        witness = async_tree.equations(observations)
        self.assertIn("cap.reject, e", witness)
        self.assertIn("normal(Some(x))", witness)
        for pattern, old, wrong in (
            (async_tree.start, '"check": false', '"check": true'),
            (async_tree.start, "step-asyncblockstart-return-undefined", "moved"),
            (async_tree.start, "never reached", "reached"),
            (async_tree.suspended, '"remove": false', '"remove": true'),
            (async_tree.caller, "NormalCompletion(_value_)", "NormalCompletion(~unused~)"),
            (async_tree.brand, "PromiseState", "PromiseResult"),
            (async_tree.resolve, '"constructor"', '"then"'),
            (async_tree.wait, "asyncContext", "other"),
            (async_tree.wait, '"n": 1', '"n": 2'),
            (async_tree.wait, "PerformPromiseThen", "Call"),
            (async_tree.expression, "GetValue", "Get"),
            (async_tree.cover, "AwaitExpression", "UnaryExpression"),
        ):
            raw = json.dumps(fill(pattern()))
            self.assertIn(old, raw)
            with self.subTest(old=old), self.assertRaises(ValueError):
                tree_patterns.project(json.loads(raw.replace(old, wrong, 1)), pattern())
        raw = json.dumps(fill(async_tree.wait())).replace('"name": "empty"', '"name": "unused"')
        changed = tree_patterns.project(json.loads(raw), async_tree.wait())
        self.assertEqual(changed["handoff"], "Some(UnusedReply)")
        self.assertNotEqual(witness, async_tree.equations({**observations, **changed}))

    def test_async_reader_preserves_variations(self):
        a = async_context
        text = a.snapshot()
        copied = a.translate(text.replace('_onFulfilled_, _onRejected_)', '_onRejected_, _onFulfilled_)')
                             .replace('[[Reject]]', '[[Resolve]]').replace('*"constructor"*', '*"other"*'))[0]
        for code in ("λ v => thrown(v)", "λ e => normal(Some(e))", "notify(rt, cap.resolve, e, t)"):
            self.assertIn(code, copied[a.OUTPUT])
        self.assertIn('ascii("other")', copied[a.RESOLUTION])


class DisposalTests(unittest.TestCase):
    def test_pinned_disposal_and_local_names(self):
        text = disposal.snapshot()
        loop = disposal.plan(text)
        self.assertEqual(disposal.render(loop), disposal.OUTPUT.read_text())
        self.assertEqual((loop.first, loop.second), ("error", "suppressed"))
        renamed = text
        for name in ("disposableResourceStack", "completion", "outputCompletion", "needsAwait",
                     "hasAwaited", "resource", "kind", "value", "method", "result", "error", "suppressed"):
            renamed = renamed.replace(f"_{name}_", f"_{name}2_")
        self.assertEqual(disposal.plan(renamed), loop)
        with self.assertRaisesRegex(ValueError, "expected spec.html"):
            disposal.snapshot(text.encode())

    def test_disposal_checks_order_receivers_and_failure_edges(self):
        text = disposal.snapshot()
        for old, new in (
            ("[[Kind]]\n", "[[Hint]]\n"),
            ("ordinary objects", "exotic objects"),
            ("_completion_: either", "_completion_: normally"),
            ("_hasAwaited_ be", "_needsAwait_ be"),
            ("reverse List order", "List order"),
            ("_resource_.[[ResourceValue]]", "_resource_.[[DisposeMethod]]"),
            ("_kind_ is ~sync-dispose~", "_kind_ is ~async-dispose~"),
            ("! Await(*undefined*)", "? Await(*undefined*)"),
            ("Call(_method_, _value_)", "Call(_value_, _method_)"),
            ("a normal completion and _kind_", "a throw completion and _kind_"),
            ("Await(_result_.[[Value]])", "Await(_result_)"),
            ("_outputCompletion_ is a throw", "_result_ is a throw"),
            ("*SuppressedError* object", "*Error* object"),
            ('*"error"*, _result_', '*"error"*, _suppressed_'),
            ('_error_, *"suppressed"*', '_suppressed_, *"suppressed"*'),
            ("ThrowCompletion(_error_)", "ThrowCompletion(_suppressed_)"),
            ("Assert: _kind_ is ~async-dispose~", "Assert: _kind_ is ~sync-dispose~"),
            ("Return ? _outputCompletion_.", "Return ! _outputCompletion_."),
            ("Return ? _outputCompletion_.", "Return ? _outputCompletion_.\n        1. Return ~unused~."),
        ):
            with self.subTest(old=old):
                self.assertIn(old, text)
                with self.assertRaises(ValueError):
                    disposal.plan(text.replace(old, new, 1))

    def test_disposal_reads_each_flag_and_both_names(self):
        text = disposal.snapshot()
        loop = disposal.plan(text)
        for old, field, value in (("_needsAwait_ be *false*", "needs", "true"),
                                  ("_hasAwaited_ be *false*", "awaited", "true"),
                                  ("_needsAwait_ to *false*", "after_barrier", "true"),
                                  ("_hasAwaited_ to *true*", "after_await", "false"),
                                  ("_needsAwait_ to *true*", "absent", "false")):
            with self.subTest(old=old):
                changed = text.replace(old, old.split("*")[0] + f"*{value}*")
                plan = disposal.plan(changed)
                self.assertEqual(plan, replace(loop, **{field: value}))
                self.assertNotEqual(disposal.render(plan), disposal.render(loop))
        for name, field in (("error", "first"), ("suppressed", "second")):
            plan = disposal.plan(text.replace(f'*"{name}"*', '*"other"*'))
            self.assertEqual(plan, replace(loop, **{field: "other"}))
            self.assertIn('JSString::ascii("other")', disposal.render(plan))

    def test_disposal_tree_reads_both_branches_and_checks_all_markers(self):
        # Exercise projection without requiring ESMeta in an offline test.
        # The independent comparison command reads the real extracted JSON.
        def fill(p):
            if isinstance(p, tree_patterns.Choice):
                picks = {"need": "false", "wait": "false", "reset": "false", "settled": "true", "absent": "true",
                         "first": "error", "second": "suppressed"}
                value, = [entry for entry, result in p.cases if result == picks[p.label]]
                return value
            if isinstance(p, dict):
                return {key: fill(value) for key, value in p.items()}
            if isinstance(p, list):
                return list(map(fill, p))
            return p

        head = disposal_tree.header()
        body = fill(disposal_tree.tree())
        proof = disposal_tree.equations(head, body)
        self.assertIn("Progress::mk(false, false, c)", proof)
        self.assertIn('ascii("suppressed")', proof)
        with self.assertRaises(ValueError):
            disposal_tree.equations(json.loads(json.dumps(head).replace("Normal", "Optional", 1)), body)
        data = json.dumps(body)
        for old, new in (('"forward": false', '"forward": true'), ('"forward": false', '"forward": 0'),
                         ("ResourceValue", "Value"), ("DisposeMethod", "Kind"), ("sync-dispose", "async-dispose"),
                         ('"check": false', '"check": true'), ('"check": true', '"check": false'),
                         ('"Normal"', '"Throw"'), ('"Call"', '"Await"'), ('"SuppressedError"', '"Error"'),
                         ('"s": "error"', '"s": "name"'), ("ThrowCompletion", "NormalCompletion")):
            self.assertIn(old, data)
            with self.subTest(old=old), self.assertRaises(ValueError):
                disposal_tree.equations(head, json.loads(data.replace(old, new, 1)))
        wrong = json.loads(data.replace('"FalseLiteral"', '"TrueLiteral"', 1))
        self.assertIn("Progress::mk(true, false, c)", disposal_tree.equations(head, wrong))


class DescriptorTests(unittest.TestCase):
    def test_esmeta_key_traversal_rejects_changed_targets_and_order(self):
        def var(name):
            return {"Variable": {"name": name, "nt": None}}

        def ref(name):
            return {"ReferenceExpression": {"ref": var(name)}}

        def pred(neg=False, name="P"):
            return {"PredicateCondition": {"expr": ref(name), "negation": neg, "op": {"ArrayIndex": {}}}}

        def kind(tag):
            return {"TypeCheckCondition": {"expr": ref("P"), "negation": False, "ty": ["a " + tag]}}

        def other(left=kind("String"), op="And", right=pred(True)):
            return {"CompoundCondition": {"left": left, "op": {op: {}}, "right": right}}

        def loop(cond, order="ChronologicalOrder", elem="P", target="keys", **extras):
            push = {"AppendStep": {"elem": ref(elem), "ref": var(target)}}
            steps = [{"SubStep": {"directive": None, "step": push}}]
            body = {"BlockStep": {"block": {"StepBlock": {"steps": steps}}}}
            step = {"obj": var("O"), "key": var("P"), "ascending": True, "order": {order: {}},
                    "body": body, "cond": cond}
            return key_order_tree.segment({"ForEachOwnPropertyKeyStep": step | extras}, "O", "keys")

        numeric = "NumericIndexOrder"
        self.assertIn("merge_sort", loop(pred(), numeric))
        self.assertIn("! k.array_index()", loop(other()))
        self.assertIn("PropertyKey::symbol", loop(kind("Symbol")))
        for cond, kwargs in (
            (pred(), {}), (pred(True), {"order": numeric}), (pred(name="keys"), {"order": numeric}),
            (other(), {"order": numeric}), (other(op="Or"), {}), (other(right=pred()), {}),
            (other(left=kind("Symbol")), {}), (kind("String"), {}),
            (kind("Symbol"), {"order": "Other"}), (other(), {"ascending": False}),
            (other(), {"elem": "O"}), (other(), {"target": "P"}), (other(), {"key": var("keys")}),
            (other(), {"obj": var("other")}),
        ):
            with self.subTest(test=cond, changes=kwargs), self.assertRaises(ValueError):
                loop(cond, **kwargs)

    def test_esmeta_definition_requires_checked_access_and_real_operands(self):
        def var(name):
            return {"Variable": {"name": name, "nt": None}}

        def ref(name):
            return {"ReferenceExpression": {"ref": var(name)}}

        def checked(expr, check=True):
            return {"ReturnIfAbruptExpression": {"check": check, "expr": expr}}

        access = {"base": var("target"), "name": "DefineOwnProperty", "form": {"Dot": {}}, "kind": {"Field": {}}}
        method = {"access": {"Access": access}, "args": [ref("key"), ref("desc")],
                  "tag": {"AfterCall": {"c": "effects"}}}

        def invoke(m, check=True):
            write_tree.internal(checked({"InvokeMethodExpression": m}, check), "target", "key", "desc")

        invoke(method)
        with self.assertRaises(ValueError):
            invoke(method, False)
        for bad in ({"tag": {"None": {}}}, {"args": [ref("desc"), ref("key")]},
                    {"access": {"Access": access | {"base": var("other")}}},
                    {"access": {"Access": access | {"name": "Set"}}}):
            with self.subTest(change=bad), self.assertRaises(ValueError):
                invoke(method | bad)

        def lookup(raw, obj="input", op="HasProperty", check=True):
            expr = {"InvokeAbstractOperationExpression": {
                "name": op, "tag": {"None": {}}, "args": [ref(obj), {"StringLiteral": raw}]}}
            return write_tree.property_name(checked(expr, check), "HasProperty", "input")

        key = {"form": {"SyntaxLiteral": {}}, "s": "get"}
        self.assertEqual(lookup(key), "GetterKey")
        for args in ((key | {"s": "getter"},), (key | {"form": {}},), (key, "other"), (key, "input", "Get"),
                     (key, "input", "HasProperty", False)):
            with self.subTest(args=args), self.assertRaises(ValueError):
                lookup(*args)

    def test_function_order_matrix_keeps_both_the_snapshot_and_projection(self):
        p = enumeration_probes
        inputs = p.cases()
        self.assertEqual(len(inputs), 225)
        self.assertEqual(len({c.term() for c in inputs}), len(inputs))
        self.assertEqual(len({json.dumps(c.input()) for c in inputs}), len(inputs))
        case = p.Case(("name", "length", "name"), ("name", "name", "length"))
        all_keys = ["length", "name", "a"]
        expected = [["fn", 0, "fn"], all_keys, all_keys, [0, "fn", 1],
                    [["length", 0], ["name", "fn"], ["a", 1]]]
        self.assertEqual(p.proposal(case), expected)
        self.assertEqual(p.proposal(p.Case((), ())), [[], all_keys, ["a"], [1], [["a", 1]]])
        with self.assertRaises(ValueError):
            p.check(inputs[1:], {"shell": []}, False)
        for index, bad in enumerate(([True], ["unknown"], ["length", 1], ["false"], [["a"]])):
            broken = expected.copy()
            broken[index] = bad
            with self.subTest(index=index), self.assertRaises(ValueError):
                p.decode(broken)
        for bad in (expected[:-1], None, [[], [], [], None, []]):
            with self.assertRaises(ValueError):
                p.decode(bad)

    def test_function_order_equations_distinguish_every_observation(self):
        p = enumeration_probes
        case = p.Case(("name", "length"), ("name", "length"))
        observations = p.proposal(case)
        correct = [(case, p.predict(case))]
        wrong = []
        for i in range(5):
            changed = observations.copy()
            changed[i] = list(reversed(changed[i]))
            wrong.append((case, p.decode(changed)))
        with TemporaryDirectory(dir=TARGET) as tmp:
            path = Path(tmp) / "enumeration.hthr"
            probe_results.equations(p.PROBE, path, correct, wrong)
            result = probe_results.check(path)
            self.assertEqual(result.returncode, 0, result.stdout)
            for answers, diffs in ((wrong[1:2], []), (correct, correct)):
                probe_results.equations(p.PROBE, path, answers, diffs)
                self.assertIn(": error:", probe_results.check(path).stdout)

    def test_proxy_observations_cover_timing_and_key_identity(self):
        p = ownkey_probes
        rows = p.cases()
        self.assertEqual(len(rows), 337)
        self.assertEqual(len({c.term() for c in rows}), len(rows))
        self.assertEqual(len({json.dumps(c.input()) for c in rows}), len(rows))
        case = p.Case(("s", "s", "a"), at="item.2", edit="Interrupt")
        self.assertEqual(p.proposal(case)[0][0], "sentinel")
        early = p.proposal(replace(case, items=("s", "bad", "a")))[0]
        self.assertEqual(early[0], "TypeError")
        self.assertEqual(early[1][-1], ["get", 3, "1", 3])
        repeated = p.proposal(replace(case, at="Extensible"))[0]
        self.assertEqual(repeated[0], "TypeError")
        self.assertEqual(repeated[1][-1], ["get", 3, "2", 3])
        distinct = p.Case(("s", "extra"))
        self.assertEqual(p.proposal(distinct)[0][0], ["s", "extra"])
        for at, want in (("Enumerate", ["s"]), ("desc.a", "TypeError")):
            drop = p.Case(("s",), False, at=at, edit="DropName")
            self.assertEqual(p.proposal(drop)[0][0], want)
        for at, want in (("Extensible", "TypeError"), ("Enumerate", ["s"])):
            close = p.Case(("s",), at=at, edit="Close")
            self.assertEqual(p.proposal(close)[0][0], want)
        later = p.proposal(p.Case(("s",), fixed=True, at="desc.s", edit="Interrupt"))[0]
        self.assertEqual(later[0], "sentinel")
        self.assertEqual(later[1][-1], ["desc", 0, "s"])
        with self.assertRaises(ValueError):
            p.check(rows[:-1], {"shell": []}, False)

    def test_proxy_trace_decoder_rejects_unknown_events_and_identities(self):
        decode = ownkey_probes.decode
        for value, log in (("RangeError", []), (["unknown"], []), ([True], []),
                           ([], [["desc", 0, "other"]]), ([], [["get", -1, "length", 3]]),
                           ([], [["get", True, "length", 3]]), ([], [["set", 0]]),
                           ([], [["call", 2, 1, [True]]]), ([], [["call", 2, 1, 0]])):
            with self.subTest(value=value, log=log), self.assertRaises(ValueError):
                decode([value, log, True, True, False, False])
        for broken in ([], None, [[], None, True, True, False, False], [[], [], 1, True, False, False]):
            with self.assertRaises(ValueError):
                decode(broken)

    def test_proxy_equations_check_arguments_state_and_later_throws(self):
        p = ownkey_probes
        missing = p.Case(("s",), False, at="desc.a", edit="DropName")
        failed = p.Case(("a", "a", "s"), at="item.2", edit="Interrupt")
        rows = [(c, p.predict(c)) for c in (missing, failed)]
        error, log, *flags = p.proposal(missing)[0]
        alt = [["s"], log, *flags]
        wrong = [(missing, p.decode(data)) for data in
                 (alt, [error, [log[0], ["call", 2, 0, [1]], *log[2:]], *flags],
                  [error, log[:-1], *flags], [error, log, *flags[:-1], True])]
        with TemporaryDirectory(dir=TARGET) as tmp:
            path = Path(tmp) / "ownkey.hthr"
            probe_results.equations(p.PROBE, path, rows, wrong)
            result = probe_results.check(path)
            self.assertEqual(result.returncode, 0, result.stdout)
            for answers, diffs in ((wrong[:1], []), (rows, rows[:1])):
                probe_results.equations(p.PROBE, path, answers, diffs)
                self.assertIn(": error:", probe_results.check(path).stdout)

    def test_sparse_length_cases_cover_both_calls_locks_and_the_maximum(self):
        p = shrink_probes
        cases = p.cases()
        self.assertEqual(len(set(cases)), 1452)
        self.assertEqual(len({json.dumps(c.input()) for c in cases}), len(cases))
        self.assertEqual(sum(not p.propose(c)[0] for c in cases), 967)
        case = p.Case(0, 2, 1, False, False)
        self.assertEqual(case.input(), [0, 2, 1, False, False, "plain", ""])
        self.assertEqual(p.propose(case), [False, 3, False])
        self.assertEqual(p.propose(replace(case, invalid="enumerable")), [False, 7, True])
        for i in "12":
            self.assertEqual(p.propose(replace(case, effect="add" + i)), [False, 6, False])
            self.assertEqual(p.propose(replace(case, effect="lock" + i)), [False, 7, False])
            self.assertEqual(p.propose(replace(case, effect="grow" + i, n=8)), [True, 8, False])
        self.assertEqual(p.propose(replace(case, mask=8, base=p.EDGE)), [False, p.MAXIMUM, False])
        for broken in ([1, 0, False], [True, True, True], [True, 1 << 32, True], [False, 0, None], []):
            with self.assertRaises(ValueError):
                p.observation(broken)

    def test_array_observation_checks_each_result_field_even_at_maximum_length(self):
        p = shrink_probes
        case = p.Case(p.EDGE, 8, 4, False, False)
        rows = [(case, p.observation([False, p.MAXIMUM, False]))]
        changes = [(case, p.observation(row)) for row in
                   ([True, p.MAXIMUM, False], [False, p.MAXIMUM - 1, False], [False, p.MAXIMUM, True])]
        with TemporaryDirectory(dir=TARGET) as tmp:
            path = Path(tmp) / "length.hthr"
            probe_results.equations(p.PROBE, path, rows, changes)
            run = probe_results.check(path)
            self.assertEqual(run.returncode, 0, run.stdout)
            for answers, diffs in ((changes[:1], []), (rows, rows)):
                probe_results.equations(p.PROBE, path, answers, diffs)
                self.assertIn(": error:", probe_results.check(path).stdout)

    def test_descriptor_clone_profiles_and_inherited_fields(self):
        p = clone_probes
        cases = p.cases()
        self.assertEqual(len(set(cases)), 1024)
        self.assertEqual(len({json.dumps(c.input()) for c in cases}), len(cases))
        self.assertEqual(len({c.term() for c in cases}), 64)
        self.assertEqual(sum(p.predict(c) == "true" for c in cases), 624)
        c = p.Case(True, False, False, False, True, False, "undefined", False, False)
        self.assertEqual(c.input(), [True, False, False, False, True, False, "undefined", False, False])
        for variant in p.VARIANTS:
            for inherit in (False, True):
                for shadow in (False, True):
                    case = replace(c, variant=variant, shadow=shadow, inherit=inherit)
                    self.assertEqual(p.predict(case), "true")
                    self.assertEqual(p.predict(replace(case, data=False, accessor=True)), "false")
                    self.assertEqual(p.predict(replace(case, data=False, accessor=True, writable=True)), "true")
                    self.assertEqual(p.predict(replace(case, getter=False, value=True)), "false")
                    self.assertEqual(p.predict(replace(case, data=False, value=True, writable=True)), "false")
        for inputs, rows in ((cases[:-1], {"shell": []}), (cases, {}), (cases, {"shell": [0]}),
                             (cases, {"shell": [False]}), (cases, {"shell": [None]})):
            with self.assertRaises(ValueError):
                p.check(inputs, rows, False)

    def test_clone_profiles_reject_reversed_predictions(self):
        p = clone_probes
        data = p.Case(True, False, True, True, False, False, "setterOnly", True, True)
        method = replace(data, accessor=True)
        rows = [(data, "false"), (method, "true")]
        wrong = [(data, "true"), (method, "false")]
        with TemporaryDirectory(dir=TARGET) as tmp:
            path = Path(tmp) / "copy.hthr"
            probe_results.equations(p.PROBE, path, rows, wrong)
            run = probe_results.check(path)
            self.assertEqual(run.returncode, 0, run.stdout)
            for answers, diffs in ((wrong, []), (rows, rows[:1])):
                probe_results.equations(p.PROBE, path, answers, diffs)
                self.assertIn(": error:", probe_results.check(path).stdout)

    def test_key_order_probes_preserve_utf16_and_symbol_identity(self):
        p = keyorder_probes
        cases = p.cases()
        self.assertEqual(len(cases), 538)
        self.assertEqual(len(set(cases)), len(cases))
        self.assertEqual(len({c.term() for c in cases}), len(cases))
        self.assertEqual(len({json.dumps(c.input()) for c in cases}), len(cases))
        self.assertEqual(len(set(p.KEY.values())), 19)
        self.assertEqual({c.created[c.position] for c in cases if c.drop}, set(p.KEY))
        base = ("s0", "edge", "s1", "two", "word", "final_index")
        c = p.Case(base, 1, True)
        self.assertEqual(c.input(), [[0, "4294967295", 1, "2", "a", "4294967294"], 1, True])
        self.assertEqual(p.predict(c), c.decode([3, 5, 4, 1, 0, 2]))
        self.assertEqual(p.predict(replace(c, drop=False)), c.decode([3, 5, 1, 4, 0, 2]))
        self.assertEqual(p.predict(replace(c, position=0)), c.decode([3, 5, 1, 4, 2, 0]))
        self.assertEqual(p.predict(replace(c, position=3)), c.decode([3, 5, 1, 4, 0, 2]))
        special = p.Case(("zero", "low_digit", "surrogate"), 0, False)
        self.assertEqual(special.input()[0], ["0", "\u0130", "\ud800"])
        self.assertNotEqual(c.decode([3, 5, 4, 1, 2, 2]), p.predict(c))
        self.assertNotEqual(c.decode([]), p.predict(c))
        for bad in (None, 1, "0", [-1], [6], [True], [0.0], ["1"]):
            with self.subTest(result=bad), self.assertRaises(ValueError):
                c.decode(bad)
        with self.assertRaises(ValueError):
            p.check(cases[:-1], {"shell": []}, False)

    def test_key_order_rejects_wrong_permutations_and_false_disagreements(self):
        p = keyorder_probes
        c = p.Case(("s0", "s1"), 0, True)
        mixed = p.Case(("two", "edge", "s0", "final_index", "word"), 1, True)
        rows = [(c, p.predict(c)), (mixed, p.predict(mixed))]
        wrong = [(c, c.decode(row)) for row in ([0, 1], [1, 1], [])]
        with TemporaryDirectory(dir=TARGET) as tmp:
            path = Path(tmp) / "key_order.hthr"
            probe_results.equations(p.PROBE, path, rows, wrong)
            run = probe_results.check(path)
            self.assertEqual(run.returncode, 0, run.stdout)
            for answers, diffs in ((wrong[:1], []), (rows, rows[:1])):
                probe_results.equations(p.PROBE, path, answers, diffs)
                self.assertIn(": error:", probe_results.check(path).stdout)

    def test_self_definition_checks_all_small_graphs_and_identity(self):
        p = selfdefine_probes
        cases = p.cases()
        self.assertEqual(len(set(cases)), 530)
        self.assertEqual(len({c.term() for c in cases}), 530)
        self.assertEqual(len(p.graphs(cases)), 77)
        for n in range(1, 4):
            self.assertEqual(len({(c.edges, c.start) for c in cases if len(c.edges) == n}), n ** (n + 1))
        case = p.Case((1, 2, 1), 0, 4)
        self.assertEqual(case.decode([2, True, True, True]), p.predict(case))
        for bad in (None, [], [True] * 4, [-1, True, True, True], [3, True, True, True], [2, 1, True, True]):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                case.decode(bad)
        with self.assertRaises(ValueError):
            p.check(cases, {}, False)
        with self.assertRaises(ValueError):
            p.check(cases, {"shell": []}, False)
        with self.assertRaises(ValueError):
            p.check(cases[1:], {"shell": []}, False)

    def test_self_definition_proves_differences_and_rejects_a_wrong_prediction(self):
        p = selfdefine_probes
        c = p.Case((1, 2, 1), 0, 4)
        large = p.Case((*range(1, 18), 0), 0, 36)
        rows = [(c, p.predict(c)), (large, p.predict(large))]
        wrong = [(c, c.decode(r)) for r in ([1, True, True, True], [2, True, False, True])]
        with TemporaryDirectory(dir=TARGET) as tmp:
            path = Path(tmp) / "graph.hthr"
            probe_results.equations(p.PROBE, path, rows, wrong)
            run = probe_results.check(path)
            self.assertEqual(run.returncode, 0, run.stdout)
            for answers, diffs in ((wrong[:1], []), (rows, rows)):
                probe_results.equations(p.PROBE, path, answers, diffs)
                self.assertIn(": error:", probe_results.check(path).stdout)

    def test_returned_descriptors_check_identity_order_and_the_installed_property(self):
        p = lookup_probes
        cases = p.cases()
        self.assertEqual(len(set(cases)), 128)
        self.assertEqual(len({c.term() for c in cases}), 128)
        for case in cases:
            self.assertTrue(p.proof(case))
            self.assertIn("EnumerableKey", p.predict(case))
        case = p.Case(True, True, True, True, False, True, False)
        fields = [[k, ["data", v, True, True, True]] for k, v in
                  (("get", "getter"), ("set", "undefined"), ("enumerable", True), ("configurable", False))]
        slot = ["data", "null", False, True, False]
        row = [True, fields, True, slot, [[True, 0]], 0]
        self.assertEqual(case.decode(row), p.predict(case))
        for index, change in ((1, fields[::-1]), (1, fields[:-1]), (2, False), (2, "TypeError"), (3, None),
                              (3, case.record()), (3, ["data", "undefined", False, True, False])):
            with self.subTest(change=change):
                self.assertNotEqual(case.decode(row[:index] + [change] + row[index + 1:]), p.predict(case))
        for index, bad in ((0, 1), (0, False), (1, fields * 2), (1, [["extra", slot]]), (1, [["get"]]),
                           (1, None), (2, 1), (2, "RangeError"), (3, ["data", "getter", 0, False, True]),
                           (3, ["accessor", "null", "getter", True, True]), (3, ["data", "other", True, True, True]),
                           (4, []), (4, [[False, 0]]), (4, [[True, False]]), (4, [[True, 1]]), (5, False), (5, 1)):
            with self.subTest(index=index, bad=bad), self.assertRaises(ValueError):
                case.decode(row[:index] + [bad] + row[index + 1:])
        with self.assertRaises(ValueError):
            p.check(cases, {}, False)
        with self.assertRaises(ValueError):
            p.check(cases, {"shell": []}, False)
        with self.assertRaises(ValueError):
            p.check(cases[1:], {"shell": []}, False)

    def test_public_definition_observations_require_result_slot_and_receiver(self):
        p = public_define_probes
        cases = p.cases()
        self.assertEqual(len(set(cases)), 224)
        self.assertEqual(len(set(c.term() for c in cases)), len(cases))
        for case in cases:
            self.assertTrue(p.certificate(case))
            self.assertIn("Tested(DescriptorKey::key(EnumerableKey))", p.predict(case))
        empty = p.Case(True, True, ("skip",) * 6)
        data = ["data", "undef", False, False, False]
        log = [["has", k] for k in p.KEYS]
        expected = p.predict(empty)
        self.assertEqual(empty.proposal(p.answer(["yes", data, log])), expected)
        for actual in (["target", data, log], ["yes", None, log], ["yes", data, log[::-1]],
                       ["yes", ["accessor", "undef", "undef", False, False], log]):
            self.assertNotEqual(empty.proposal(p.answer(actual)), expected)
        for wrong in ([True, data, log], ["type", data], ["no", None, 1], ["yes", data, [["get", "set", 1]]],
                      ["yes", ["data", "undef", 0, False, False], log], ["yes", None, [["has", "getter"]]],
                      ["yes", ["accessor", "object", "undef", True, True], log]):
            with self.subTest(wrong=wrong), self.assertRaises(ValueError):
                p.answer(wrong)
        with self.assertRaises(ValueError):
            p.check(cases[:-1], {"shell": []}, False)
        with self.assertRaises(ValueError):
            p.check(cases, {"shell": []}, False)

    def test_ordinary_getters_install_the_next_property_before_it_is_read(self):
        p = public_define_probes
        self.assertEqual(len(set(p.pairs())), 8)
        for case in p.pairs():
            log = [["e", True, 0]] + ([["c", True, 0]] if case.install else [])
            result = "c" if case.install else "e"
            expected = p.predict_pair(case)
            slot = ["data", "undef", False, True, False]
            self.assertEqual(p.pair_result([result, log, None, True]), expected)
            for other in ([result, [], None, True], [result, log * 2, None, True],
                          ["target", log, None, True], [result, log, slot, True]):
                self.assertNotEqual(p.pair_result(other), expected)
            for wrong in ([result, log, None, False], [result, log, None, 1], [result, log],
                          [result, [[result, 1, 0]], None, True], [result, [[result, True, False]], None, True],
                          [result, [[result, False, 0]], None, True], [result, [[result, True, 1]], None, True]):
                with self.subTest(wrong=wrong), self.assertRaises(ValueError):
                    p.pair_result(wrong)

    def test_earlier_classifiers_and_attribute_schema(self):
        descriptor_editions.verify()
        first, release, draft = [descriptor_editions.snapshot(p) for p in descriptor_editions.PINS]
        for index, before, after in (
            (0, "is *undefined*, return *false*", "is *undefined*, return *true*"),
            (0, "For each field of", "For the first field of"),
            (0, "an extensible ordinary object with no own properties", "an ordinary object"),
            (1, "_Desc_.[[Get]])", "_Desc_.[[Set]])"),
            (2, 'CreateDataPropertyOrThrow(_', 'CreateDataProperty(_'),
            (1, "may not be both", "may be both"),
            (1, "it must be a function object", "it may be any object"),
            (1, "data property or accessor property", "data property"),
            (1, "Default Value", "Initial Value"),
            (1, "*false*", "*true*"),
            (1, "_like_.[[Configurable]]", "_like_.[[Enumerable]]"),
            (2, "a function object or *undefined*", "an Object or *undefined*"),
            (2, "[[Getter]]", "[[Get]]"),
            (0, "step-hasownproperty-topropertykey", "step-hasownproperty-toobject"),
            (1, "Call(_trap_, _handler_, « _target_, _P_ »)", "Call(_trap_, _handler_, « _P_, _target_ »)"),
            (1, "HasOwnProperty(_obj_, _key_)", "HasOwnProperty(_key_, _obj_)"),
            (2, "Return _propertyDesc_.[[Enumerable]]", "Return _propertyDesc_.[[Configurable]]"),
            (2, "it is a generic Property Descriptor", "it is an accessor Property Descriptor"),
        ):
            versions = [first, release, draft]
            with self.subTest(index=index, before=before):
                self.assertIn(before, versions[index])
                versions[index] = versions[index].replace(before, after, 1)
                with self.assertRaises(ValueError):
                    descriptor_editions.checked(versions)

    def test_own_predicate_tree_uses_anchors_this_and_enumerable(self):
        t = tree_patterns

        def read(first=False, receiver=None, marker="?", label="toobject", key="P",
                 effects=True, field="Enumerable", absent=t.FALSE):
            convert = t.let("P", t.op("? ToPropertyKey", t.read("V")))
            box = t.let("O", t.op(marker + " ToObject", receiver or t.node("ThisLiteral", hasArticle=False)))
            args = [(convert, "topropertykey"), (box, label)]
            if first:
                args.reverse()
            anchors = {i: "step-propertyisenumerable-" + op for i, (_, op) in enumerate(args)}
            lookup = t.method("?", "O", "GetOwnProperty", t.read(key), effects=effects)
            missing = t.guard(t.pair(t.read("d"), t.node("UndefinedLiteral")), t.returns(absent))
            body = t.steps(args[0][0], args[1][0], t.let("d", lookup), missing,
                           t.returns(t.read("d", field)), anchors=anchors)
            return display_tree.own_test(IS_ENUMERABLE, ["V"], body)

        for first in (False, True):
            code = read(first)
            self.assertEqual(code.index("vm.ops.to_object") < code.index("vm.to_property_key"), first)
            self.assertIn("cell.enumerable()", code)
        for edit in (dict(receiver=t.read("V")), dict(marker="!"), dict(label="topropertykey"),
                     dict(key="V"), dict(effects=False), dict(field="Configurable"), dict(absent=t.TRUE)):
            with self.subTest(edit=edit), self.assertRaises(ValueError):
                read(**edit)

    def test_reification_follows_three_references_in_the_tree(self):
        def variable(name):
            return {"Variable": {"name": name, "nt": None}}

        def ref(base):
            return {"ReferenceExpression": {"ref": base}}

        def step(key="get", name="Get", target="obj", source="D", check=False):
            cond = {"HasFieldCondition": {"ref": variable("D"), "negation": False, "tyOpt": None,
                                          "field": [{"FieldLiteral": {"name": "Get"}}], "form": {"Field": {}}}}
            value = {"Access": {"base": variable(source), "name": name, "kind": {"Field": {}}, "form": {"Dot": {}}}}
            literal = {"StringLiteral": {"s": key, "form": {"SyntaxLiteral": {}}}}
            op = {"InvokeAbstractOperationExpression": {"name": "CreateDataPropertyOrThrow", "tag": {"None": {}},
                                                        "args": [ref(variable(target)), literal, ref(value)]}}
            call = {"ReturnIfAbruptExpression": {"expr": op, "check": check}}
            sub = {"SubStep": {"directive": None, "step": {"PerformStep": {"expr": call}}}}
            block = {"BlockStep": {"block": {"StepBlock": {"steps": [sub]}}}}
            config = {"ElseConfig": {"newLine": True, "keyword": "else", "comma": True}}
            return {"IfStep": {"cond": cond, "thenStep": block, "elseStep": None, "elseConfig": config}}

        self.assertEqual(display_tree.insertion(step(), "D", "obj"), "GetterKey")
        for edit in (dict(key="set"), dict(name="Set"), dict(target="D"), dict(source="obj"), dict(check=True)):
            with self.subTest(edit=edit), self.assertRaises(ValueError):
                display_tree.insertion(step(**edit), "D", "obj")

    def test_has_field_is_neither_a_slot_nor_a_truth_test(self):
        var = {"Variable": {"name": "D", "nt": None}}
        field = {"FieldLiteral": {"name": "Get"}}
        test = {"ref": var, "negation": False, "field": [field], "form": {"Field": {}}, "tyOpt": None}
        self.assertEqual(descriptor_tree.present({"HasFieldCondition": test}, "D"), "Get")
        for bad in ({"form": {"InternalSlot": {}}}, {"negation": True}, {"tyOpt": "Boolean"},
                    {"ref": {"Variable": {"name": "E", "nt": None}}}, {"field": [field, field]}):
            with self.subTest(change=bad), self.assertRaises(ValueError):
                descriptor_tree.present({"HasFieldCondition": test | bad}, "D")

    def test_compatibility_has_no_writer_and_uses_an_empty_key(self):
        def ref(label):
            return {"ReferenceExpression": {"ref": {"Variable": {"name": label, "nt": None}}}}

        def call(args):
            expr = {"InvokeAbstractOperationExpression": {
                "name": "ValidateAndApplyPropertyDescriptor", "args": args, "tag": {"None": {}}}}
            return [{"ReturnStep": {"expr": expr}}]

        params = ["flag", "input", "old"]
        values = list(map(ref, params))
        none = {"UndefinedLiteral": {}}
        key = {"StringLiteral": {"s": "", "form": {"SyntaxLiteral": {}}}}
        valid = define_tree.compatible(params, call([none, key, *values]))
        self.assertIn("apply_at(None", valid[-1][-1])
        for args in ([ref("obj"), key, *values], [none, none, *values],
                     [none, key, *reversed(values)], [none, key, *values[:-1]]):
            with self.subTest(args=args), self.assertRaises(ValueError):
                define_tree.compatible(params, call(args))


class TypedViewTests(unittest.TestCase):
    def test_repeated_definition_records_both_calls_and_the_final_index(self):
        p = typed_define_probes
        rows = p.cases()
        self.assertEqual(len(rows), 156)
        self.assertEqual(len(set(c.term() for c in rows)), len(rows))
        self.assertEqual(len(set(tuple(c.input()) for c in rows)), len(rows))
        self.assertEqual(len({p.predict(c) for c in rows}), 4)
        for case in rows:
            if case.kind in p.QUIET:
                same = case.kind in ("SameFlags", "EmptyEdit")
                given = [same, same, 0, True, True]
            else:
                given = ["null" if case.abrupt else True, False, 1, True, False]
            self.assertEqual(case.proposal(p.answer(given)), p.predict(case))
            for i, other in enumerate(("other", not given[1], 1 - given[2], False, not given[4])):
                changed = given.copy()
                changed[i] = other
                self.assertNotEqual(case.proposal(p.answer(changed)), p.predict(case))
        for wrong in ([1, False, 1, True, False], ["throw", True, 1, True, False], [False] * 5,
                      [True, False, -1, True, False], [True, False, 1, 1, False], [False] * 4, "no BigInt"):
            with self.subTest(wrong=wrong), self.assertRaises(ValueError):
                p.answer(wrong)
        observed = ["no resize" if "no resize" in c.features() else p.answer([True, False, 1, True, False])
                    for c in rows]
        self.assertEqual(p.available(rows, {"shell": observed})["shell"].count(None), 48)
        observed[next(i for i, c in enumerate(rows) if "no resize" in c.features())] = "no detach"
        with self.assertRaises(ValueError):
            p.available(rows, {"shell": observed})

    def test_copied_property_observations_preserve_outcomes_and_skip_order(self):
        p = typed_copy_probes
        rows = p.cases()
        self.assertEqual(len(rows), 108)
        self.assertEqual(len(set(c.term() for c in rows)), 108)
        self.assertEqual(len(set(tuple(c.input()) for c in rows)), 108)
        expected = [True, True, True, False, True, True, True]
        observed = p.answer(expected)
        case = rows[0]
        self.assertEqual(case.proposal(observed), p.predict(case))
        for index in range(len(expected)):
            changed = expected.copy()
            changed[index] = not changed[index]
            self.assertNotEqual(case.proposal(p.answer(changed)), p.predict(case))
        for wrong in (expected[:-1], [1] + expected[1:], "no detach"):
            with self.assertRaises(ValueError):
                p.answer(wrong)
        results = [c.features()[0] if c.features() else observed for c in rows]
        answers = p.available(rows, {"shell": results})["shell"]
        self.assertEqual(answers.count(None), 75)
        both = next(i for i, c in enumerate(rows) if len(c.features()) == 2)
        results[both] = "no resize"
        with self.assertRaises(ValueError):
            p.available(rows, {"shell": results})
        with self.assertRaises(ValueError):
            p.check(rows, {}, False)

    def test_reflect_probes_separate_absence_identity_and_creation(self):
        p = reflect_id_probes
        rows = p.cases()
        self.assertEqual(len(rows), 132)
        self.assertEqual(len(set(c.term() for c in rows)), len(rows))
        self.assertEqual(len(set(tuple(c.input()) for c in rows)), len(rows))
        self.assertEqual(sum(c.same() for c in rows), 24)
        lookup = {c.other: p.predict(c) for c in rows}
        self.assertIn("Err(Object(ticket(", lookup["omitted"])
        self.assertEqual(lookup["self"], lookup["omitted"])
        self.assertEqual(lookup["absentValue"], "Some((false, false, true, Ok(Some(true)), false))")
        for malformed in ([1, False, True, True, False], [False, False, True, 1, False],
                          [False, False, True, "RangeError", False], [False] * 4, "no features"):
            with self.subTest(malformed=malformed), self.assertRaises(ValueError):
                p.answer(malformed)
        values = [p.answer([False, False, True, True, True])] * len(rows)
        results = ["no resize" if c.kind in ("shrunk", "tracking") else v for c, v in zip(rows, values, strict=True)]
        mapped = p.observations(rows, {"shell": results})["shell"]
        self.assertEqual(mapped.count(None), 44)
        self.assertIn("true))", mapped[0])
        self.assertNotEqual(mapped[0], lookup["absentValue"])
        for wrong in (values[1:], ["no shared"] + values[1:], values[:-1] + ["no detach"]):
            with self.assertRaises(ValueError):
                p.observations(rows, {"shell": wrong})
        with self.assertRaises(ValueError):
            p.observations(rows, {})

    def test_receiver_fixture_keeps_truth_conversion_and_creation_separate(self):
        p = typed_receiver_probes
        rows = p.cases()
        self.assertEqual(len(rows), 16)
        self.assertEqual(len({c.term() for c in rows}), len(rows))
        self.assertEqual(len({tuple(c.input()) for c in rows}), len(rows))
        self.assertEqual({c.key for c in rows}, {"0", "-0"})
        self.assertEqual({p.predict(c) for c in rows}, {"(Ok(Some(true)), 0, false)"})
        alternatives = ([True, 0, True], [False, 0, False], [True, 1, False], ["throw null", 1, False])
        self.assertEqual(len({p.answer(row) for row in alternatives} | {p.predict(rows[0])}), 5)
        for wrong in ([1, 0, False], [True, False, False], [True, 0, 1], [True, 0],
                      ["TypeError", 1, False], [True, -1, False]):
            with self.subTest(wrong=wrong), self.assertRaises(ValueError):
                p.answer(wrong)

    def test_reflect_tree_requires_the_effectful_internal_method(self):
        from unittest.mock import patch

        def name(v):
            return {"Variable": {"name": v, "nt": None}}

        def arg(v):
            return {"ReferenceExpression": {"ref": name(v)}}

        cond = {"negation": True, "ty": ["an Object"], "expr": arg("target")}
        guard = {"IfStep": {"cond": {"TypeCheckCondition": cond}, "thenStep": {"ThrowStep": {"name": "TypeError"}},
                            "elseStep": None}}
        self.assertEqual(reflect_tree.object_guard(guard, "target"), "TypeError")
        cond["negation"] = False
        with self.assertRaises(ValueError):
            reflect_tree.object_guard(guard, "target")
        args = ["key", "V", "receiver"]
        access = {"name": "Set", "kind": {"Field": {}}, "form": {"Dot": {}}, "base": name("target")}
        call = {"access": {"Access": access}, "args": list(map(arg, args)), "tag": {"AfterCall": {"c": "effects"}}}
        expr = {"expr": {"InvokeMethodExpression": call}, "check": True}
        tail = {"ReturnStep": {"expr": {"ReturnIfAbruptExpression": expr}}}
        reflect_tree.dispatch(tail, "target", "Set", args)
        for obj, field, wrong in ((expr, "check", False), (call, "tag", {"None": {}}),
                                  (access, "base", name("receiver")), (access, "name", "Get"),
                                  (call, "args", list(map(arg, ["key", "receiver", "V"])))):
            with self.subTest(field=field), patch.dict(obj, {field: wrong}), self.assertRaises(ValueError):
                reflect_tree.dispatch(tail, "target", "Set", args)

    def test_key_tree_distinguishes_normal_assertions_and_propagation(self):
        arg = {"ReferenceExpression": {"ref": {"Variable": {"name": "text", "nt": None}}}}
        call = {"InvokeAbstractOperationExpression": {"name": "ToNumber", "args": [arg], "tag": {"None": {}}}}
        expr = {"ReturnIfAbruptExpression": {"expr": call, "check": False}}
        typed_key_tree.normal(expr, "ToNumber", "text")
        with self.assertRaises(ValueError):
            typed_key_tree.normal(expr, "ToNumber", "value")
        expr["ReturnIfAbruptExpression"]["check"] = True
        with self.assertRaises(ValueError):
            typed_key_tree.normal(expr, "ToNumber", "text")
        for invalid in ({"TrueLiteral": {"x": 1}}, {"TrueLiteral": {}, "FalseLiteral": {}}):
            with self.assertRaises(ValueError):
                typed_key_tree.bit(invalid)

    def test_index_tree_rejects_positive_zero_and_a_reassociated_address(self):
        def ref(name):
            return {"ReferenceExpression": {"ref": {"Variable": {"name": name, "nt": None}}}}

        minus = {"NumberLiteral": {"double": -0.0}}
        same = {"IsAreCondition": {"left": [ref("index")], "negation": False, "right": [minus]}}
        less = {"BinaryCondition": {"left": ref("index"), "op": {"LessThan": {}}, "right": minus}}
        test = {"CompoundCondition": {"left": same, "op": {"Or": {}}, "right": less}}
        guard = {"IfStep": {"cond": test}}
        typed_index_tree.negative_test(guard)
        less["BinaryCondition"]["right"] = {"NumberLiteral": {"double": 0.0}}
        with self.assertRaises(ValueError):
            typed_index_tree.negative_test(guard)
        index = {"ConversionExpression": {"op": {"ToMath": {}}, "expr": ref("index")}}
        product = {"BinaryExpression": {"left": index, "op": {"Mul": {}}, "right": ref("width")}}
        address = {"BinaryExpression": {"left": product, "op": {"Add": {}}, "right": ref("start")}}
        self.assertEqual(typed_index_tree.address(address, "width", "start"),
                         "i * view.name.element_size() + view.offset")
        with self.assertRaises(ValueError):
            typed_index_tree.address(address, "start", "width")
        product["BinaryExpression"]["op"] = {"Add": {}}
        with self.assertRaises(ValueError):
            typed_index_tree.address(address, "width", "start")

    def test_element_editions_check_the_2025_conversion_branch(self):
        old, release, latest = (view_editions.snapshot(p) for p in view_editions.PINS)
        self.assertEqual(view_editions.elements(old, earlier=True), view_editions.elements(release))
        self.assertEqual(view_editions.elements(release), view_editions.elements(latest))
        with self.assertRaises(ValueError):
            view_editions.elements(old)
        with self.assertRaises(ValueError):
            view_editions.elements(release, earlier=True)

    def test_test262_indexes_have_detachment_and_realms(self):
        folders = shell_tests.GROUPS["typed-index"]
        self.assertEqual({p.rsplit("/internals/", 1)[1] for p in folders},
                         {op + suffix for op in ("Get", "Set", "HasProperty") for suffix in ("", "/BigInt")})
        self.assertTrue(set(folders) <= shell_tests.PINS.keys())
        self.assertTrue(all("detachArrayBuffer.js" in shell_tests.HELPERS[p] for p in folders))

    def test_constructor_editions_check_both_halves_of_validation(self):
        old, release, latest = (view_editions.snapshot(p) for p in view_editions.PINS)
        plans = view_editions.construction(release)
        self.assertEqual(plans, view_editions.construction(old))
        self.assertEqual(plans, view_editions.construction(latest, split=True))
        for key, before, after in (
            (TYPED_INIT, "~seq-cst~", "~unordered~"),
            (TYPED_VALIDATE, "? ValidateTypedArrayBounds", "! ValidateTypedArrayBounds"),
            (TYPED_VALIDATE, "_obj_, _order_", "_obj_, ~unordered~"),
            (TYPED_BOUNDS, "_ta_, _order_", "_ta_, ~seq-cst~"),
            (TYPED_BOUNDS, "*TypeError*", "*RangeError*"),
            (TYPED_BOUNDS, "Return _taRecord_", "Return _ta_"),
        ):
            part = clauses(latest, [key])[key]
            altered = latest.replace(part, part.replace(before, after))
            with self.subTest(key=key, changed=before):
                self.assertNotEqual(latest, altered)
                with self.assertRaises(ValueError):
                    view_editions.typed_versions(old, release, altered)

    def test_esmeta_tests_the_sign_before_subtracting(self):
        def ref(name):
            return {"ReferenceExpression": {"ref": {"Variable": {"name": name, "nt": None}}}}

        test = {"left": ref("bytes"), "op": {"LessThan": {}}, "right": {"DecimalMathValueLiteral": {"n": 0}}}
        node = {"IfStep": {"cond": {"BinaryCondition": test}}}
        fields = {"left": ref("size"), "op": {"Sub": {}}, "right": ref("start")}
        minus = {"BinaryExpression": fields}
        names = {"size": "n", "start": "i"}
        self.assertEqual(typed_create_tree.negative_difference(node, "bytes", minus, names), "n < i")
        self.assertEqual(typed_create_tree.natural(minus, names), "(n - i)")
        with self.assertRaises(ValueError):
            typed_create_tree.negative_difference(node, "size", minus, names)
        fields["op"] = {"Mul": {}}
        with self.assertRaises(ValueError):
            typed_create_tree.negative_difference(node, "bytes", minus, names)

    def test_constructor_fixtures_supply_no_internal_length_slots(self):
        p = typed_create_probes
        cases = list(p.cases())
        self.assertEqual((len(cases), len(set(cases))), (522, 522))
        self.assertEqual({c.tag for c in cases}, set(p.TAGS.values()))
        fixed = p.Case("Float64", "resize", 8, 16, p.Hook(0), p.Hook(1), 0)
        auto = replace(fixed, second=None)
        for case in (fixed, auto):
            self.assertIn(case, cases)
            self.assertNotIn("TypedView", case.term())
            self.assertNotIn("shape", case.term())
        for case, valid, calls in ((fixed, False, [4, 5]), (auto, True, [4])):
            actual = p.answer([[0, 0, 0, valid], calls, 8])
            observation = p.Observation(case, actual)
            self.assertIn("readings(0, 0, 0, " + str(valid).lower(), observation.proposal())
            self.assertIn("recorded(", "\n".join(observation.certificate()))
        for row in (([False, 0, 0, True], [], 1), ([0, 0, 0, 1], [], 1), ("TypeError", [6], None),
                    ("null", [4], False), ("RangeError", [4.0], 8)):
            with self.assertRaises(ValueError):
                p.answer(list(row))
        with self.assertRaises(ValueError):
            p.observations(cases, {"fake": ["no shared"] * len(cases)})

    def test_edition_checks_reject_mixed_units_and_orders(self):
        old, release, latest = (view_editions.snapshot(p) for p in view_editions.PINS)
        self.assertEqual(view_editions.typed_versions(old, release, latest),
                         view_editions.TYPED_OUTPUT.read_text(encoding="utf-8"))
        for text, key, before, after in (
            (old, TYPED_OUT, "[[ArrayLength]]", "[[ByteLength]]"),
            (old, TYPED_SIZE, "~seq-cst~", "~unordered~"),
            (latest, TYPED_COUNT, "~seq-cst~", "~unordered~"),
            (latest, TYPED_SIZE, "*+0*", "*-0*"),
            (latest, LOCAL_SIZE, "*TypeError*", "*RangeError*"),
        ):
            part = clauses(text, [key])[key]
            altered = text.replace(part, part.replace(before, after))
            with self.subTest(key=key, change=after):
                self.assertNotEqual(altered, text)
                with self.assertRaises(ValueError):
                    view_editions.typed_versions(altered if text == old else old, release,
                                                altered if text == latest else latest)

    def test_fixed_and_tracking_views_are_distinct_after_a_resize(self):
        p = typed_view_probes
        cases = list(p.cases())
        self.assertEqual(len(cases), len(set(cases)))
        self.assertEqual(len(cases), 560)
        self.assertEqual(len({c.tag for c in cases}), 12)
        fixed = p.Case("Float64", "fixed", None, ())
        partial = p.Case("Float64", "resizable", None, (15,))
        self.assertIn(fixed, cases)
        self.assertIn(partial, cases)
        self.assertIn("8, Some(2), Some(16)", fixed.view())
        self.assertIn("8, None, None", partial.view())
        self.assertIn("replicate(15, 0)", partial.buffer())
        self.assertIn("DetachedBuffer", p.Case("Uint8", "fixed", 0, (None,)).buffer())
        row = p.answer([True, "same", 0, 0, 8, 15, "TypeError"])
        # Even a wrong engine answer must reach the kernel unchanged.
        proposal = p.Observation(partial, row).proposal()
        changed = p.Observation(partial, (*row[:2], 1, *row[3:])).proposal()
        self.assertNotEqual(changed, proposal)
        self.assertEqual(changed, proposal.replace("size(0)", "size(1)", 1))
        for bad in ([1, *row[1:]], [True, "other", *row[2:]], [*row[:2], "-0", *row[3:]],
                    [*row[:2], True, *row[3:]], [*row[:-1], -1], list(row[1:]), "no view"):
            with self.assertRaises(ValueError):
                p.answer(bad)

    def test_compare_every_available_answer_without_masking_disagreement(self):
        p = typed_view_probes
        cases = list(p.cases())
        row = p.answer([True, "same", 1, 1, 1, 3, "TypeError"])
        results = [row] * len(cases)
        rows, counts = p.observations(cases, {"a": results, "b": results})
        self.assertEqual((len(rows), counts["a"]), (len(cases), (len(cases), {})))
        i = next(i for i, c in enumerate(cases) if c.storage == "resizable")
        for bad in ("no shared", "no resize", (*row[:2], 2, *row[3:])):
            changed = list(results)
            changed[i] = bad
            with self.assertRaises(ValueError):
                p.observations(cases, {"a": changed, "b": results})
        with self.assertRaises(ValueError):
            p.observations(cases, {"a": results[1:]})
        with self.assertRaises(ValueError):
            p.observations(cases[1:], {"a": results[1:]})

    def test_test262_has_separate_bigint_cases_and_lexical_harness_names(self):
        folders = shell_tests.GROUPS["typed-views"]
        big = [p for p in folders if p.endswith("/BigInt")]
        self.assertEqual(len(big), 4)
        self.assertTrue(all(p.removesuffix("/BigInt") in folders for p in big))
        self.assertTrue(set(folders) <= shell_tests.PINS.keys())
        helper = shell_tests.helper_script("resizableArrayBufferUtils.js", "const ctors = [];")
        self.assertEqual(helper, "const ctors = [];\n")
        self.assertTrue(test_source("ctors.length;", True, harness=helper).startswith('"use strict";\n' + helper))


class ViewTests(unittest.TestCase):
    def test_every_view_method_has_pinned_cases_with_explicit_requirements(self):
        methods = {f"sec-dataview.prototype.{p.rsplit('/', 1)[1].lower()}" for p in shell_tests.GROUPS["view-access"]}
        self.assertEqual(methods, set(VIEW_METHODS))
        folder = "test/built-ins/DataView/prototype/setFloat16"
        source = ("includes: [detachArrayBuffer.js]\n"
                  "features: [Float16Array, resizable-arraybuffer, SharedArrayBuffer, immutable-arraybuffer]\n")
        self.assertEqual(list(shell_tests.view_requirements(folder, source)),
                         ["detach", "setFloat16", "resize", "shared", "immutable"])
        self.assertEqual(list(shell_tests.view_requirements(folder, "")), ["setFloat16"])
        self.assertEqual(list(shell_tests.view_requirements(folder.replace("setFloat16", "getUint8"), "")), [])

    def test_view_programs_require_consensus_on_calls_and_bytes(self):
        programs = list(view_copy_probes.cases())
        self.assertEqual(len(set(programs)), 286)
        self.assertEqual(len({tuple(c.input()) for c in programs}), 286)
        observed = view_copy_probes.answer(["undefined", [4, 5], [0, 52, 18] + [0] * 7])
        full = [observed] * len(programs)
        shell = ["no document.all" if "no document.all" in case.features() else observed for case in programs]
        collect = view_copy_probes.observations
        rows, counts = collect(programs, {"browser": full, "shell": shell})
        self.assertEqual(len(rows), 286)
        self.assertEqual(counts["shell"], (264, {"no document.all": 22}))
        for wrong in ("no resize", ("undefined", (5, 4), observed[2]), ("undefined", (4, 5), None)):
            with self.assertRaises(ValueError):
                collect(programs, {"one": full, "other": [wrong] + full[1:]})
        for bad in (["TypeError", [4.0], None], ["null", [], [True]], ["undefined", [4, 5], [256]],
                    ["unknown", [], []], "no caller", ["null", []]):
            with self.assertRaises(ValueError):
                view_copy_probes.answer(bad)
        self.assertNotEqual(view_copy_probes.answer(["TypeError", [4], []]),
                            view_copy_probes.answer(["TypeError", [4], None]))

    def test_copy_certificate_checks_revival_order_and_error_priority(self):
        p = view_copy_probes
        copy = p.Case("Uint16", "copy", "copy", "Shrink", "Restore", "omit", "poison")
        write = p.Case("Float64", "set", "bounds", "Detach")
        value = p.Case("BigInt64", "set", "value", "Shrink", "Restore")
        saved = ("undefined", (4, 5), (0, 52, 18) + (0,) * 7)
        good = [(copy, saved), (write, ("TypeError", (4, 5), None)), (value, ("null", (4, 5), (0,) * 10))]
        bad = [(copy, ("undefined", (4, 5), (0, 18, 52) + (0,) * 7)),
               (write, ("RangeError", (4, 5), None)),
               (value, ("null", (5, 4), (0,) * 10))]
        with TemporaryDirectory(dir=TARGET) as tmp:
            path = Path(tmp) / "events.hthr"
            for cases, correct in ((good, True), (bad, False)):
                lines = probe_results.equations(p.PROBE, path, [(c, c.proposal(actual)) for c, actual in cases])
                run = probe_results.check(path)
                self.assertEqual(run.returncode == 0, correct, run.stdout)
                if not correct:
                    for line in lines:
                        self.assertIn(f"{path.name}:{line}:", run.stdout)

    def test_views_include_recovery_fakes_and_feature_omissions(self):
        cases = list(view_probes.cases())
        self.assertEqual((len(cases), len({c.snapshot() for c in cases})), (205, 179))
        old = [c.snapshot().expected()[0] for c in cases]
        draft = [c.snapshot().expected()[1] for c in cases]
        same = sum(a == b for a, b in zip(old, draft, strict=True))
        self.assertEqual(view_probes.score(cases, old), (same, len(cases) - same, 0, {}))
        self.assertEqual(view_probes.score(cases, draft), (same, 0, len(cases) - same, {}))
        changed = next(i for i, c in enumerate(cases) if c.offset == 1 and c.length == 0 and c.edits == (0,))
        self.assertEqual((old[changed], draft[changed]),
                         (("same", "TypeError", "TypeError"), ("same", 0, 0)))
        recovered = replace(cases[changed], edits=(0, 3))
        self.assertIn(recovered, cases)
        self.assertEqual(recovered.snapshot().expected(), (("same", 0, 1),) * 2)
        wrong = draft.copy()
        for bad in (("same", "-0", 0), ("same", 0, 1), old[changed], "no shared"):
            wrong[changed] = bad
            with self.assertRaises(ValueError):
                view_probes.score(cases, wrong)
        missing = [next(iter(c.features())) if c.features() else row for c, row in zip(cases, old, strict=True)]
        self.assertGreater(sum(view_probes.score(cases, missing)[-1].values()), 0)
        for bad in (["same", False, 0], ["other", 0, None], ["same", -1, 0], "unknown"):
            with self.assertRaises(ValueError):
                view_probes.answer(bad)

    def test_all_pins_and_the_annex_are_checked(self):
        view_editions.verify()
        old, release, latest = (view_editions.snapshot(p) for p in view_editions.PINS)
        for changed in (
            latest.replace(view_editions.ANNEX, ""),
            latest.replace("~seq-cst~", "~unordered~", 1),
            latest.replace("return *+0*<sub>𝔽</sub>.", "throw a *TypeError* exception.", 1),
            latest.replace("return *+0*<sub>𝔽</sub>.", "return *-0*<sub>𝔽</sub>.", 1),
        ):
            self.assertNotEqual(changed, latest)
            with self.assertRaises(ValueError):
                view_editions.checked((old, release, changed))
        with self.assertRaises(ValueError):
            view_editions.checked((old.replace(" > ", " ≥ ", 1), release, latest))

    def test_setter_convention_requires_all_eleven_callers(self):
        old, release, latest = (view_editions.snapshot(p) for p in view_editions.PINS)
        self.assertEqual(len(view_editions.SETTERS), 11)
        for key in view_editions.SETTERS:
            early, new = (clauses(text, [key])[key] for text in (release, latest))
            with self.subTest(method=key):
                for text, edited in ((release, release.replace(early, new)), (latest, latest.replace(new, early))):
                    self.assertNotEqual(text, edited)
                    with self.assertRaisesRegex(ValueError, "return convention"):
                        view_editions.plans(edited)
        for text in (old, release, latest):
            with self.assertRaisesRegex(ValueError, "missing arguments"):
                view_editions.plans(text.replace("fewer arguments", "more arguments"))

    def test_a_single_draft_getter_is_reported_as_one_difference(self):
        old = "If IsViewOutOfBounds(_viewRecord_) is *true*, throw a *TypeError* exception."
        new = "If IsViewOutOfBounds(_viewRecord_) is *true*, return *+0*<sub>𝔽</sub>."
        changes = []
        getter = clauses(SNAPSHOT, [VIEW_SIZE])[VIEW_SIZE]
        edited = SNAPSHOT.replace(getter, getter.replace(old, new, 1))
        text = agreement(edited.encode(), changes=changes)
        self.assertEqual(len(changes), 1)
        self.assertIn(VIEW_SIZE, changes[0])
        self.assertIn("Views::draft_byte_length(m, receiver)", text)
        self.assertNotIn("Views::draft_byte_offset(m, receiver)", text)


class MemoryTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.texts = [memory_model.snapshot(p) for p in memory_model.PINS]
        cls.early, cls.release, cls.draft = cls.texts

    def test_reading_all_three_editions(self):
        for path, text in memory_model.checked(self.texts).items():
            self.assertEqual(path.read_bytes(), text.encode())
        for text in self.texts:
            rules, diagnostic = memory_model.read(text)
            self.assertEqual((rules.source, rules.intervening), ("Offset", "Offset"))
            self.assertEqual(diagnostic, None if text == self.draft else memory_model.HOST_FIELD)
            self.assertEqual(memory_model.review(text), diagnostic or "the host relation follows merged #3806")
        self.assertFalse(memory_model.review(""))
        with self.assertRaises(ValueError):
            memory_model.review("", full=True)

    def test_event_set_has_a_parsed_operation_inside_an_unparsed_loop(self):
        header = "For each Memory event _E_ of _aer_.[[EventList]], do"
        binding = {"Variable": {"name": "E", "nt": None}}
        target = {"Variable": {"name": "events", "nt": None}}
        add = {"AddStep": {"elem": {"ReferenceExpression": {"ref": binding}}, "ref": target}}
        block = {"StepBlock": {"steps": [{"SubStep": {"step": add, "directive": None}}]}}
        expr = {"YetExpression": {"str": header, "block": block}}
        body = {"YetStep": {"expr": expr}}
        self.assertEqual(memory_tree.steps(body), (("1. " + header, "  1. Add _E_ to _events_."), (0,)))
        expr["YetExpression"]["block"] = None
        with self.assertRaisesRegex(ValueError, "missing loop body"):
            memory_tree.steps(body)

    def test_probe_checks_both_observations(self):
        for row in [False, [0], [0, None], [False, 0], [-1, 0], [256, 0], [0, 1.0], [1, 0, 0]]:
            with self.assertRaises(ValueError):
                memory_probes.answer(row)
        self.assertEqual(memory_probes.answer([0, 255]), (0, 255))
        for x, y, z, expected in [
            (0, 0, 0, "(true, true)"),
            (7, 0, 7, "(false, true)"),
            (7, 7, 7, "(true, false)"),
            (7, 0, 0, "(false, false)"),
            (7, 3, 7, "(false, false)"),
        ]:
            row = memory_probes.Observation(x, y, z)
            self.assertEqual(row.proposal(), expected)
            self.assertEqual(row.term(), f"TwoBlocks::compare({x}, {y}, {z})")
        with self.assertRaisesRegex(ValueError, "256"):
            memory_probes.check([memory_probes.Store(0)], {"test": [(0, 0)]}, False)

    def test_host_correction_is_confined_to_one_rule(self):
        with self.assertRaisesRegex(ValueError, "changed tc39-3806"):
            HOST.sides(HOST.path.read_bytes().replace(b"host-synchronizes-with", b"reads-from"))
        with self.assertRaisesRegex(ValueError, "expected #3806"):
            memory_model.checked([self.release] * 3)
        with self.assertRaisesRegex(ValueError, "#3806"):
            memory_model.host_correction(self.draft.replace("_eventsRecord_.[[AgentSynchronizesWith]]",
                                                            "_eventsRecord_.[[EventList]]"))
        with self.assertRaisesRegex(ValueError, "candidate-executions"):
            memory_model.read(self.release.replace("[[ChosenValues]]", "[[HostSynchronizesWith]]"))

    def test_membership_is_translated_independently_at_both_sites(self):
        suffix = " and has the same [[Block]] as _R_"
        for source, intervening in [(True, True), (True, False), (False, True)]:
            text = self.release
            if source:
                text = text.replace(" + _i_ in its memory range.", " + _i_ in its memory range" + suffix + ".")
            if intervening:
                text = text.replace("memory range such that _W_", "memory range" + suffix + " such that _W_")
            rules, _ = memory_model.read(text)
            a = "InBlock" if source else "Offset"
            b = "InBlock" if intervening else "Offset"
            self.assertIn(f"Policy::mk({a}, {b})", memory_model.generate(rules)[memory_model.OUTPUT])
            with self.assertRaisesRegex(ValueError, "candidate memory rules differ"):
                memory_model.review(text)

    def test_renaming_bound_variables_preserves_meaning(self):
        # Rename only in the reviewed binding scopes. Reusing one
        # spelling for two different binders must not pass.
        parts = memory_model.clauses(self.release, memory_model.SECTIONS)
        renamed = self.release
        for k in (*memory_model.HEADERS, memory_model.BYTES, memory_model.FROM, memory_model.SYNC,
                  memory_model.CHOSEN, memory_model.COHERENT, memory_model.TEAR, memory_model.SC):
            moved = memory_model.PARAMETER.sub(lambda m: "_fresh" + m[0][1:], parts[k])
            renamed = renamed.replace(parts[k], moved)
        self.assertEqual(memory_model.read(renamed), memory_model.read(self.release))
        with self.assertRaises(ValueError):
            memory_model.read(self.release.replace("_byteLocation_", "_byteIndex_"))

    def test_order_tests_and_equal_ranges_have_operands(self):
        text = self.release.replace("_V_ happens-before _R_ in _execution_, then",
                                    "_R_ happens-before _V_ in _execution_, then")
        rules, _ = memory_model.read(text)
        self.assertIn("∧ r < v)", memory_model.generate(rules)[memory_model.OUTPUT])
        text = self.release.replace("_W_ and _V_ have equal memory ranges.", "_W_ and _R_ have equal memory ranges.")
        rules, _ = memory_model.read(text)
        self.assertIn("at(t, w).order = SeqCst ∧ Equal(t, w, r)", memory_model.generate(rules)[memory_model.CHECKS])
        with self.assertRaisesRegex(ValueError, "disagree"):
            memory_model.checked([self.early, text, self.draft])

    def test_read_and_write_roles_prose_and_control_flow(self):
        for old, new in [
            ("_R_ is not in _Ws_", "_result_ is not in _Ws_"),
            ("_R_.[[ByteIndex]] + _i_", "_W_.[[ByteIndex]] + _i_"),
            (" + _i_ in its memory range.", " + _i_ in its memory range and has the same [[Block]] as _W_."),
            ("_byteLocation_ - _W_.[[ByteIndex]]", "_W_.[[ByteIndex]] - _byteLocation_"),
            ("_W_.[[Payload]][_payloadIndex_]", "_W_.[[Payload]][_byteLocation_]"),
            ("ModifyOp]](_bytes_,", "ModifyOp]](_payload_,"),
            ("ComposeWriteEventBytes(_execution_, _R_.[[ByteIndex]]", "ComposeWriteEventBytes(_execution_, 0"),
            ("_R_ reads-from _W_ in _execution_ if", "_W_ reads-from _R_ in _execution_ if"),
            ("_chosenLen_ ≠ _readLen_", "_chosenLen_ = _readLen_"),
            ("_chosenValue_[_i_] ≠ _readValue_[_i_]", "_chosenValue_[_i_] ≠ _readValue_[_j_]"),
            ("_R_ happens-before _W_ in _execution_, then", "_W_ happens-before _R_ in _execution_, then"),
            ("_byteLocation_ + 1.", "_byteLocation_ + 2."),
            ("_W_ and _V_ are not the same", "_W_ and _V_ are the same"),
            ("_V_.[[NoTear]] is *true*", "_V_.[[NoTear]] is *false*"),
            ("strict total order of all Memory events", "partial order of all Memory events"),
            ("_W_ is-memory-order-before _V_", "_V_ is-memory-order-before _W_"),
            ("all elements of EventSet(_execution_) that are not", "all elements of EventSet(_execution_) that are"),
            ("Add _E_ to _events_.", "Add _events_ to _E_."),
            ("[[HostSynchronizesWith]] contains (_E_, _D_)", "[[HostSynchronizesWith]] contains (_D_, _E_)"),
        ]:
            with self.subTest(old=old):
                self.assertIn(old, self.release)
                with self.assertRaises(ValueError):
                    memory_model.read(self.release.replace(old, new))


class RaceTests(unittest.TestCase):
    def setUp(self):
        self.texts = [race_model.snapshot(path) for path in race_model.PINS]
        self.earlier, self.release, self.draft = self.texts

    def test_three_sources_and_the_unmerged_patch(self):
        self.assertEqual(race_model.checked(self.texts).encode(), race_model.OUTPUT.read_bytes())
        for source in self.texts:
            self.assertTrue(race_model.review(source, full=True))
        self.assertFalse(race_model.review(SNAPSHOT))
        with self.assertRaises(ValueError):
            race_model.review(SNAPSHOT, full=True)
        changed = RACES.compare(self.draft)
        old = race_model.read(self.draft)
        new = race_model.read(changed, alternate=True)
        self.assertEqual(old[1], new[1])
        self.assertNotEqual(old[0], new[0])
        self.assertIn("neither _eventA_ happens-before", changed)
        with self.assertRaises(ValueError):
            race_model.read(changed)
        with self.assertRaises(ValueError):
            race_model.read(self.draft, alternate=True)
        with self.assertRaises(ValueError):
            RACES.sides(RACES.path.read_bytes().replace(b"neither", b"either"))
        for other in (self.draft + self.draft, changed, self.release):
            with self.assertRaisesRegex(ValueError, "one match"):
                RACES.compare(other)

    def test_race_labels_ranges_relations_and_order_are_checked(self):
        for old, new in [
            ("_E_ and _D_ that", "_E_ and _E_ that"),
            ("_D_ happens-before _E_", "_E_ happens-before _D_"),
            ("_D_ reads-from _E_", "_E_ reads-from _D_"),
            ("not the case that both", "the case that both"),
            ("WriteSharedMemory or ReadModifyWriteSharedMemory", "WriteSharedMemory"),
            ("are not the same Shared Data Block event", "are the same Shared Data Block event"),
            ("do not have disjoint", "have disjoint"),
            ("overlapping memory ranges", "equal memory ranges"),
            ('href="#sec-races"', 'href="#sec-data-races"'),
            ("_D_.[[Order]] is not", "_D_.[[Order]] is"),
            ("strict partial order", "partial order"),
            ("their intersection is non-empty", "their intersection is empty"),
            ("the ranges are not equal", "the ranges are equal"),
            ("[[ElementSize]] (exclusive)", "[[ElementSize]] (inclusive)"),
            ("1. Return *true*.", "1. Return *false*."),
            ("1. Return *false*.", "1. Return *true*."),
        ]:
            with self.subTest(old=old):
                revised = self.release.replace(old, new)
                self.assertNotEqual(revised, self.release)
                with self.assertRaises(ValueError):
                    race_model.review(revised, full=True)
        changed = self.earlier.replace("element-wise equal", "equal in length")
        with self.assertRaisesRegex(ValueError, "definition of memory ranges"):
            race_model.read(changed)

    def test_rebinding_and_branch_fallthrough(self):
        renamed = self.release
        for before, after in [("_E_", "_left_"), ("_D_", "_right_"), ("_execution_", "_ex_")]:
            # Rename just the two predicate inputs. Supporting order
            # definitions are an independent part of the source pin.
            prefix, body = renamed.split('<emu-clause id="sec-races">')
            renamed = prefix + '<emu-clause id="sec-races">' + body.replace(before, after)
        self.assertEqual(race_model.read(renamed), race_model.read(self.release))
        shallow = self.release.replace("          1. If _E_ reads-from", "        1. If _E_ reads-from").replace(
            "            1. Return *true*.\n      1. Return", "          1. Return *true*.\n      1. Return")
        self.assertNotEqual(shallow, self.release)
        self.assertNotEqual(race_model.read(shallow), race_model.read(self.release))
        with self.assertRaisesRegex(ValueError, "race conditions differ"):
            race_model.review(shallow)


class SafeNoteTests(unittest.TestCase):
    def setUp(self):
        self.release = safe_notes.snapshot(safe_notes.RELEASE)
        self.draft = safe_notes.snapshot(safe_notes.DRAFT)

    def test_check_definitions_and_limits(self):
        old, new = map(safe_notes.read, (self.release, self.draft))
        self.assertEqual(old, safe_notes.Notes(None, 53, True))
        self.assertEqual(new, safe_notes.Notes(53, 53, False))
        verify({safe_notes.OUTPUT: safe_notes.generate(old, new)})
        self.assertEqual(safe_notes.compare_candidate(self.release), "release")
        self.assertEqual(safe_notes.compare_candidate(self.draft), "draft")
        self.assertEqual(clauses(self.release, [safe_notes.DEFINITION]), clauses(SNAPSHOT, [safe_notes.DEFINITION]))
        with self.assertRaisesRegex(ValueError, "expected spec.html"):
            safe_notes.snapshot(safe_notes.DRAFT, self.release.encode())

    def test_definition_and_quantifiers_cannot_change_silently(self):
        for raw, before, after in (
                (self.release, "if and only if", "if"),
                (self.release, "every integer greater", "an integer greater"),
                (self.release, "is shared with", "may be shared with"),
                (self.draft, "at most", "less than"),
                (self.draft, "at most 2<sup>53", "at most 2<sup>52"),
                (self.draft, "is not the Number value", "is the Number value"),
                (self.draft, "integer less", "integer greater"),
                (self.draft, "may be shared", "is shared"),
                (self.draft, "<emu-note>", "<emu-note><p>Extra</p></emu-note><emu-note>")):
            with self.subTest(before=before), self.assertRaises(ValueError):
                safe_notes.compare_candidate(raw.replace(before, after, 1))
        changed = SNAPSHOT.replace("if and only if the Number value for _n_", "unless _n_")
        with self.assertRaisesRegex(ValueError, "safe integer definition"):
            agreement(changed.encode())

    def test_constants_and_collision_examples_are_checked(self):
        for before, after in (
                ("<h1>Number.MAX_SAFE_INTEGER", "<h1>Number.MIN_SAFE_INTEGER"),
                ("-9007199254740991", "9007199254740991"),
                ("*9007199254740991*", "*9007199254740990*"),
                ("𝔽(2<sup>53", "𝔽(2<sup>54"),
                ("-9007199254740993", "-9007199254740994"),
                ("*9007199254740992*", "*9007199254740994*")):
            with self.subTest(before=before), self.assertRaises(ValueError):
                safe_notes.read(self.release.replace(before, after, 1))

    def test_review_rejects_partial_updates(self):
        before, after = (clauses(text, [safe_notes.DEFINITION])[safe_notes.DEFINITION]
                         for text in (self.release, self.draft))
        mixed = self.release.replace(before, after)
        with self.assertRaisesRegex(ValueError, "unreviewed combination"):
            safe_notes.compare_candidate(mixed)
        with self.assertRaisesRegex(ValueError, "missing clauses"):
            safe_notes.compare_candidate(SNAPSHOT, full=True)
        with self.assertRaisesRegex(ValueError, "duplicate"):
            safe_notes.read(self.draft + self.draft)


class BigIntEntryTests(unittest.TestCase):
    def test_pair_of_hooks_and_numeric_boundaries(self):
        p = bigentry_probes
        cases = list(p.cases())
        self.assertEqual(len(cases), 640)
        self.assertEqual(len({c.term() for c in cases}), len(cases))
        self.assertEqual(len({tuple(c.input()) for c in cases}), len(cases))
        for c in cases:
            self.assertIn(c.op, p.OPERATIONS)
            if c.op == "signed":
                self.assertIn(replace(c, op="unsigned"), cases)
        for width, kind in product(p.EDGES, ("get", "call")):
            self.assertIn(p.Case("signed", ("return", width), (kind,)), cases)

    def test_error_classes_markers_and_integer_payloads(self):
        p = bigentry_probes
        results = [p.observation([tag, []]) for tag in ("get", "call", "TypeError", "RangeError", "SyntaxError")]
        self.assertEqual(len(set(results)), 5)
        self.assertEqual(p.observation([str(2**64 - 1), []]), "(Answer(reflected(0)), [])")
        self.assertEqual(p.observation(["-1", []]), "(Answer(-1), [])")
        self.assertEqual(p.observation(["1", ["invalid"]]), "(Answer(1), [InvalidEvent])")
        for row in ([], 1, ["-0", []], ["01", []], [True, []], ["get", ["set"]], ["RangeError", {}],
                    ["call", [[]]], ["SyntaxError", None], ["1n", []], ["ReferenceError", []]):
            with self.subTest(row=row), self.assertRaises(ValueError):
                p.observation(row)

    def test_order_is_checked_even_when_the_result_is_an_exception(self):
        p = bigentry_probes
        def sample(width, tag, steps):
            c = p.Case("unsigned", ("return", width), ("call",))
            return c, p.observation([tag, steps])

        bits = ["get-bits", "run-bits"]
        both = bits + ["get-value", "run-value"]
        correct = [sample("-0.5", "call", both), sample("-1", "RangeError", bits),
                   sample("max", "call", both), sample("past", "RangeError", bits)]
        wrong = [sample("-0.5", "call", bits), sample("-1", "RangeError", both),
                 sample("max", "get", both), sample("past", "TypeError", bits)]
        one = p.Case("builtin", p.UNUSED, ("return", "1"))
        wrong.append((one, p.observation(["0", ["get-value", "run-value"]])))
        fixed = p.Case("uint64", p.UNUSED, ("direct", "str: 0x10 "))
        wrong.append((fixed, p.observation(["15", []])))
        with TemporaryDirectory() as tmp:
            self.assertEqual(classify(p.ENTRIES, correct + wrong, Path(tmp)), set(wrong))


class BitwiseProbeTests(unittest.TestCase):
    def test_fields_reconstruct_signed_operands_and_results(self):
        p = bitwise_probes
        cases = list(p.cases())
        self.assertEqual(len(cases), 932)
        self.assertEqual(len({tuple(c.input()) for c in cases}), len(cases))
        self.assertEqual(len({c.pattern() for c in cases}), len(cases))
        for case in cases:
            x, y = case.x, case.y
            fields = list(p.changes((x, y)))
            for z in (x, y, x & y, x | y, x ^ y):
                self.assertEqual(list(p.changes((x, y, z))), fields)
                high = -int(z < 0)
                for i, k in reversed(fields):
                    high = (high << k) + ((1 << k) - 1 if p.at(z, i) == "true" else 0)
                self.assertEqual(high, z)
            row = p.observation(case.input() + [str(x & y), str(x | y), str(x ^ y)])
            self.assertEqual(p.statement(case, row), p.predict(case))

    def test_spurious_bit_transitions_are_preserved(self):
        p = bitwise_probes
        case = p.Case(0, -1)
        self.assertEqual(list(p.changes((0, -1))), [])
        self.assertEqual(list(p.changes((0, -1, 4))), [(0, 2), (2, 1)])
        for i in range(5):
            raw = case.input() + ["0", "-1", "-1"]
            raw[i] = "4"
            if i < 2:
                with self.assertRaises(ValueError):
                    p.statement(case, raw)
            else:
                self.assertIn("BitLoop::fill(2, false, BitLoop::fill(1, true,", p.statement(case, raw))
                self.assertNotEqual(p.statement(case, raw), p.predict(case))
        for bad in (None, 0, True, 1.0, "٠", "-0", "+1", "01", "1\n", "1n", "TypeError"):
            with self.assertRaises(ValueError):
                p.observation(["0", "0", bad, "0", "0"])


class ShiftProbeTests(unittest.TestCase):
    def test_each_direction_and_sign_extension(self):
        p = shift_probes
        cases = list(p.cases())
        self.assertEqual(len(cases), 1576)
        self.assertEqual(len({tuple(c.input()) for c in cases}), len(cases))
        self.assertEqual(len({c.term() for c in cases}), len(cases))
        self.assertEqual(max(c.k for c in cases), (1 << 256) + 1)
        for c in cases:
            x, k = map(int, c.input())
            if isinstance(c, p.Down):
                self.assertLess(k, 0)
                shifted = ~c.q if c.negative else c.q
                self.assertEqual(x >> -k, shifted)
                if -k > 4096:
                    self.assertIn(shifted, (0, -1))
            else:
                self.assertLessEqual(k, 4096)
                shifted = x * (1 << k)
            row = p.observation(c.input() + [str(shifted), str(shifted), "TypeError"])
            self.assertEqual(p.statement(c, row), p.predict(c))
        with self.assertRaises(ValueError):
            p.Down(True, 1, True, 0, 1 << 64).input()

    def test_roundtrip_decimal_and_error_classes(self):
        p = shift_probes
        for bad in (None, 0, True, 1.0, "٠", "-0", "+1", "01", "1\n", "1n", "SyntaxError"):
            for i in range(5):
                raw = ["1"] * 5
                raw[i] = bad
                with self.subTest(bad=bad, i=i), self.assertRaises(ValueError):
                    p.observation(raw)
        for bad in (["1", "2"], ["RangeError", "2", "3", "4", "TypeError"]):
            with self.assertRaises(ValueError):
                p.observation(bad)
        case = p.Up(-1, 511)
        self.assertIn("2 ^ (2 ^ 9 - 1)", p.predict(case))
        for i in range(5):
            row = case.input() + [str(-1 << 511)] * 2 + ["TypeError"]
            row[i] = "0"
            if i < 2:
                with self.assertRaises(ValueError):
                    p.statement(case, row)
            else:
                self.assertNotEqual(p.statement(case, row), p.predict(case))
        self.assertNotIn("2 ^", p.value(case, "-1"))
        self.assertIn("Raised(Some(RangeError))", p.value(case, "RangeError"))

    def test_reverse_shift_observes_a_real_expression(self):
        p = shift_probes
        c = p.Down(True, 3, False, 0, 0)
        self.assertEqual(c.input(), ["-8", "-1"])
        self.assertNotEqual(p.predict(c), p.statement(c, c.input() + ["-4", "-5", "TypeError"]))
        self.assertNotEqual(p.value(p.Up(-1, 8), "-256"), p.value(p.Up(-1, 8), "-512"))


class DivisionProbeTests(unittest.TestCase):
    def test_each_pair_round_trips_with_signed_remainder(self):
        p = division_probes
        cases = list(p.cases())
        self.assertEqual(len(cases), 1119)
        self.assertEqual(len({tuple(c.input()) for c in cases}), len(cases))
        self.assertEqual(len({c.term() for c in cases}), len(cases))
        self.assertEqual(max(abs(c.operands()[0]).bit_length() for c in cases), 8193)
        for c in cases:
            x, d = c.operands()
            if not d:
                expected = ["RangeError", "RangeError"]
            else:
                q, r = (-c.q if c.a != c.b else c.q), (-c.r if c.a else c.r)
                self.assertEqual(q * d + r, x)
                self.assertLess(abs(r), abs(d))
                self.assertTrue(not r or (x < 0) == (r < 0))
                expected = [str(q), str(r)]
            row = p.observation(c.input() + expected)
            self.assertEqual(p.statement(c, row), p.predict(c))

    def test_division_records_each_throw_and_both_operands(self):
        p = division_probes
        for bad in (None, 0, True, 1.0, "٠", "-0", "+1", "01", "1\n", "1n", "SyntaxError"):
            for i in range(4):
                raw = ["1"] * 4
                raw[i] = bad
                with self.subTest(bad=bad, i=i), self.assertRaises(ValueError):
                    p.observation(raw)
        for bad in (["0"] * 3, ["0"] * 5, ["TypeError", "0", "1", "2"]):
            with self.assertRaises(ValueError):
                p.observation(bad)
        c = p.Case(True, False, 3, 1, 0)
        self.assertEqual(c.operands(), (-7, 2))
        for operands in (["7", "2"], ["-7", "-2"]):
            with self.assertRaisesRegex(ValueError, "operand"):
                p.statement(c, operands + ["-3", "-1"])
        for n in (256, 511, 512, 513, 1 << 4096):
            for x in range(n - 2, n + 3):
                code = p.natural(x)
                if " ^ " in code:
                    match = re.fullmatch(r"2 \^ (\d+)(?: ([+-]) (\d+))?", code)
                    self.assertIsNotNone(match)
                    self.assertEqual((1 << int(match[1])) + int((match[2] or "") + (match[3] or "0")), x)
                else:
                    self.assertEqual(int(code), x)

    def test_prove_disagreement_with_euclidean_rounding(self):
        p = division_probes
        a = p.Case(True, False, 3, 1, 0)
        b = p.Case(False, False, 0, 0, None)
        rows = [(c, p.predict(c)) for c in [a, b]]
        differences = [(a, p.statement(a, a.input() + ["-4", "1"])),
                       (b, p.statement(b, b.input() + ["RangeError", "TypeError"]))]
        with TemporaryDirectory() as tmp:
            file = Path(tmp) / "comparison.hthr"
            probe_results.equations(p.DIVISION, file, rows, differences)
            proof = probe_results.check(file)
            self.assertEqual(proof.returncode, 0, proof.stdout)


class DecimalGapTests(unittest.TestCase):
    def test_input_and_signs_are_checked_before_compression(self):
        start = decimal_probes.START
        top = start + decimal_probes.SPAN

        def row(sign, high=False):
            s = str(sign * (start + 8191))
            return [s, s, str(sign * start), str(sign * (top if high else start)), not high]

        pair = [8191, row(1, True), row(-1, True)]
        self.assertEqual(decimal_probes.observation([pair]), [(8191, False, True)])
        for bad in [row(-1), row(1, True), row(-1, True)[:4] + [0],
                    row(-1, True)[:3] + [str(-top - 1), False],
                    [str(-start)] + row(-1, True)[1:], row(-1, True)[:1] + ["-0"] + row(-1, True)[2:]]:
            with self.subTest(record=bad), self.assertRaises(ValueError):
                decimal_probes.observation([[8191, row(1, True), bad]])

    def test_blocks_form_an_ordered_partition(self):
        blocks = list(decimal_probes.cases())
        results = [[(i, i > 8192, i > 8190) for i in range(block.first, block.last + 1)] for block in blocks]
        trace = decimal_probes.compress(blocks, results)
        self.assertEqual(trace.rows, ((8190, False, False), (8192, False, True), (16384, True, True)))
        for b, rows in [(blocks[:-1], results[:-1]), (blocks, results[1:]), (blocks, results[:-1]),
                        (blocks[1:], results[1:]), (blocks, [results[0][::-1]] + results[1:])]:
            with self.assertRaises(ValueError):
                decimal_probes.compress(b, rows)
        results[0] = [(i, False, i % 2 == 0) for i, *_ in results[0]]
        with self.assertRaisesRegex(ValueError, "11 segments"):
            decimal_probes.compress(blocks, results)

    def test_one_policy_can_explain_each_of_three_distinct_tables(self):
        low, high = (8192, False, False), (16384, True, True)
        valid = [(low, high), ((8190, False, False), (8192, False, True), high),
                 (low, (8199, True, False), high)]
        invalid = [((8193, False, False), high), (low, (8200, True, False), high),
                   ((8189, False, False), (8192, False, True), high), (low,)]
        with TemporaryDirectory(dir=TARGET) as directory:
            file = Path(directory) / "traces.hthr"
            def check(tables):
                rows = [(decimal_probes.Trace(table), "true") for table in tables]
                probe_results.equations(decimal_probes.DECIMAL, file, rows)
                return probe_results.check(file)

            proof = check(valid)
            self.assertEqual(proof.returncode, 0, proof.stdout)
            for table in invalid:
                with self.subTest(table=table):
                    rejection = check([table])
                    self.assertNotEqual(rejection.returncode, 0, rejection.stdout)
                    self.assertIn("traces.hthr:", rejection.stdout)


class RadixTests(unittest.TestCase):
    def test_browser_batches_preserve_order_and_identity(self):
        from unittest.mock import patch
        cases = list(radix_probes.cases())
        def batch(engine, path, prefix, inputs, decode):
            self.assertLessEqual(len(inputs), 512)
            return "1", list(map(decode, inputs))

        with patch.object(shell_probes, "browser_batch", side_effect=batch):
            version, rows = shell_probes.browser("firefox", None, "radix", cases, radix_probes.Case.input)
        self.assertEqual((version, rows), ("1", [x.input() for x in cases]))
        with patch.object(shell_probes, "browser_batch", side_effect=[("1", []), ("2", [])]):
            with self.assertRaisesRegex(ValueError, "version changed"):
                shell_probes.browser("firefox", None, "radix", cases, radix_probes.Case.input)

    def test_every_digit_and_long_boundary_inputs(self):
        rows = list(radix_probes.cases())
        self.assertEqual(len(rows), 2651)
        self.assertEqual(len({(c.base, c.value()) for c in rows}), len(rows))
        self.assertEqual(len({c.term() for c in rows}), len(rows))
        self.assertEqual(max(abs(c.value()).bit_length() for c in rows), 4100)
        for r in range(2, 37):
            values = {c.value() for c in rows if c.base == r}
            self.assertTrue(set(range(1-r, r)) <= values)
            for delta in (-1, 0, 1):
                self.assertIn(r**64 + delta, values)
                self.assertIn(-(r**64 + delta), values)
        for r in (2, 4, 8, 16, 32):
            for n in (63, 127, 4095):
                self.assertIn(2**n, {c.value() for c in rows if c.base == r})

    def test_spelling_preserves_sign_zeroes_and_case(self):
        p = radix_probes
        c = p.Case(16, False, 8, 15, 0)
        self.assertEqual(c.value(), 2**63)
        good = "8" + "0" * 15
        self.assertEqual(p.statement(c, p.observation(c.input() + [good])), p.predict(c))
        for wrong in ["0" + good, "-" + good, good[:-1], good + "0", "８" + good[1:]]:
            self.assertNotEqual(p.statement(c, p.observation(c.input() + [wrong])), p.predict(c))
        self.assertNotEqual(p.spelling("a"), p.spelling("A"))
        self.assertEqual(p.spelling("\U0001f600"), "[55357, ..List::replicate(1, 56832)]")
        with self.assertRaisesRegex(ValueError, "wrong radix input"):
            p.statement(c, p.observation(c.input()[:-1] + ["123", good]))
        with self.assertRaises(ValueError):
            p.observation(c.input() + [17])
        for bad in [replace(c, base=37), replace(c, head=0), replace(c, last=-1), replace(c, last=16)]:
            with self.assertRaises(ValueError):
                bad.input()

    def test_esmeta_radix_literals_and_arity(self):
        ref = {"ReferenceExpression": {"ref": {"Variable": {"name": "radix", "nt": None}}}}
        op = {"base": "BigInt", "name": "toString", "args": [ref, ref]}
        self.assertEqual(radix_tree.render({"InvokeNumericMethodExpression": op}), (ref, "radix"))
        for edit in [{"base": "Number"}, {"name": "valueOf"}, {"args": [ref]},
                     {"args": [ref, {"DecimalMathValueLiteral": {"n": 10}}]}]:
            with self.assertRaises(ValueError):
                radix_tree.render({"InvokeNumericMethodExpression": {**op, **edit}})


class MathRoundingTests(unittest.TestCase):
    def test_each_neighbor_has_a_distinct_representation(self):
        rows = list(rounding_probes.cases())
        self.assertEqual(len(rows), 1557)
        self.assertEqual(len(set(c.term() for c in rows)), len(rows))
        self.assertEqual(len(set(c.key() for c in rows)), len(rows))
        for c in rows:
            if c.kind == "half":
                sign, i, e, side = c.input()[1:]
                k = 53 - e
                n = (2 * i + 1) * 2 ** k + side
                self.assertLess(n, 2 ** 53)
                self.assertEqual(c.value(), (-n if sign else n) / 2 ** (k + 1))
        p = rounding_probes
        different = [c for c in rows if len(set(p.expected(c)[-2:])) == 2]
        self.assertEqual(different, [p.Case("half", False, i) for i in range(0, 255, 2)])

    def test_value_just_above_half_is_not_a_tie(self):
        p = rounding_probes
        c = p.Case("half", False, 0, 1)
        row = ["3fe0000000000001", "0", "1", "0", "1", "1", "1"]
        self.assertEqual(p.observation(row), p.expected(c))
        row[5] = "0"
        self.assertNotEqual(p.statement(c, p.observation(row)), p.predict(c))

    def test_rounding_signed_zero_and_input_bits(self):
        p = rounding_probes
        c = p.Case("half", True, 0)
        row = ["bfe0000000000000", "-1", "-0", "-0", "-0", "0", "0"]
        self.assertEqual(p.statement(c, p.observation(row)), p.predict(c))
        for i in range(2, 7):
            bad = row.copy()
            bad[i] = "0" if i < 5 else "-0"
            self.assertNotEqual(p.statement(c, p.observation(bad)), p.predict(c))
        with self.assertRaisesRegex(ValueError, "wrong input"):
            p.statement(c, p.observation([p.Case("half", True, 0, 1).key(), *row[1:]]))
        for bad in [row[:-1], ["0" + row[0], *row[1:]], [*row[:3], True, *row[4:]], [*row[:-1], "00"]]:
            with self.assertRaises(ValueError):
                p.observation(bad)


class NumberWordTests(unittest.TestCase):
    def test_every_byte_and_trailing_zero_count(self):
        p = number_word_probes
        rows = list(p.cases())
        self.assertEqual(len(rows), 1850)
        self.assertEqual(len(set(c.term() for c in rows)), len(rows))
        self.assertEqual(len(set(tuple(c.input()) for c in rows)), len(rows))
        for w, sign in product(p.WIDTHS, [True, False]):
            subset = [c for c in rows if c.w == w and c.negative == sign]
            self.assertEqual({c.k for c in subset}, set(range(w)))
            if w == 8:
                self.assertEqual({c.r for c in subset}, set(range(1, 256)))
        for case in rows:
            w, a, b = map(int, case.input())
            self.assertEqual(abs(b - a), 1 << w)
            self.assertEqual(a % (1 << w), b % (1 << w))
            self.assertEqual(int(float(a)), a)
            self.assertNotEqual(int(float(b)) % (1 << w), b % (1 << w))
            self.assertIn(case.name, p.predict(case))

    def test_observations_preserve_signs_operands_and_both_storage_paths(self):
        p = number_word_probes
        case = p.Case(8, 1, True)
        row = case.input() + ["-1", "255"] + ["-1", "255", False, False] * 2
        self.assertEqual(p.statement(case, p.observation(row)), p.predict(case))
        for i, value in [(0, True), (0, 16), (1, "-0"), (1, "123"), (2, "123"), (3, "255"), (4, "-1"),
                         (5, "-129"), (6, 0), (7, 1), (8, "false"), (9, "+1"), (10, "256"), (11, None), (12, 0)]:
            with self.subTest(field=i), self.assertRaises(ValueError):
                p.statement(case, p.observation(row[:i] + [value] + row[i+1:]))
        changed = set()
        for i in range(3, len(row)):
            answer = row.copy()
            answer[i] = True if row[i] is False else "0"
            changed.add(p.statement(case, p.observation(answer)))
        self.assertEqual(len(changed), 10)
        self.assertNotIn(p.predict(case), changed)

    def test_first_and_next_disagreements_are_proved(self):
        p = number_word_probes
        c = p.Case(8, 1, False)
        row = c.input() + ["1", "1"] + ["1", "1", False, False] * 2
        wrong = []
        for i, value in [(3, "-1"), (10, "0"), (12, True)]:
            changed = row.copy()
            changed[i] = value
            wrong.append((c, p.statement(c, p.observation(changed))))
        with TemporaryDirectory(dir=TARGET) as tmp:
            file = Path(tmp) / "comparison.hthr"
            probe_results.equations(p.WORDS, file, [(c, p.predict(c))], wrong)
            checked = probe_results.check(file)
            self.assertEqual(checked.returncode, 0, checked.stdout)
            probe_results.equations(p.WORDS, file, [wrong[0]])
            self.assertNotEqual(probe_results.check(file).returncode, 0)


class WidthProbeTests(unittest.TestCase):
    def test_sign_boundaries_and_periods(self):
        p = width_probes
        cases = list(p.cases())
        self.assertEqual(len(cases), 1075)
        self.assertEqual(len({tuple(c.input()) for c in cases}), len(cases))
        self.assertEqual(len({c.term() for c in cases}), len(cases))
        typed = [c for c in cases if c.typed]
        self.assertEqual(len(typed), 40)
        self.assertTrue(all(c.width == 64 and replace(c, typed=False) in cases for c in typed))
        for case in cases:
            n = case.value()
            w = case.width
            u = n & ((1 << w) - 1)
            s = u - (1 << w) if w and u >> (w - 1) else u
            row = p.observation(list(map(str, [n, s, u, s, u])))
            self.assertEqual(p.statement(case, row), p.predict(case))
            self.assertNotIn("NegSucc(", p.predict(case))

    def test_canonical_input_and_four_independent_reads(self):
        p = width_probes
        for bad in (None, [0] * 5, ["1"] * 4, ["1"] * 6,
                    *([s] + ["0"] * 4 for s in ("-0", "+1", "01", "1n", "1\n", "٠", 1, True))):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                p.observation(bad)
        case = p.Case(64, False, 0, negative=True)
        with self.assertRaisesRegex(ValueError, "input literal"):
            p.statement(case, (1, -1, -1, -1, -1))
        u = 2**64 - 1
        results = {p.statement(case, (-1, s, t, a, b))
                   for s, t, a, b in product((-1, 0), (u, -1), (-1, 0), (u, -1))}
        self.assertEqual(len(results), 16)
        self.assertIn(p.predict(case), results)

    def test_inequalities_do_not_require_a_supporting_engine(self):
        p = width_probes
        case = p.Case(64, False, 0, negative=True)
        wrong = [p.statement(case, (-1, -1, u, -1, -1)) for u in (-1, 2**64 - 1)]
        with TemporaryDirectory() as tmp:
            file = Path(tmp) / "comparison.hthr"
            proof = [(case, p.predict(case))]
            probe_results.equations(p.WIDTH, file, proof, [(case, x) for x in wrong])
            checked = probe_results.check(file)
            self.assertEqual(checked.returncode, 0, checked.stdout)
            # Reusing the same certificate for the bad result must fail.
            probe_results.equations(p.WIDTH, file, [(case, wrong[0])])
            self.assertNotEqual(probe_results.check(file).returncode, 0)


class WrapperProbeTests(unittest.TestCase):
    def test_every_script_runs_as_a_call_and_as_a_constructor(self):
        p = wrapper_probes
        cases = list(p.cases())
        self.assertEqual(len(set(cases)), 470)
        self.assertEqual(len(cases), len(set(cases)))
        self.assertEqual(len(set(p.browser_cases())), 8)
        self.assertFalse(set(cases) & set(p.browser_cases()))
        for case in cases:
            with self.subTest(case=case):
                self.assertIn(replace(case, target="new"), cases)
                self.assertIn(replace(case, target="call"), cases)
                self.assertIn(replace(case, target="revoke-object"), cases)
                self.assertIn(replace(case, target="revoke-fallback"), cases)
                if p.split(case):
                    p.prefix(case.script)
                self.assertIn(p.argument(case.script), case.term())
        plain = p.Case("Number", ("non-callable",), "direct")
        self.assertEqual(plain.term(), replace(plain, target="apply").term())
        self.assertNotEqual(plain.term(), replace(plain, target="new").term())

    def test_trace_decoder_keeps_signed_zero_and_diagnostic_access(self):
        p = wrapper_probes
        row = ["box", ["prototype"], "Boolean", True, True, False]
        self.assertEqual(p.observation(row), "(Boxed(7, true, true, Boolean(false)), [Prototype])")
        self.assertNotEqual(p.observation(["value", [], "0"]), p.observation(["value", [], "-0"]))
        trace = ["get-primitive", "get-toSource", "call-toSource"]
        seen = p.observation(["type-error", trace])
        self.assertIn("GetSource, InvokeSource", seen)
        self.assertEqual(p.without_source(seen), p.observation(["type-error", trace[:1]]))
        self.assertIsNone(p.without_source(p.observation(["type-error", trace[:2]])))
        for malformed in [None, ["box", []], ["threw", ["call"]], ["value", [], 1], ["value", [], "true"],
                          ["type-error", "read"], ["threw", [], 1], [*row[:3], 1, True, False]]:
            with self.subTest(row=malformed), self.assertRaises(ValueError):
                p.observation(malformed)

    def test_a_diagnostic_method_is_observable_even_with_the_same_throw(self):
        p = wrapper_probes
        case = p.Case("Number", ("non-callable",), "apply")
        plain = p.observation(["type-error", ["get-primitive"]])
        more = p.observation(["type-error", ["get-primitive", "get-toSource", "call-toSource"]])
        with TemporaryDirectory(dir=TARGET) as temp:
            path = Path(temp) / "extra.hthr"
            rows = [(case, plain)]
            probe_results.equations(p.WRAPPERS, path, rows, [(case, more)])
            checked = probe_results.check(path)
            self.assertEqual(checked.returncode, 0, checked.stdout)
            for original, changed in (("GetPrimitive", "GetValue"), ("Object(13)", "Object(9)")):
                probe_results.equations(p.WRAPPERS, path, rows)
                path.write_text(path.read_text().replace(original, changed, 1))
                failed = probe_results.check(path)
                self.assertNotEqual(failed.returncode, 0, failed.stdout)
                self.assertIn("extra.hthr:", failed.stdout)


class FloatProbeTests(unittest.TestCase):
    def test_midpoint_predictions_against_ieee_pack(self):
        import math
        import struct

        def cast(value, kind):
            try:
                return struct.unpack(kind, struct.pack(kind, value))[0]
            except OverflowError:
                return math.copysign(math.inf, value)

        self.assertEqual(len(cast_probes.blocks()), 62)
        for k in (0, 1, 2, 511, 512, 1023, 1024, 1025, 2047, 31742, 31743):
            low, = struct.unpack(">e", k.to_bytes(2, "big"))
            high, = struct.unpack(">e", (k + 1).to_bytes(2, "big"))
            mid = (low + min(high, 65536)) / 2
            for d in cast_probes.OFFSETS:
                unit = math.ulp(math.nextafter(mid, 0) if d < 0 else mid)
                x = mid + d * unit
                single = cast(x, ">f")
                for sign in (-1, 1):
                    bits = [struct.pack(">d", sign * y) for y in (low, high)]
                    direct = bits.index(struct.pack(">d", cast(sign * x, ">e")))
                    twice = bits.index(struct.pack(">d", cast(sign * single, ">e")))
                    actual = (1 + (single > mid) - (single < mid), direct, twice)
                    self.assertEqual(actual, cast_probes.expected(k, d))

    def test_indexed_rounding_disagreements(self):
        p = cast_examples
        self.assertEqual(p.TOTAL, 17_042_430_230_528)
        # Every signed window, both included endpoints.
        for start in range(0, p.TOTAL, p.EDGE):
            for i in (start, start + p.EDGE - 1):
                self.assertEqual(p.rank(p.point(i)), i)
        self.assertEqual(p.point(0), 2 ** -25 + 2 ** -77)
        self.assertEqual(p.point(p.EDGE - 1), 2 ** -25 + 2 ** -49)
        self.assertEqual(p.point(p.TOTAL - 1), -65519.998046875)
        self.assertEqual(p.decisions(p.point(p.TOTAL - 1)), (-65504, float("-inf")))
        self.assertEqual(p.word(p.decisions(p.point(p.TOTAL // 2))[1]), 1 << 63)
        for invalid in (-1, True, 0.5, p.TOTAL):
            with self.assertRaises(ValueError):
                p.point(invalid)
        for x in (0.0, -0.0, float("nan"), float("inf"), -1e300, -65520.0,
                  2 ** -25, 2 ** -25 + 2 ** -49 + 2 ** -77, 65536.0):
            self.assertIsNone(p.rank(x))

    def test_search_checks_locations_even_when_counts_agree(self):
        p = cast_examples
        block = cast_probes.Block(30, -1)
        rows = []
        for k in range(p.GAPS - 1024, p.GAPS):
            i = (k + p.GAPS) * p.EDGE
            a, b = p.word(abs(p.point(i))), p.word(abs(p.point(i + p.EDGE - 1)))
            first, second = (a + 1, b) if k % 2 else (a, b + 1)
            rows.append([f"{first:016x}", f"{second:016x}"])
        data = p.observation(rows)
        self.assertEqual(p.check_search([block], [data], True), (0, p.EDGE * 1024, []))
        data[1] = tuple(x + 1 for x in data[1])
        self.assertEqual(p.check_search([block], [data], True)[:2], (1, p.EDGE * 1024))
        self.assertEqual(p.check_search([block], [None], False), (0, 0, []))
        with self.assertRaises(ValueError):
            p.check_search([block], [None], True)
        for bad in ([], rows[:-1], [[1, 2]] * 1024, [["8000000000000000", "0" * 16]] * 1024):
            with self.assertRaises(ValueError):
                p.observation(bad)

    def test_missing_or_invalid_lanes(self):
        block = cast_probes.Block(0, 1)
        p = cast_probes
        for bad in ([True, True, [[0, 0, 0]] * 1023], [False, False, [[0, 1, 0]] * 1024],
                    [True, True, [[0, True, 0]] * 1024], [False, True, [[4 ** 7]] * 1024]):
            with self.assertRaises(ValueError):
                p.observation(bad)
        no_half = p.observation([False, False, [[0]] * 1024])
        failures, changes, _ = p.check([block], [no_half])
        self.assertEqual((failures, changes), (6 * 1024, 0))
        with self.assertRaisesRegex(ValueError, "changing capabilities"):
            p.check([block, block], [no_half, p.observation([True, True, [[0, 0, 0]] * 1024])])


class ByteOrderTests(unittest.TestCase):
    def test_endian_enumeration_reaches_the_exact_boundaries(self):
        for bits, expected in ((16, 312), (32, 130816), (64, 4402339381248)):
            e = endian_examples.Enumeration(bits)
            self.assertEqual(e.total, expected)
            if bits < 64:
                for i in range(expected):
                    self.assertEqual(e.rank(e.point(i)), i)
            else:
                # Every outside exponent on palindromes, and both
                # sides of the missing diagonal in selected NaN rows.
                for x in range(0, 1 << 32, 1 << 20):
                    self.assertEqual(e.rank(e.point(x)), x)
                for row in (0, 1, e.p - 1, e.p, e.d - 2, e.d - 1):
                    for col in (0, max(0, row - 1), min(row, e.d - 2), e.d - 2):
                        i = e.base + row * (e.d - 1) + col
                        self.assertEqual(e.rank(e.point(i)), i)
            self.assertEqual(e.rank(e.point(e.base - 1)), e.base - 1)
            self.assertIsNone(e.rank(bytes([1]) + bytes(e.w * 2 - 1)))
            for i in (-1, e.total, True):
                with self.assertRaises(ValueError):
                    e.point(i)
            with self.assertRaises(ValueError):
                e.rank(bytes(e.w))
        self.assertEqual(endian_examples.Enumeration(16).point(256), b"\x7c\x7d")

    def test_all_16_bit_words(self):
        import math
        import struct

        def read(i, fmt):
            return struct.unpack(fmt, i.to_bytes(2, "big"))[0]

        p = endian_probes
        got = []
        for block in p.blocks():
            words = range(block.start, block.start + 4096)
            signed = [w for w in words if read(w, ">h") == read(w, "<h")]
            unsigned = [w for w in words if read(w, ">H") == read(w, "<H")]
            floating, pairs = [], []
            for w in words:
                x, y = read(w, ">e"), read(w, "<e")
                if math.isnan(x):
                    pairs.append([w, 0x7e00])
                if (math.isnan(x) and math.isnan(y)) or x.hex() == y.hex():
                    floating.append(w)
            got.append(p.observation([signed, unsigned, floating, pairs]))
        self.assertEqual(sum(len(row[3]) for row in got), 2046)
        self.assertEqual(p.check(p.blocks(), got), (0, 256, (56, 1)))
        got[-1][3][-1][1] = 0x7c00  # infinity cannot stand in for NaN
        self.assertEqual(p.check(p.blocks(), got)[0], 1)
        got[-1][2][-1] -= 1  # same count, different pattern
        self.assertEqual(p.check(p.blocks(), got)[0], 2)

    def test_wide_controls_and_exponent_boundaries(self):
        blocks = endian_probes.wide_blocks()
        for bits, expected in ((32, (130816, 130816, 65536, 65536)),
                               (64, (2101248, 2101248, 4096, 2097154))):
            rows = [b.expected() for b in blocks if b.bits == bits]
            self.assertEqual(tuple(map(sum, zip(*rows, strict=True))), expected)
        for bad in (None, [0] * 3, [True, 3, 2, 1], [1, -1, 0, 0]):
            with self.assertRaises(ValueError):
                endian_probes.wide_observation(bad)

    def test_missing_half_lane(self):
        p = endian_probes
        row = p.observation([[], [], None, None])
        self.assertEqual(p.check([p.Block(0)], [row]), (2, 0, None))
        for bad in ([[], [], None, []], [[True], [], None, None],
                    [[], [], [], [[0, 65536]]], [[], None, [], []]):
            with self.assertRaises(ValueError):
                p.observation(bad)


class ElementProbeTests(unittest.TestCase):
    def sample(self, text, half=True):
        return element_probes.predict(element_probes.Case(text), half)

    def test_readings_and_raw_bytes_are_different_observations(self):
        data = self.sample(element_probes.TARGET_TEXT)
        self.assertEqual({row[2] for row in data}, set(range(12)))
        raw = {entry.tag: row[1] for entry, row in zip(element_probes.ROWS, data, strict=True)}
        self.assertEqual(raw["int16"], "feff")
        self.assertEqual(raw["uint16"], "feff")
        self.assertEqual(raw["float16"], "fc00")
        self.assertEqual(raw["float32"], "cf800081")
        self.assertEqual(raw["float64"], "c1f0001010100000")
        self.assertEqual(raw["bigint64"], "fffffffefffefeff")
        self.assertEqual(raw["biguint64"], raw["bigint64"])
        self.assertEqual(len({row[2] for row in self.sample(element_probes.CLOSER)}), 10)
        self.assertNotEqual(self.sample("-0"), self.sample("0"))
        self.assertEqual(data, self.sample(" -0004295033089 "))

    def test_missing_or_reversed_bytes_do_not_count_as_agreement(self):
        cases = [element_probes.Case("258")]
        rows = self.sample("258", False)
        self.assertEqual(element_probes.disagreements(cases, [rows]), (False, []))
        i = next(i for i, row in enumerate(element_probes.ROWS) if row.tag == "int16")
        self.assertEqual([pair[0] for pair in rows[i][3]], ["a50102a5", "a50201a5"])
        rows[i][3].reverse()
        half, errors = element_probes.disagreements(cases, [rows])
        self.assertFalse(half)
        self.assertEqual([error[1] for error in errors], ["Int16Array"])
        rows[i] = None
        with self.assertRaises(ValueError):
            element_probes.observation(rows)

    def test_wrong_inputs_and_inconsistent_availability(self):
        for invalid in ("1.0", "0b2", "-0xFF", "1_000", str(10**20)):
            with self.assertRaises(ValueError):
                self.sample(invalid)
        with self.assertRaisesRegex(ValueError, "support changed"):
            element_probes.disagreements([element_probes.Case("0")] * 2, [self.sample("0"), self.sample("0", False)])


class IntegerProbeTests(unittest.TestCase):
    def test_signed_inputs_and_tags(self):
        p = integer_probes
        cases = list(p.cases())
        self.assertEqual(len(cases), 319)
        self.assertEqual(len(set(c.term() for c in cases)), len(cases))
        self.assertTrue(all(type(c.input()) is str for c in cases))
        values = {int(c.input()) for c in cases}
        self.assertEqual(len(values), len(cases))
        self.assertEqual(values, {-n for n in values})
        for edge in (2**53, 2**54, 2**1024 - 2**971, 2**1024 - 2**970):
            self.assertTrue(set(range(edge - 16, edge + 16)) <= values)
        for row in (None, True, [], [True] * 4, [True] * 6, [True] * 4 + [0], ["false"] * 5):
            with self.subTest(row=row), self.assertRaises(ValueError):
                p.observation(row)

    def test_boundaries(self):
        p = integer_probes
        observed = {int(c.input()): p.predict(c) for c in p.cases()}
        for n, finite, safe, shared in (
            (2**53 - 1, True, True, False),
            (2**53, True, False, True),
            (-2**53 - 2, True, False, False),
            (2**54 - 2, True, False, False),
            (2**54 + 2, True, False, True),
            (2**1024 - 2**970 - 1, True, False, True),
            (2**1024 - 2**970, False, False, True),
        ):
            self.assertEqual(observed[n], p.observation([finite, finite, False, safe, shared]))
            self.assertEqual(observed[n], observed[-n])

    def test_collisions_and_overflow_need_proofs(self):
        p = integer_probes
        singleton = p.Case("FirstGap", 0, 2, True)
        tie = p.Case("AtTie", 0, 0, False)
        rows = [(c, p.predict(c)) for c in (singleton, tie)]
        wrong = p.observation([True, True, False, False, True])
        with TemporaryDirectory(dir=TARGET) as tmp:
            path = Path(tmp) / "boundaries.hthr"
            alternatives = [(singleton, wrong), (tie, wrong)]
            probe_results.equations(p.INTEGERS, path, rows, alternatives)
            checked = probe_results.check(path)
            self.assertEqual(checked.returncode, 0, checked.stdout)
            for proposals, differences in ((alternatives, []), (rows, [rows[0]])):
                probe_results.equations(p.INTEGERS, path, proposals, differences)
                failed = probe_results.check(path)
                self.assertNotEqual(failed.returncode, 0, failed.stdout)
                self.assertIn("boundaries.hthr:", failed.stdout)


class ReceiverTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        rules = read_algorithms(SNAPSHOT)
        cls.catalog = contracts.catalog(contracts.pinned(), rules)
        cls.receivers = {r.name: r for r in rules if r.clause in UNBOX_HEADERS}

    def test_alpha_and_slot_bindings(self):
        self.assertEqual(len(self.receivers), 13)
        verify({UNBOX: generate(read_algorithms(SNAPSHOT))[UNBOX]})
        for rule in self.receivers.values():
            check_rule(rule, self.catalog)
        renamed = SNAPSHOT.replace("_value_", "_argument_").replace("_b_", "_flag_").replace("_n_", "_data_")
        for r in read_algorithms(renamed, headers=UNBOX_HEADERS, productions={}):
            self.assertEqual(emit(r), emit(self.receivers[r.name]))
            check_rule(r, self.catalog)
        # The BigInt operation reads the slot twice with no local.
        self.assertIn("bigint_data", emit(self.receivers["ThisBigIntValue"])[0])

    def test_boolean_spellings_in_one_line_or_two(self):
        r = self.receivers["Boolean.prototype.toString"]
        let, yes, no = r.steps
        inline = yes[:-1] + '; else return *"false"*.'
        self.assertEqual(emit(r), emit(replace(r, steps=(let, inline))))
        self.assertNotEqual(emit(r), emit(replace(r, steps=(let, inline.replace('"false"', '"true"')))))

    def test_slots_require_positive_guard_on_same_object(self):
        r = self.receivers["ThisNumberValue"]
        for before, after in (("[[NumberData]]", "[[BigIntData]]"), ("has a", "lacks a"),
                              ("and _value_", "and _other_"), ("and", "or")):
            steps = list(r.steps)
            steps[1] = steps[1].replace(before, after)
            broken = replace(r, steps=tuple(steps))
            with self.subTest(after=after):
                with self.assertRaises(ValueError):
                    emit(broken)
                with self.assertRaisesRegex(ValueError, "missing slot guard"):
                    check_rule(broken, self.catalog)

    def test_no_lost_assertions_or_throw_markers(self):
        for name, n, before, after in [
            ("ThisNumberValue", 3, "NumberData", "StringData"),
            ("ThisNumberValue", 3, "_n_", "_value_"),
            ("ThisNumberValue", 4, "Number", "Boolean"),
            ("ThisNumberValue", 5, "_n_", "_value_"),
            ("ThisBigIntValue", 4, "BigIntData", "NumberData"),
            ("ThisBigIntValue", 5, "TypeError", "RangeError"),
            ("Boolean.prototype.toString", 2, "_b_", "_other_"),
            ("String.prototype.toString", 1, "?", "!"),
            ("Symbol.prototype[Symbol.toPrimitive]", 1, "*this* value", "_hint_"),
        ]:
            r = self.receivers[name]
            steps = list(r.steps)
            steps[n - 1] = steps[n - 1].replace(before, after)
            with self.subTest(name=name, n=n), self.assertRaises(ValueError):
                emit(replace(r, steps=tuple(steps)))

    def test_same_body_requires_the_right_method(self):
        def candidate(method):
            path = {"Base": {"name": "String"}}
            for name in ("prototype", method):
                path = {"NormalAccess": {"base": path, "name": name}}
            head = {"BuiltinHead": {"path": path, "params": [], "retTy": "unknown"}}
            return "ignored filename", {"head": head}

        a, b = (self.receivers["String.prototype." + name] for name in ("valueOf", "toString"))
        self.assertEqual(a.steps, b.steps)
        first, second = candidate("valueOf"), candidate("toString")
        self.assertEqual(receiver_tree.matches(a, [first, second]), [first])
        self.assertEqual(receiver_tree.matches(b, [first, second]), [second])
        self.assertEqual(receiver_tree.matches(b, [first]), [])
        self.assertEqual(len(receiver_tree.matches(a, [first, first])), 2)

    def test_json_calls_require_this_and_propagation(self):
        r = self.receivers["Number.prototype.valueOf"]
        inner = {"name": "ThisNumberValue", "args": [{"ThisLiteral": {"hasArticle": False}}], "tag": {"None": {}}}
        checked = {"expr": {"InvokeAbstractOperationExpression": inner}, "check": True}
        body = {"ReturnStep": {"expr": {"ReturnIfAbruptExpression": checked}}}
        self.assertIn("rt.this_number_value(v)", receiver_tree.witness(r, body))
        checked["check"] = False
        with self.assertRaises(ValueError):
            receiver_tree.witness(r, body)
        checked["check"] = True
        inner["args"] = [{"UndefinedLiteral": {}}]
        with self.assertRaises(ValueError):
            receiver_tree.witness(r, body)


class NumberPredicateTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rules = {rule.name: rule for rule in read_algorithms(SNAPSHOT) if rule.clause in PREDICATE_HEADERS}

    def test_predicate_alpha_and_integer_scope(self):
        self.assertEqual(set(self.rules), set(predicate_model.NAMES))
        verify({PREDICATES: generate(read_algorithms(SNAPSHOT))[PREDICATES]})
        changed = SNAPSHOT.replace("_number_", "_candidate_")
        for rule in read_algorithms(changed, headers=PREDICATE_HEADERS, productions={}):
            self.assertEqual(emit(rule), emit(self.rules[rule.name]))
        with self.assertRaisesRegex(ValueError, "definition of an integral Number"):
            read_algorithms(SNAPSHOT.replace("a finite Number value whose", "a Number value whose"))

    def test_no_conversion_outside_integral_branch(self):
        rule = self.rules["Number.isSafeInteger"]
        guard, limit, other = rule.steps
        for steps in ((guard.replace("an integral Number", "a Number"), limit, other),
                      (guard, limit.replace("_number_", "_other_"), other),
                      (limit.strip(), other), (guard, limit), (guard, limit, other, other)):
            with self.subTest(steps=steps), self.assertRaises(ValueError):
                emit(replace(rule, steps=steps))

    def test_read_returns_and_bound_instead_of_inserting_defaults(self):
        rule = self.rules["Number.isSafeInteger"]
        guard, limit, other = rule.steps
        changed = replace(rule, steps=(guard, limit.replace(">53<", ">52<"), other))
        self.assertIn("JSNumber::in_range(z, 52)", emit(changed)[0])
        changed = replace(rule, steps=(guard, limit.replace("*true*", "*false*"), other))
        self.assertIn("else { false }", emit(changed)[0])
        self.assertIn("false", emit(self.rules["Number.isNaN"])[0])

    def test_untyped_json_is_not_a_boolean_answer(self):
        with self.assertRaisesRegex(ValueError, "expected Boolean result"):
            predicate_tree.evaluate([{"ReturnStep": {"expr": {"NumberLiteral": {"double": 1}}}}], "number", "integer")
        with self.assertRaisesRegex(ValueError, "magnitude of a non-integer"):
            predicate_tree.condition({"BinaryCondition": {}}, "number", "fraction")


class IndexFormatTests(unittest.TestCase):
    def setUp(self):
        self.raw = index_format.pinned()

    def test_regenerate_number_contract(self):
        rule = index_format.read(self.raw, SNAPSHOT)
        self.assertEqual(rule, index_format.Rule("0", 1, 10, -5, 21, 48))
        verify({index_format.OUTPUT: index_format.generate(rule)})
        with self.assertRaisesRegex(ValueError, "expected spec.html"):
            index_format.excerpt(self.raw.encode())

    def test_changed_order_and_choice_are_rejected(self):
        for before, after in (
                ("roundTiesToEven", "roundTiesToAway"),
                ("the one with an even significand", "the one with an odd significand"),
                ("is as small as possible", "is as large as possible"),
                ("_n_ - _k_</sup>", "_k_ - _n_</sup>"),
                ("_n_ - _k_ occurrences", "_n_ occurrences"),
                ("If _n_ ≥ _k_", "If _n_ > _k_"),
                ("0123456789abc", "1023456789abc"),
                ("_x_ is either *+0*", "_x_ is either *-0*")):
            with self.subTest(before=before), self.assertRaises(ValueError):
                index_format.read(self.raw.replace(before, after, 1), SNAPSHOT)
        with self.assertRaisesRegex(ValueError, "radix ten"):
            index_format.read(self.raw, SNAPSHOT.replace("Number::toString(_argument_, 10)", "Number::toString(_argument_, 2)"))

    def test_constants_flow_from_source(self):
        new = self.raw.replace('return *"0"*', 'return *"1"*').replace("to 21, then", "to 15, then")
        new = new.replace("0x0030 (DIGIT ZERO)", "0x0031 (DIGIT ZERO)").replace("_k_ ≥ 1", "_k_ ≥ 2")
        code = index_format.generate(index_format.read(new, SNAPSHOT))
        for fragment in ('ascii("1")', "OfNat(15)", "literal(0x0031)", "2 <= d"):
            self.assertIn(fragment, code)
        with self.assertRaisesRegex(ValueError, "changed Number::toString"):
            index_format.compare_candidate(SNAPSHOT + new)

    def test_informative_replacement_is_not_the_algorithm(self):
        main, note = self.raw.split('<emu-alg replaces-step="', 1)
        changed = main + '<emu-alg replaces-step="' + note.replace("as small as possible", "as large as possible")
        self.assertNotEqual(changed, self.raw)
        self.assertEqual(index_format.read(changed, SNAPSHOT), index_format.read(self.raw, SNAPSHOT))


class AccessTests(unittest.TestCase):
    def test_positions_and_result_tags(self):
        p = access_probes
        cases = list(p.cases())
        self.assertEqual(len(cases), 586)
        self.assertEqual(len(set(cases)), len(cases))
        self.assertEqual(len({case.term() for case in cases}), len(cases))
        self.assertEqual(len({json.dumps(c.input()) for c in cases}), len(cases))
        special = ["NaN", "undefined", "-0", 0, {"text": ""}, {"text": "\0"}, {"text": "\ud800"}, {"text": "\ufffd"}]
        self.assertEqual(len(set(map(p.value, special))), len(special))
        self.assertEqual(p.value({"text": "🚀"}), p.value({"text": "\ud83d\ude80"}))
        for bad in (True, 0.0, -1, 0x110000, None, {}, [], [0], {"text": 0}, {"text": "", "value": 1}):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                p.value(bad)
        for bad in ("1/2", "1.1", "01", "0x1", "+1", "1e1", "2**3", "1114112"):
            with self.assertRaises(ValueError):
                p.fraction(bad)
        with self.assertRaises(ValueError):
            p.observation([0, 0, 0])

    def test_high_low_and_negative_fraction(self):
        p = access_probes
        high, low = 0xd83d, 0xde80
        pair = (high, low)
        left, right = {"text": chr(high)}, {"text": chr(low)}
        self.assertEqual(p.predict(p.Case(pair, "-0.5")), p.observation([left, left, high, 0x1f680]))
        self.assertEqual(p.predict(p.Case(pair, "1")), p.observation([right, right, low, low]))
        self.assertEqual(p.predict(p.Case(pair, "-1.5")),
                         p.observation([right, {"text": ""}, "NaN", "undefined"]))
        self.assertEqual(p.predict(p.Case(pair, "-Infinity")),
                         p.observation(["undefined", {"text": ""}, "NaN", "undefined"]))

    def test_certificates_check_engine_proposals(self):
        p = access_probes
        cases = [p.Case((0xd800, 0xdc00), text) for text in ("-0", "-0.5", "-1.5", "1", "NaN", "Infinity")]
        rows = [(x, p.predict(x)) for x in cases]
        wrong = p.observation([{"text": "\ud800"}, {"text": "\ud800"}, 0xd800, 0xd800])
        with TemporaryDirectory(dir=TARGET) as tmp:
            path = Path(tmp) / "indices.hthr"
            probe_results.equations(p.ACCESS, path, rows, [(cases[0], wrong)])
            checked = probe_results.check(path)
            self.assertEqual(checked.returncode, 0, checked.stdout)
            for proposals, differences in (([(cases[0], wrong)], []), (rows, [rows[0]])):
                probe_results.equations(p.ACCESS, path, proposals, differences)
                failed = probe_results.check(path)
                self.assertNotEqual(failed.returncode, 0, failed.stdout)
                self.assertIn("indices.hthr:", failed.stdout)


class UnicodeTests(unittest.TestCase):
    def test_arbitrary_units_are_carried_as_numbers(self):
        u = unicode_probes
        for web in (False, True):
            rows = list(u.cases(web))
            self.assertEqual(len(rows), 114)
            self.assertEqual(len({row.term() for row in rows}), len(rows))
            self.assertEqual(len({json.dumps(row.input()) for row in rows}), len(rows))
            self.assertTrue(all(row.term().startswith("web(" if web else "observe(") for row in rows))
        row = u.Case((0xdbff, 0xdbff, 0xdfff, 0xdfff))
        self.assertEqual(u.predict(row), u.observation([False, [0xdbff, 0x10ffff, 0xdfff],
                                                       [0xfffd, 0xdbff, 0xdfff, 0xfffd]]))
        for bad in ([], [1, [], []], [True, [True], []], [True, [-1], []], [True, [0x110000], []],
                    [True, [], [65536]], [False, [], [1.0]], [True, [], ["0"]], [True, 1, []]):
            with self.subTest(row=bad), self.assertRaises(ValueError):
                u.observation(bad)

    def test_lone_high_and_a_surrogate_pair_are_different(self):
        u = unicode_probes
        lone = u.Case((0xd800,), True)
        pair = u.Case((0xd800, 0xdc00), True)
        rows = [(x, u.predict(x)) for x in (lone, pair)]
        wrong = u.observation([False, [0xd800, 0xdc00], [0xfffd, 0xfffd]])
        with TemporaryDirectory(dir=TARGET) as tmp:
            path = Path(tmp) / "readings.hthr"
            probe_results.equations(u.WEB, path, rows, [(pair, wrong)])
            good = probe_results.check(path)
            self.assertEqual(good.returncode, 0, good.stdout)
            # A real counterexample needs a proof, even when all engines agree.
            probe_results.equations(u.WEB, path, rows, [rows[0]])
            reject = probe_results.check(path)
            self.assertNotEqual(reject.returncode, 0, reject.stdout)
            probe_results.equations(u.WEB, path, [(pair, wrong)])
            reject = probe_results.check(path)
            self.assertNotEqual(reject.returncode, 0, reject.stdout)


class CollectionTests(unittest.TestCase):
    def test_inputs_are_unique_and_holes_are_exercised(self):
        c = collection_probes
        for build, count in [(c.cases, 452), (c.upserts, 409)]:
            samples = list(build())
            self.assertEqual(len(samples), count)
            self.assertEqual(len({row.term() for row in samples}), count)
            self.assertEqual(len({json.dumps(row.input()) for row in samples}), count)
        self.assertTrue(any(r.edits and r.reply[0] == "err" for r in c.upserts()))
        self.assertTrue(any(any(e.op == "MapClear" for e in r.edits) for r in c.upserts()))
        with self.assertRaisesRegex(ValueError, "direct mutation"):
            c.Case(c.Request("Compute"), edits=(c.Request("Compute"),))

    def test_for_each_uses_finite_actions_and_an_explicit_return(self):
        v = visit_probes
        rows = list(v.cases())
        self.assertEqual(len(rows), 224)
        self.assertEqual(len({row.term() for row in rows}), len(rows))
        self.assertEqual(len({json.dumps(row.input()) for row in rows}), len(rows))
        churn = next(row for row in rows if row.owner == "Set" and len(row.actions) == 9)
        self.assertEqual(churn.budget(), 10)
        self.assertEqual(churn.actions[-1].answer, ("err", "twin"))
        self.assertIn("Some(Observation::mk(Ok(Undefined)", v.returned([["ok", "undefined"], [], [], [], []]))
        with self.assertRaisesRegex(ValueError, "direct Map or Set"):
            v.Action((v.Request("Compute"),))
        with self.assertRaisesRegex(ValueError, "reserved"):
            v.Action((), ("err", "error"))

    def test_lossless_ordered_trace(self):
        decode = collection_probes.observation
        data = [["err", "-0"], [["undefined", ["0"]]], [], [["0", "undefined"], ["true", "-0"]], ["symbol"]]
        term = decode(data)
        self.assertIn("Ok", decode([["ok", "undefined"], [], [], [], []]))
        self.assertIn("Err(Number(JSNumber::zero(true)))", term)
        self.assertIn("Invocation::mk(Undefined, [Number(JSNumber::zero(false))])", term)
        self.assertNotEqual(term, decode([*data[:3], list(reversed(data[3])), data[4]]))
        for bad in [[["err", "error"], *data[1:]], [*data[:2], ["SyntaxError"], *data[3:]],
                    [*data[:3], [["null"]], data[4]], [*data[:4], ["unknown"]], [*data[:4], "false"]]:
            with self.assertRaises(ValueError):
                decode(bad)

    def test_unfinished_walk_and_forged_cursor_are_not_results(self):
        v = visit_probes
        add = v.Request("SetAdd", "NaN")
        move = v.Action((v.Request("SetDelete", "NaN"), add))
        case = v.Iteration("Set", (add,), (move,))
        call = ["undefined", ["NaN", "NaN", "set"]]
        data = [["ok", "undefined"], [call, call], [], [], ["NaN"]]
        with TemporaryDirectory(dir=TARGET) as tmp:
            path = Path(tmp) / "reinsert.hthr"
            probe_results.equations(v.VISITS, path, [(case, v.returned(data))])
            text = path.read_text()
            self.assertIn("checkpoint(", text)
            self.assertEqual(probe_results.check(path).returncode, 0)
            path.write_text(text.replace("Vacant", "Live(Object(3), ())", 1))
            failed = probe_results.check(path)
            self.assertNotEqual(failed.returncode, 0)
            self.assertIn("Refl()", failed.stdout)
            # The calls have both happened, but the final bound check is still pending.
            direct = replace(v.VISITS, certificate=None)
            probe_results.equations(direct, path, [(case, v.returned(data))])
            self.assertEqual(probe_results.check(path).returncode, 0)
            path.write_text(path.read_text().replace(case.term(), case.term()[:-2] + "2)"))
            failed = probe_results.check(path)
            self.assertNotEqual(failed.returncode, 0)
            self.assertIn("Refl()", failed.stdout)
            missing = v.returned([data[0], [call], *data[2:]])
            self.assertEqual(classify(v.VISITS, [(case, missing)], Path(tmp)), {(case, missing)})

    def test_an_intermediate_heap_is_checked_even_when_cleared_next(self):
        c = collection_probes
        case = c.Case(c.Request("Compute", "-0", "callback"),
                      edits=(c.Request("MapSet", "0", "twin"), c.Request("MapClear"), c.Request("SetAdd", "true")))
        actual = c.observation([["ok", "undefined"], [["undefined", ["0"]]], [], [["0", "undefined"]], ["true"]])
        with TemporaryDirectory(dir=TARGET) as tmp:
            path = Path(tmp) / "intermediate.hthr"
            probe_results.equations(c.UPSERT, path, [(case, actual)])
            self.assertEqual(probe_results.check(path).returncode, 0)
            text = path.read_text()
            before = "let out0 := called.put_map(0, [Live(Number(JSNumber::zero(false)), Object(4))]);"
            self.assertIn(before, text)
            path.write_text(text.replace(before, before.replace("Object(4)", "Object(3)")))
            run = probe_results.check(path)
            self.assertNotEqual(run.returncode, 0)
            self.assertIn("Refl()", run.stdout)

    def test_wrong_callback_or_lost_edits_are_disagreements(self):
        c = collection_probes
        case = c.Case(c.Request("Compute", "-0", "callback"),
                      edits=(c.Request("MapSet", "0", "null"), c.Request("MapSet", "true", "twin")),
                      reply=("ok", "false"))
        data = [["ok", "false"], [["undefined", ["0"]]], [], [["0", "false"], ["true", "twin"]], []]
        wrong = [[data[0], [], *data[2:]], [data[0], [["undefined", ["-0"]]], *data[2:]],
                 [*data[:3], list(reversed(data[3])), []], [*data[:3], [["0", "null"], ["true", "twin"]], []]]
        rows = [(case, c.observation(x)) for x in wrong]
        with TemporaryDirectory(dir=TARGET) as tmp:
            rejected = classify(c.UPSERT, [(case, c.observation(data)), *rows], Path(tmp))
            self.assertEqual(rejected, set(rows))


class KeyTests(unittest.TestCase):
    def test_conversion_inputs_and_events(self):
        rows = list(key_probes.cases())
        self.assertEqual(len(rows), 287)
        self.assertEqual(len({case.term() for case in rows}), len(rows))
        self.assertEqual({c.replies for c in rows if c.op == "key"}, {c.replies for c in rows if c.op == "text"})
        for event in (["get", "toString", "proxy"], ["get", "s:then", "proxy"],
                      ["call", "proxy", "s:string"], ["call", "receiver", []]):
            with self.subTest(event=event), self.assertRaises(ValueError):
                key_probes.event(event)
        with self.assertRaises(ValueError):
            key_probes.observation([["ok", "error"], [], ["TypeError"]])

    def test_order_and_abrupt_symbols(self):
        def get(name):
            return ["get", name, "proxy"]

        call = ["call", "proxy", []]
        method = ["call", "proxy", ["s:string"]]
        date = key_probes.Case("date", ("call-object", "call-symbol"), "default")
        ordinary = [get("s:toString"), call, get("s:valueOf"), call]
        exotic = [get("toPrimitive"), method]
        returned = key_probes.Case("text", ("call-symbol",))
        thrown = key_probes.Case("text", ("call-throw-symbol",))
        symbol = key_probes.observation([["throw", "symbol"], exotic, []])
        error = key_probes.observation([["throw", "error"], exotic, ["TypeError"]])
        match = date, key_probes.observation([["ok", "symbol"], ordinary, []])
        swapped = date, key_probes.observation([["ok", "symbol"], ordinary[2:] + ordinary[:2], []])
        wrong = [swapped, (returned, symbol), (thrown, error)]
        with TemporaryDirectory(dir=TARGET) as tmp:
            rows = [match, (returned, error), (thrown, symbol), *wrong]
            self.assertEqual(classify(key_probes.KEYS, rows, Path(tmp)), set(wrong))


class EqualityTests(unittest.TestCase):
    def test_every_type_pair_and_both_directions(self):
        eq = equality_probes
        rows, web = list(eq.cases()), list(eq.browser_cases())
        self.assertEqual(len(eq.TYPES), 8)
        self.assertEqual((len(rows), len(web)), (592, 96))
        self.assertEqual(len({case.term() for case in rows + web}), len(rows + web))
        all_pairs = {(op, x, y) for op in ("==", "!=", "===", "!==") for x in eq.TYPES for y in eq.TYPES}
        self.assertLessEqual(all_pairs, {(c.op, c.left, c.right) for c in rows})
        for cases in (rows, web):
            self.assertEqual(set(cases), {replace(c, left=c.right, right=c.left) for c in cases})
        with self.assertRaisesRegex(ValueError, "non-Boolean"):
            eq.observation([["ok", "null"], [], []])
        for case in [eq.Case("==", "all", "proxy", ("call-true",)),
                     eq.Case("==", "all", "false", ("null",))]:
            with self.assertRaisesRegex(ValueError, "own conversion"):
                case.term()

    def test_wrong_default_hint_swallowed_throw_and_spurious_coercion(self):
        eq = equality_probes
        get = ["get", "toPrimitive", "proxy"]
        call = ["call", "proxy", ["s:default"]]
        throws = eq.observation([["throw", "symbol"], [get, call], []])
        other = eq.observation([["throw", "symbol"], [get, ["call", "proxy", ["s:number"]]], []])
        yes = eq.observation([["ok", "true"], [], []])
        no = eq.observation([["ok", "false"], [], []])
        thrown = eq.Case("!=", "true", "proxy", ("call-throw-symbol",))
        skipped = eq.Case("==", "all", "null", thrown.replies)
        strict = eq.Case("===", "all", "null", thrown.replies)
        unit = eq.Case("==", "1n", "true")
        self_test = eq.Case("!==", "one", "one")
        correct = [(thrown, throws), (skipped, yes), (strict, no), (unit, yes), (self_test, no)]
        wrong = [(thrown, other), (thrown, yes), (skipped, throws), (skipped, no), (strict, yes),
                 (unit, no), (self_test, yes)]
        with TemporaryDirectory(dir=TARGET) as tmp:
            self.assertEqual(classify(eq.CORE, correct + wrong, Path(tmp)), set(wrong))


class OrderTests(unittest.TestCase):
    def test_every_type_pair_and_reference_trace(self):
        rel = order_probes
        rows, web = list(rel.cases()), list(rel.browser_cases())
        self.assertEqual((len(rows), len(web)), (960, 124))
        self.assertEqual(len({case.term() for case in rows + web}), len(rows + web))
        pairs = {(op, x, y) for op in ("<", ">", "<=", ">=") for x in rel.TYPES for y in rel.TYPES}
        self.assertLessEqual(pairs, {(c.op, c.left, "proxy" if c.right == "object" else c.right) for c in rows})
        for cases in (rows, web):
            self.assertEqual(set(cases), {replace(c, left=c.right, right=c.left) for c in cases})
        for event in (["read", 0], ["evaluate", None], ["get", True]):
            with self.assertRaises(ValueError):
                key_probes.event(event)
        for case in (rel.Case("<", "all", "all", ("call-1n",)), rel.Case(">", "1n", "all", ("null",))):
            with self.assertRaisesRegex(ValueError, "own hook"):
                case.term()

    def test_two_reads_two_hooks_and_one_throw(self):
        rel = order_probes
        reads = [["evaluate", False], ["read", False], ["evaluate", True], ["read", True]]
        first = [["get", "toPrimitive", "proxy"], ["call", "proxy", ["s:number"]]]
        second = [["get", "toPrimitive", "object"], ["call", "object", ["s:number"]]]
        abrupt = rel.Case(">", "proxy", "object", ("call-symbol", "call-throw"))
        thrown = ["throw", "null"]
        right = rel.observation([thrown, reads + first + second, []])
        wrong = [(abrupt, rel.observation([thrown, log, []])) for log in (
            reads + second + first, reads[:2] + first + reads[2:] + second, reads + first)]
        wrong.append((abrupt, rel.observation([["throw", "error"], reads + first, ["TypeError"]])))
        with TemporaryDirectory(dir=TARGET) as tmp:
            self.assertEqual(classify(rel.CORE, [(abrupt, right)] + wrong, Path(tmp)), set(wrong))

    def test_unordered_even_with_no_agreeing_engine(self):
        rel = order_probes
        case = rel.Case("<=", "1n", "proxy", ("call-s:1.0",))
        reads = [["evaluate", False], ["read", False], ["evaluate", True], ["read", True]]
        log = reads + [["get", "toPrimitive", "proxy"], ["call", "proxy", ["s:number"]]]
        correct = case, rel.observation([["ok", "false"], log, []])
        proposed = case, rel.observation([["ok", "true"], log, []])
        partial = replace(case, op=">="), rel.observation([["ok", "true"], reads, []])
        with TemporaryDirectory(dir=TARGET) as tmp:
            rows = [proposed, partial]
            failures = classify(rel.CORE, rows, Path(tmp))
            self.assertEqual(failures, set(rows))
            good, differences = probe_results.complete(rel.CORE, rows, [], failures, Path(tmp))
            self.assertEqual(good, [correct])
            self.assertEqual(differences, [proposed])
            path = Path(tmp) / "distinguish.hthr"
            probe_results.equations(rel.CORE, path, good, differences)
            run = probe_results.check(path)
            self.assertEqual(run.returncode, 0, run.stdout)


class PrivateTests(unittest.TestCase):
    def test_receiver_name_and_install_order(self):
        samples = list(private_probes.cases())
        browsers = list(private_probes.browser_cases())
        self.assertEqual((len(samples), len(browsers)), (369, 85))
        self.assertEqual(len(set(samples + browsers)), 454)
        for case in samples + browsers:
            self.assertTrue(private_probes.prediction(case).startswith("Observation::mk("))
        for event in (["Getter", "self"], ["Init", "proxy"], ["Setter", "self", 1], ["Base", None]):
            with self.subTest(event=event), self.assertRaises(ValueError):
                private_probes.event(event)
        for result in (["Err", "method"], ["Ok", "TypeError"], ["Err", "undefined"]):
            with self.subTest(result=result), self.assertRaises(ValueError):
                private_probes.observation([result, [], "Absent", "Absent", False, False, False])

    def test_same_return_value_can_hide_different_heap_or_receiver(self):
        wrong, right = [], []
        for case, old, new in [
                (private_probes.Case("Revoked", "OnSelf", "Pair", "="), "Setter(SelfObject", "Setter(Other"),
                (private_probes.Case("Proxied", "OnOrigin", "Field", "Read"),
                 "Absent, Stored(Null)", "Stored(Null), Absent"),
                (private_probes.Case("Frozen", "Bare", "PrivateFirst", "Install"), "Stored(Null)", "Absent"),
                (private_probes.Case("WrappedWindow", "OnOrigin", "Field", "Read"),
                 "[Init(Origin)]", "[Init(Origin), Base]"),
                (private_probes.Case("PlainObject", "OnSelf", "SetterOnly", "="), "Present", "Absent")]:
            actual = private_probes.prediction(case)
            self.assertIn(old, actual)
            right.append((case, actual))
            wrong.append((case, actual.replace(old, new)))
        with TemporaryDirectory(dir=TARGET) as tmp:
            self.assertEqual(classify(private_probes.PRIVATE, right + wrong, Path(tmp)), set(wrong))


class NumericGrammarTests(unittest.TestCase):
    def setUp(self):
        self.raw = numeric_grammar.pinned()
        self.data = json.loads(self.raw)

    def test_binary_midpoints_and_carries(self):
        nearest = round_probes.nearest
        self.assertEqual(nearest(1, 1 << 1075), 0)
        self.assertEqual(nearest(3, 1 << 1075), 2)
        self.assertEqual(nearest((1 << 53) - 1, 1 << 1075), 1 << 52)
        self.assertEqual(nearest((1 << 53) + 1, 1), 0x4340000000000000)
        self.assertEqual(nearest((1 << 53) + 3, 1), 0x4340000000000002)
        last = (1 << 1024) - (1 << 970)
        self.assertEqual(nearest(last - 1, 1), round_probes.INF - 1)
        self.assertEqual(nearest(last, 1), round_probes.INF)

    def test_both_decimal_candidates_and_binary64_encoding(self):
        spaces, cases = round_probes.suite()
        self.assertEqual(len(set(cases)), len(cases))
        self.assertEqual(len(cases), 640)
        ambiguous = [case.text for case in cases if len(set(round_probes.endpoints(case.text, spaces))) == 2]
        self.assertEqual(len(ambiguous), 64)
        self.assertEqual(len({round_probes.coefficient(text, spaces) for text in ambiguous}), 8)
        one = 0x3ff0000000000000
        self.assertEqual(round_probes.endpoints("1.00000000000000011102", spaces), (one, one + 1))
        self.assertEqual(round_probes.endpoints("1.00000000000000011100", spaces), (one, one))
        self.assertEqual(round_probes.endpoints("-0e+99999999", spaces), (1 << 63,) * 2)
        self.assertEqual(round_probes.decode([0x80000000, 0]), 1 << 63)
        self.assertEqual(round_probes.decode([0xffff0000, 2]), round_probes.NAN)
        self.assertEqual(round_probes.decode([0x7ff00000, 0]), round_probes.INF)
        for bad in (None, [1], [False, 0], [0, 2**32], [-1, 0], [1.0, 0]):
            with self.assertRaisesRegex(ValueError, "unsigned binary64"):
                round_probes.decode(bad)

    def test_both_goals_and_their_lexical_dependencies(self):
        verify({numeric_grammar.OUTPUT: numeric_grammar.generate(self.raw)})
        states, white = numeric_grammar.compile_grammar(self.data)
        self.assertEqual(len(self.data["productions"]), 25)
        self.assertEqual(len(white), 25)
        self.assertTrue({9, 11, 12, 13, 0xa0, 0x2028, 0xfeff} <= set(white))
        self.assertTrue({0x85, 0x180e, 0x200b}.isdisjoint(white))
        smaller = numeric_automaton.minimize(states)
        self.assertEqual(len(smaller), 24)
        # A changed value is significant even when the accepted language is identical.
        row = smaller[0][1]
        row[ord("0")] = row[ord("0")][0], numeric_automaton.Move("WholeDigit", 1)
        with self.assertRaisesRegex(ValueError, "different digit actions"):
            numeric_automaton.check_quotient(states, smaller)

    def test_rounding_chooses_only_at_one_consistent_digit_position(self):
        generated = numeric_semantics.generate(self.data)
        verify({numeric_semantics.VALUES: generated})
        self.assertEqual(len(numeric_semantics.plans(self.data)), 17)
        for old, new in (("20 or fewer", "19 or fewer"), ("the 20th", "the 21st"),
                         ("with carrying", "without carrying"), ("non-zero digit to its left", "digit to its left"),
                         ("_option1_ or _option2_", "_option2_ or _option2_")):
            with self.subTest(change=new), self.assertRaisesRegex(ValueError, "RoundMVResult"):
                numeric_semantics.generate(json.loads(self.raw.replace(old, new, 1)))
        steps = self.data["semantics"]["RoundMVResult"]["steps"]
        steps[:] = [line.replace("20 or fewer", "21 or fewer").replace("20th", "21st") for line in steps]
        other = numeric_semantics.generate(self.data)
        self.assertEqual(other, generated.replace("→ ℕ { 20 }", "→ ℕ { 21 }"))
        self.assertNotEqual(other, generated)

    def test_check_each_mv_and_numeric_rule(self):
        for old, new in (("the negative of the MV", "the MV"),
                         ("_e_ - _n_", "_e_ + _n_"), ("second |DecimalDigits|", "first |DecimalDigits|"),
                         ("*-0*<sub>", "*+0*<sub>"), ("1. Else,", "1. Else if true,")):
            with self.subTest(change=new), self.assertRaisesRegex(ValueError, "MV|StringNumericValue"):
                numeric_semantics.generate(json.loads(self.raw.replace(old, new, 1)))
        self.data["semantics"]["StringNumericValue"].pop()
        with self.assertRaisesRegex(ValueError, "missing"):
            numeric_semantics.generate(self.data)

    def test_structured_numeric_rules_keep_sign_and_reject_unknown_prose(self):
        value = lambda x: {"ReturnStep": {"expr": {"NumberLiteral": {"double": x}}}}
        self.assertEqual(numeric_tree.value_steps(value(-0.0)), ["1. Return *-0*<sub>𝔽</sub>."])
        self.assertNotEqual(numeric_tree.value_steps(value(-0.0)), numeric_tree.value_steps(value(0.0)))
        with self.assertRaisesRegex(ValueError, "unsupported numeric step"):
            numeric_tree.value_steps({"YetStep": {"expr": {"YetExpression": {"str": "Return 0.", "block": None}}}})

    def test_numeric_accepting_paths_cover_every_transition(self):
        states, spaces = numeric_grammar.compile_grammar(self.data)
        rows = numeric_automaton.minimize(states)
        missing = {(i, c) for i, (_, row) in enumerate(rows) for c in row}
        self.assertEqual(len(missing), 193)
        for text in numeric_probes.witnesses(rows):
            i = 0
            path = []
            for ch in text:
                c = numeric_automaton.SPACE if ord(ch) in spaces else ord(ch)
                if c not in rows[i][1]:
                    break
                path.append((i, c))
                i = rows[i][1][c][0]
            else:
                if rows[i][0] != "Incomplete":
                    missing.difference_update(path)
        self.assertFalse(missing)
        with self.assertRaisesRegex(ValueError, "outside every accepting path"):
            list(numeric_probes.witnesses([*rows, ("Incomplete", {})]))

    def test_exact_one_unit_values_and_bad_observations(self):
        spaces, cases = numeric_probes.corpus()
        self.assertEqual(len(cases), len(set(cases)))
        expected = sorted([[i, "0", "0"] for i in spaces] + [[48 + i, str(i), str(i)] for i in range(10)])
        for altered in (expected[:-1], expected + [[0x85, "0", "0"]], [[9, "-0", "0"], *expected[1:]]):
            with self.assertRaisesRegex(ValueError, "wrong one-unit"):
                numeric_probes.check_sweep("example", altered, spaces)
        for bad in (None, [None], [0, "0"], ["NaN", None], ["-0", "-0"], ["0", "01"], ["1", True]):
            with self.assertRaises(ValueError):
                numeric_probes.observation(bad)

    def test_wrong_sign_digit_or_acceptance_does_not_replay(self):
        spaces = numeric_grammar.spaces(self.data)
        right, wrong = [], []
        for s, actual in [("-010", ["-10", "10"]), ("0xFa", ["250", "249"]),
                          ("1e0", ["1", "1"]), ("-.5", [None, None]), ("1\ud800", ["1", None])]:
            case = numeric_probes.Case(s)
            right.append((case, numeric_probes.predict(s, spaces)[1]))
            wrong.append((case, numeric_probes.observation(actual)))
        with TemporaryDirectory(dir=TARGET) as tmp:
            self.assertEqual(classify(numeric_probes.NUMERIC, right + wrong, Path(tmp)), set(wrong))

    def test_no_separator_reenable_or_forgotten_grammar_argument(self):
        for replacement in ("[+Sep]", "[?Sep]", ""):
            with self.subTest(replacement=replacement), self.assertRaisesRegex(ValueError, "Sep"):
                changed = self.raw.replace("SignedInteger[~Sep]", "SignedInteger" + replacement)
                numeric_grammar.generate(changed)

    def test_conflicting_meaning_or_unsupported_recursion(self):
        g = self.data["productions"]
        args = g["ExponentIndicator"]["alternatives"]
        before = args[0]
        args[0] += " `1`"
        with self.assertRaisesRegex(ValueError, "ambiguous"):
            numeric_grammar.compile_grammar(self.data)
        args[0] = before
        g["StrNumericLiteral"]["alternatives"].append("StringNumericLiteral")
        with self.assertRaisesRegex(ValueError, "unsupported recursion"):
            numeric_grammar.compile_grammar(self.data)

    def test_positional_rules_need_both_multipliers_in_every_base(self):
        rows = self.data["MV"]
        for radix in digit_schema.KINDS:
            for suffix in (" NumericLiteralSeparator", ""):
                key, = (k for k, v in rows.items()
                        if f"{radix}Digits :: {radix}Digits{suffix} {radix}Digit<" in v)
                changed = dict(rows)
                changed[key] = re.sub("× [0-9]+", "× 3", rows[key])
                with self.subTest(step=rows[key]), self.assertRaisesRegex(ValueError, "inconsistent digit values"):
                    numeric_grammar.compile_grammar(dict(self.data, MV=changed))
                with self.assertRaisesRegex(ValueError, "duplicate"):
                    digit_schema.digit_values(dict(rows, repeated=rows[key]))

    def test_number_and_integer_grammars_are_checked_together(self):
        with self.assertRaisesRegex(ValueError, "missing from Number"):
            numeric_grammar.generate(self.raw.replace("StrWhiteSpace? StrNumericLiteral StrWhiteSpace?",
                                                      "StrNumericLiteral"))
        with self.assertRaisesRegex(ValueError, "inconsistent digit values"):
            numeric_grammar.generate(self.raw.replace("× 16)", "× 15)"))
        with self.assertRaisesRegex(ValueError, "whitespace and numeric terminals overlap"):
            numeric_grammar.generate(self.raw.replace("U+0009", "U+0032"))


class ProposalTests(unittest.TestCase):
    def test_invented_intermediate_heap_cannot_justify_an_answer(self):
        case = stage_probes.Case("Honest", True, "Both", "Twice", proposed=True)
        probe = replace(stage_probes.STAGES, certificate=stage_probes.certificate)
        with TemporaryDirectory(dir=TARGET) as tmp:
            path = Path(tmp) / "stamp.hthr"
            probe_results.equations(probe, path, [(case, stage_probes.prediction(case))])
            result = probe_results.check(path)
            self.assertEqual(result.returncode, 0, result.stdout)
            text = path.read_text(encoding="utf-8")
            # Preserve the claimed observation. Only change the revocation
            # bit on the intermediate state for the first field.
            row = next(line for line in text.splitlines() if "let after_x" in line)
            self.assertIn(", false);", row)
            path.write_text(text.replace(row, row.replace(", false);", ", true);")), encoding="utf-8")
            self.assertNotEqual(probe_results.check(path).returncode, 0)

    def test_both_models_see_the_same_program(self):
        cases = list(stage_probes.cases())
        self.assertEqual(len(cases), 257)
        self.assertEqual(len({tuple(c.input()) for c in cases}), len(cases))
        different = []
        for case in cases:
            proposed = replace(case, proposed=True)
            self.assertEqual(case.input(), proposed.input())
            self.assertNotEqual(case.term(), proposed.term())
            if stage_probes.prediction(case) != stage_probes.prediction(proposed):
                different.append(case)
        self.assertFalse(any(case.action in stage_probes.QUERIES for case in different))
        self.assertEqual(len(different), 168)
        for bad in (["Init", True, "target"], ["Lookup", "get", "handler"], ["Trap", "proxy", 1]):
            with self.assertRaises(ValueError):
                stage_probes.event(bad)

    def test_disagreement_checks_the_trace_and_surviving_names(self):
        # The result alone cannot distinguish these three TypeErrors.
        case = stage_probes.Case("RevokeGet", True, "Both", proposed=True)
        lookup = ["Lookup", "isExtensible", "handler"]
        trap = ["Trap", "handler", ["target"]]
        init = ["Init", 0, "proxy"]
        names = [True, True, False, False]

        def row(events, bits):
            return case, stage_probes.observation(["TypeError", events, True, True, bits])

        agreed = row([lookup, trap, init], names)
        self.assertEqual(agreed[1], stage_probes.prediction(case))
        wrong = [row([lookup, trap], names), row([lookup, trap, init], [False] * 4)]
        with TemporaryDirectory(dir=TARGET) as tmp:
            self.assertEqual(classify(stage_probes.STAGES, [agreed, *wrong], Path(tmp)), set(wrong))

    def test_instance_projection_and_edits(self):
        edits = []
        text = nonextensible.pinned()
        output = nonextensible.generate(text, edits=edits)
        verify({nonextensible.OUTPUT: output})
        self.assertEqual(len([line for line in edits if line.startswith("+ ")]), 5)
        self.assertEqual(len([line for line in edits if line.startswith("- ")]), 2)
        self.assertTrue(any(line.startswith("+ 77  step 2.2  ") for line in edits))
        self.assertTrue(any(line.startswith("- 48  step 2.1  ") for line in edits))
        self.assertIn("PrivateFieldAdd → nonextensible.hthr:", "\n".join(edits))
        self.assertIn("rt.field_add(obj, key, value)", output)
        self.assertEqual(nonextensible.generate(text.replace("_obj_", "_receiver_")), output)

    def test_unchanged_and_deleted_steps_must_have_the_same_meaning(self):
        text = nonextensible.pinned()
        # Changing even a deleted line changes the algorithm the edit targets.
        for before, after in [
            ("<del>Perform ?", "<del>Perform !"),
            ("PrivateElementFind(_O_, _P_)", "PrivateElementFind(_P_, _O_)"),
            ("_ctor_.[[Fields]]", "_constructor_.[[Fields]]"),
        ]:
            with self.subTest(before=before), self.assertRaisesRegex(ValueError, "match the base edition"):
                nonextensible.generate(text.replace(before, after, 1))

    def test_proposal_rejects_untranslated_or_reordered_checks(self):
        text = nonextensible.pinned()
        for before, after in [
            ("If ? IsExtensible(", "If ! IsExtensible("),
            ("If ? IsExtensible(", "If IsExtensible("),
            ("is *false*, throw", "is *true*, throw"),
            ("If _methods_ is not empty", "If _methods_ is empty"),
            ("<ins>If _methods_ is not empty, then</ins>", "<ins>If _methods_ is not empty,</ins> then"),
            ("_ctorFunc_.[[Extensible]] is *true*", "_ctorFunc_.[[Extensible]] is *false*"),
            ("<ins>Perform ? HostEnsureCanAddPrivateElement(_obj_).</ins>",
             "<ins>Perform ? HostEnsureCanAddPrivateElement(_ctor_).</ins>"),
        ]:
            with self.subTest(before=before), self.assertRaises(ValueError):
                nonextensible.generate(text.replace(before, after, 1))
        with self.assertRaisesRegex(ValueError, "unreviewed"):
            nonextensible.generate(text + "<ins>one more change</ins>")
        query = "      1. <ins>If ? IsExtensible(_O_) is *false*, throw a *TypeError* exception.</ins>"
        lookup = "      1. Let _entry_ be PrivateElementFind(_O_, _P_)."
        with self.assertRaises(ValueError):
            nonextensible.generate(text.replace(query + "\n" + lookup, lookup + "\n" + query))


class BlockEntryTests(unittest.TestCase):
    def test_grammar_inputs_and_web_conflicts(self):
        programs = list(block_cases.cases())
        self.assertEqual(len(programs), 192)
        self.assertEqual(len({c.input() for c in programs}), len(programs))
        self.assertEqual(len({c.term() for c in programs}), len(programs))
        self.assertEqual(sum(c.invalid() for c in programs), 62)
        self.assertEqual(sum(c.legacy() and not c.invalid() for c in programs), 18)
        for case in programs:
            self.assertEqual(case.input().startswith('"use strict" ;'), case.strict)
            self.assertEqual(case.input().count("case 1 :"), int(case.switch))
            self.assertTrue(case.input().index("return [ f , g ]") < case.input().index("function"))
            self.assertEqual(case.invalid(), str(block_probes.prediction(case)) == "SyntaxError")
            for first in ("name", "length", "keys"):
                self.assertEqual(block_probes.Trial(first, case).input(), [first, case.input()])
        c = programs[0]
        self.assertEqual(list(block_cases.prelude([c, c])), list(block_cases.prelude([c])))
        with self.assertRaisesRegex(ValueError, "conflicting"):
            list(block_cases.prelude([c, replace(c, strict=True)]))

    def test_legacy_keys_do_not_hide_order_or_descriptor_differences(self):
        p = block_probes
        simple = [False, False, True]
        link = [[True, False, True], True, False]
        proto = [[True, False, False], ["constructor"], link]
        order = ["length", "name", "arguments", "caller", "prototype"]
        raw = ["f", 0, simple, simple, order, True, False, proto]
        c = next(block_cases.cases())
        expected = p.prediction(c)
        self.assertNotEqual(p.observation(raw), expected)
        self.assertEqual(p.observation(raw, legacy=True), expected)
        for index, changed in ((2, [True, False, True]), (4, order[::-1]), (5, False), (6, True),
                               (7, None), (7, [proto[0], proto[1], [link[0], False, True]])):
            with self.subTest(index=index):
                row = raw.copy()
                row[index] = changed
                self.assertNotEqual(p.observation(row, legacy=True), expected)
        for index, bad in ((0, 'f")'), (1, True), (1, -1), (1, 2 ** 53), (2, [1, 0, 1]),
                           (4, order + ["caller"]), (4, [None]), (4, ["length", "other"]),
                           (5, 1), (6, "false"), (7, []), (7, [proto[0], [], [link[0], 1, 0]])):
            with self.subTest(index=index), self.assertRaises(ValueError):
                row = raw.copy()
                row[index] = bad
                p.observation(row, legacy=True)

    def test_summary_keeps_other_differences_visible(self):
        p = block_probes
        a, b = list(block_cases.cases())[:2]
        exact = p.prediction(a)
        order = replace(exact, order=tuple(reversed(exact.order)))
        length = replace(exact, length=1)
        mixed = replace(order, constructible=False)
        lines = list(p.summarize([(a, order), (b, order), (a, length), (b, mixed)]))
        self.assertEqual(len(lines), 3)
        self.assertIn("2 × own keys", lines[0])
        self.assertIn("length 1, expected 0", lines[1])
        self.assertIn(str(mixed), lines[2])
        self.assertEqual(list(p.summarize([])), [])
        group = shell_tests.GROUPS["block"]
        self.assertEqual(len(group), 7)
        self.assertTrue(set(group) <= shell_tests.PINS.keys() & shell_tests.LABELS.keys())

    def test_script_mode_uses_only_the_reviewed_switch_exceptions(self):
        header = "/*---\nnegative:\n  phase: runtime\n  type: ReferenceError\n---*/\n"
        valid = "switch (0) { default: async function * x() {} }\nx;"
        self.assertEqual(shell_tests.global_exception(header + valid), "ReferenceError")
        for bad in (valid.replace("x;", "y;"), valid.replace("async function *", "function"),
                    "switch (0) { default: /*{ body }*/ }\nf;"):
            with self.assertRaisesRegex(ValueError, "unreviewed"):
                shell_tests.global_exception(header + bad)

    def test_sources_results_and_projection_proofs(self):
        p = block_probes
        f = block_cases.Case(1, "function", r"\u{066}", "rest", False, True, "function")
        g = replace(f, number=2, kind="generator", previous=None, switch=False)
        a = replace(g, number=3, kind="async", shape="empty", strict=True)
        b = replace(a, number=4, kind="async_generator")
        conflict = replace(f, number=5, strict=True)
        samples = [f, g, a, b, conflict]
        correct = [(x, p.prediction(x)) for x in samples]
        wrong = p.prediction(replace(f, shape="two"))
        order = p.observation(["f", 0, [False, False, True], [False, False, True], ["name", "length"],
                               False, False, None])
        with TemporaryDirectory(dir=TARGET) as tmp:
            path = Path(tmp) / "entry.hthr"
            probe_results.equations(p.BLOCK, path, correct, [(f, wrong), (a, order)])
            source = path.read_text()
            self.assertIn("by_count(1, 2,", source)
            self.assertIn("by_order(", source)
            checked = probe_results.check(path)
            self.assertEqual(checked.returncode, 0, checked.stdout)

            def reject():
                result = probe_results.check(path)
                self.assertNotEqual(result.returncode, 0, result.stdout)
                self.assertIn("entry.hthr:", result.stdout)

            for old, new in (("case 1 :", "case 2 :"), ("sample_1.legacy() = true", "sample_1.legacy() = false"),
                             ("by_count(1, 2,", "by_count(1, 3,")):
                self.assertIn(old, source)
                path.write_text(source.replace(old, new, 1))
                reject()
            for proposals, differences in (([(f, wrong)], []), ([(a, order)], []), (correct, [correct[0]])):
                probe_results.equations(p.BLOCK, path, proposals, differences)
                reject()


class LocalBindingTests(unittest.TestCase):
    def test_local_coverage_and_decoder(self):
        p = local_probes
        cases = list(p.cases())
        self.assertEqual(len(cases), 443)
        self.assertEqual(len(set(cases)), len(cases))
        self.assertEqual(len({c.term() for c in cases}), len(cases))
        self.assertEqual(len({tuple(c.input()) for c in cases}), len(cases))
        for c in cases:
            self.assertFalse(c.op == "delete" and c.strict)
            self.assertTrue(c.change == "Keep" or c.scene == "EvalName")
            self.assertTrue(p.prediction(c).startswith("Observation::mk("))
        sample = [["throw", "TypeError"], ["throw", "ReferenceError"], ["ok", "outer"], 1, True, ["ok", False]]
        self.assertEqual(p.observation(sample),
                         "Observation::mk(Err(Object(1)), Err(Object(2)), Ok(Symbol(0)), 1, Some(true), "
                         "Some(Ok(false)), [TypeError, ReferenceError])")
        for i, bad in [(0, ["ok", 0]), (0, ["return", True]), (0, ["throw", "Error"]),
                       (1, ["ok", ["typeof", "nil"]]), (2, ["outer"]), (3, True), (3, -1),
                       (4, 1), (5, ["ok", "void"]), (5, 0)]:
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                p.observation(sample[:i] + [bad] + sample[i + 1:])
        for row in (None, {}, sample[:-1], sample + [None]):
            with self.assertRaises(ValueError):
                p.observation(row)

    def test_global_eval_collision_requires_a_runtime_error(self):
        p = shell_tests
        self.assertEqual(len(p.GROUPS["locals"]), 2)
        self.assertTrue(set(p.GROUPS["locals"]) <= p.PINS.keys() & p.LABELS.keys())
        header = "/*---\nnegative:\n  phase: runtime\n  type: SyntaxError\n---*/\n"
        statement = "let x;\n// global scope\neval('var x;');"
        s = p.test_source(header + statement, False)
        self.assertTrue(s.endswith(statement))
        self.assertLess(s.index('("running")'), s.index(header))
        self.assertEqual(s.count("eval("), 1)
        for invalid in ("eval('var x;');", statement + "\nthrow 1;", "let x; var x;"):
            with self.assertRaisesRegex(ValueError, "unreviewed"):
                p.test_source(header + invalid, False)
        error = p.global_exception(header + statement)
        self.assertEqual(error, "SyntaxError")
        self.assertEqual(p.exception_result(1, "running", "SyntaxError: redeclaration", error), "ok")
        self.assertNotEqual(p.exception_result(1, "", "SyntaxError: redeclaration", error), "ok")
        self.assertNotEqual(p.exception_result(1, "running", "ReferenceError: x", error), "ok")

    def test_retained_target_and_exception_precedence(self):
        p = local_probes
        normal = p.Case("EvalName", True, "&&=", False, "DropAndWrite", False)
        strict = replace(normal, strict=True)
        tdz = p.Case("BeforeConst", "void", "=", False, "Keep", True)
        read = replace(tdz, op="||=")
        silent = p.Case("SelfName", "void", "=", False, "Keep", False)
        const = p.Case("ConstName", False, "=", False, "Keep", False)
        ok, changed, parent = ["ok", "new"], ["ok", "changed"], ["ok", "outer"]
        absent, readonly = ["throw", "ReferenceError"], ["throw", "TypeError"]
        for c, expected in [
            (normal, [ok, ok, changed, 1, True, ["ok", True]]),
            (strict, [absent, changed, changed, 1, True, ["ok", False]]),
            (tdz, [["throw", "RangeError"], absent, parent, 1, None, None]),
            (read, [absent, absent, parent, 0, None, None]),
            (silent, [ok, ["ok", "self"], parent, 1, None, None]),
            (const, [readonly, ["ok", False], parent, 1, None, None]),
        ]:
            self.assertEqual(p.proposal(c), expected)
        cases = [normal, strict, tdz, read, silent, const, replace(const, fails=True), replace(normal, fails=True),
                 replace(silent, strict=True), replace(normal, old=False), replace(tdz, op="typeof", fails=False),
                 replace(normal, op="delete", change="Keep"), replace(normal, op="=", change="Drop")]
        positives = [(c, p.prediction(c)) for c in cases]
        negatives = [(normal, p.observation([ok, ok, ok, 1, True, ["ok", False]])),
                     (strict, p.prediction(normal)), (tdz, p.prediction(read)),
                     (const, p.observation([readonly, ["ok", False], parent, 0, None, None]))]
        with TemporaryDirectory(dir=TARGET) as tmp:
            file = Path(tmp) / "locals.hthr"
            probe_results.equations(p.LOCAL, file, positives, negatives)
            result = probe_results.check(file)
            self.assertEqual(result.returncode, 0, result.stdout)
            # The final answer did not change. Falsify the intermediate
            # deletion, which the remaining proof must also certify.
            proof = file.read_text(encoding="utf-8")
            step = "drop_and_write(h, s with {calls = 1}, d, w, Refl(), Refl())"
            self.assertIn(step, proof)
            disturbed = step.replace(", d,", ", d with {deleted = Some(false)},")
            file.write_text(proof.replace(step, disturbed, 1), encoding="utf-8")
            result = probe_results.check(file)
            self.assertNotEqual(result.returncode, 0, result.stdout)
            self.assertIn("`Refl()` proves an equality only", result.stdout)


class ScopeTests(unittest.TestCase):
    def test_modes_and_events(self):
        rows = list(scope_probes.cases())
        self.assertEqual(len(rows), 360)
        self.assertEqual(len({case.term() for case in rows}), len(rows))
        self.assertEqual(sum(c.proxy for c in rows), 287)
        for case in rows:
            self.assertFalse(case.op == "delete" and case.strict)
            self.assertTrue(scope_probes.prediction(case).startswith("Observation::mk("))
        for event in (["table", "unknown"], ["marker", 2], ["set", "inner"], ["get", "outer", True], "glob"):
            with self.subTest(event=event), self.assertRaises(ValueError):
                scope_probes.event(event)
        sample = [["ok", True], [], [], None, None, False, True]
        for i, bad in [(0, ["ok", "error"]), (1, False), (2, ["ReferenceError"]), (3, []),
                       (4, ["accessor", 2, None, True, True]), (5, 1), (6, 0)]:
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                scope_probes.observation(sample[:i] + [bad] + sample[i + 1:])

    def test_same_answer_different_binding(self):
        direct = scope_probes.Case("??=", "HideNext", None, True, False)
        expanded = replace(direct, op="??")
        table = [["table", "inner"], ["marker", "mask"]]
        old = ["data", None, True, True, True]
        new = ["data", "replacement", True, True, True]

        def trace(events, inner, outer):
            return scope_probes.observation([["ok", "replacement"], events, [], inner, outer, True, True])

        once = trace([*table, "right"], new, old)
        twice = trace([*table, *table, "right"], old, new)
        late = trace([*table, "right", *table], old, new)
        self.assertEqual(scope_probes.prediction(direct), once)
        self.assertEqual(scope_probes.prediction(expanded), twice)
        probes = [direct, expanded, replace(direct, proxy=True), replace(expanded, proxy=True),
                  replace(direct, scene="EraseAtMarker"), replace(direct, scene="EraseAtTable", strict=False),
                  replace(direct, op="delete", scene="Locked", strict=False, proxy=True)]
        with TemporaryDirectory(dir=TARGET) as tmp:
            file = Path(tmp) / "scopes.hthr"
            positives = [(case, scope_probes.prediction(case)) for case in probes]
            negatives = [(direct, twice), (expanded, once), (direct, late), (expanded, late)]
            probe_results.equations(scope_probes.SCOPES, file, positives, negatives)
            result = probe_results.check(file)
            self.assertEqual(result.returncode, 0, result.stdout)
            # Keep the same final result, but falsify the state at which
            # GetBindingValue should start. This must fail independently.
            certificate = file.read_text(encoding="utf-8")
            good = "let selected := c.checkpoint(true, [Table(Object(1)), Marker(Object(2))], []);"
            self.assertIn(good, certificate)
            bad = good.replace("true", "false")
            file.write_text(certificate.replace(good, bad, 1), encoding="utf-8")
            result = probe_results.check(file)
            self.assertNotEqual(result.returncode, 0, result.stdout)
            self.assertIn("`Refl()` proves an equality only", result.stdout)


class SuperTests(unittest.TestCase):
    def test_super_inputs_and_events(self):
        rows = list(super_probes.cases())
        self.assertEqual(len(rows), 246)
        self.assertEqual(len({case.term() for case in rows}), len(rows))
        for case in rows:
            self.assertTrue(super_probes.prediction(case).startswith("Observation::mk("))
        thrown = [["throw", "error"], ["index"], ["ReferenceError"], 0]
        for index, bad in [(0, ["ok", "error"]), (0, ["throw", None]), (1, [["get", True, "receiver"]]),
                           (1, [["set", 14, "receiver", None]]), (1, [["convert", "key", "string"]]),
                           (2, ["RangeError"]), (3, True), (3, 5)]:
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                super_probes.observation(thrown[:index] + [bad] + thrown[index + 1:])

    def test_saved_prototype_and_wrong_predictions(self):
        case = super_probes.Case("??=", "ViaText", "EveryStep", None, True)
        rows = [case, super_probes.Case("delete", "ViaText", "BeforeSuperFail", None, True),
                super_probes.Case("=", "Named", "NoSetter", None, True),
                super_probes.Case("read", "ViaToken", "NullBase", None, True)]
        expected = [(c, super_probes.prediction(c)) for c in rows]
        convert = ["convert", "key", ["string"]]

        def trace(read, write, extra, final):
            events = ["index", convert, ["get", 10 + read, "receiver"], "right", *extra,
                      ["set", 15 + write, "receiver", "replacement"]]
            return case, super_probes.observation([["ok", "replacement"], events, [], final])

        saved = trace(1, 1, [], 4)
        self.assertEqual(saved, expected[0])
        alternatives = [trace(0, 0, [], 4), trace(2, 2, [], 4), trace(2, 2, [convert], 2), trace(1, 4, [convert], 2)]
        with TemporaryDirectory(dir=TARGET) as tmp:
            file = Path(tmp) / "super_members.hthr"
            probe_results.equations(super_probes.SUPER, file, expected, alternatives)
            result = probe_results.check(file)
            self.assertEqual(result.returncode, 0, result.stdout)
            # A bad prediction cannot certify itself, nor can we count a
            # duplicate of the correct observation as a difference.
            probe_results.equations(super_probes.SUPER, file, alternatives[:1])
            self.assertIn("`Refl()` proves an equality only", probe_results.check(file).stdout)
            probe_results.equations(super_probes.SUPER, file, [saved], [saved])
            self.assertIn(": error:", probe_results.check(file).stdout)


class AssignmentTests(unittest.TestCase):
    def test_deletion_sees_the_effects_of_key_conversion(self):
        rows = list(delete_probes.cases())
        self.assertEqual(len(rows), 48)
        self.assertEqual(len({case.term() for case in rows}), len(rows))
        predictions = [(case, delete_probes.prediction(case)) for case in rows]
        null = Case("delete", "NullThrowKey", None, False)
        undefined = Case("delete", "UndefinedBase", None, True)
        first = ["accessor", 2, 3, False, True]
        index = ["base", "index"]
        early = [*index, ["convert", "key", "string"]]
        correct = observation([["throw", "error"], index, ["TypeError"], first, None, None])
        for c in [null, undefined]:
            self.assertIn((c, correct), predictions)
        alternatives = [
            (null, observation([["throw", None], early, [], first, None, None])),
            (undefined, observation([["throw", "error"], early, ["TypeError"], first, None, None])),
            (Case("delete", "LockByKey", None, True), observation([["ok", True], early, [], None, None, None])),
        ]
        with TemporaryDirectory(dir=TARGET) as tmp:
            file = Path(tmp) / "deletions.hthr"
            probe_results.equations(delete_probes.DELETIONS, file, predictions, alternatives)
            result = probe_results.check(file)
            self.assertEqual(result.returncode, 0, result.stdout)

    def test_cases_and_error_observations(self):
        all_cases = list(cases())
        self.assertEqual(len(set(all_cases)), 220)
        self.assertIn(Case("??=", "ChangeKey", None, True), all_cases)
        self.assertIn(Case("??=", "ChangeKey", False, True), all_cases)
        failure = [["throw", "error"], ["base", "index"], ["TypeError"], None, None, None]
        self.assertIn("Err(Object(10)), [Base, Index], [TypeError]", observation(failure))
        for index, bad in [(0, ["ok", "error"]), (1, ["convert:number"]), (2, ["BadType"]),
                           (3, ["accessor", True, 3, True, True]), (4, ["data", 0, 1, True, False])]:
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                observation(failure[:index] + [bad] + failure[index + 1:])

    def test_test262_modes_and_pins(self):
        self.assertEqual(modes("flags: [onlyStrict]"), [True])
        self.assertEqual(modes("flags: [noStrict]"), [False])
        self.assertEqual(modes("flags: [generated]"), [False, True])
        with self.assertRaisesRegex(ValueError, "flags"):
            modes("flags: [module]")
        with self.assertRaisesRegex(ValueError, "unrecognized negative"):
            test_source("negative:\n  phase: runtime\n  type: RangeError", False)
        with self.assertRaisesRegex(ValueError, "unreviewed global SyntaxError"):
            test_source("negative:\n  phase: runtime\n  type: SyntaxError", False)
        with TemporaryDirectory(dir=TARGET) as tmp:
            root = Path(tmp)
            (root / "harness").mkdir()
            for name in ["sta.js", "assert.js"]:
                (root / "harness" / name).write_text("throw 0;")
            with self.assertRaisesRegex(ValueError, "unmodified"):
                inputs(root, LOGICAL)

    def test_async_script_must_signal_completion(self):
        source = "// flags below\n/*---\nflags: [async]\n---*/\npromise.then($DONE, $DONE);\n"
        self.assertEqual(modes(source), [False, True])
        with self.assertRaisesRegex(ValueError, "completion handler"):
            test_source(source, False)
        done = "function $DONE() { print('Test262:AsyncTestComplete'); }\n"
        self.assertEqual(test_source(source, False, done=done), done + source)
        program = test_source(source, True, node=True, done=done)
        self.assertIn("globalThis.print", program)
        self.assertNotIn('"ok"', program)

    def test_global_script_and_only_pinned_helpers(self):
        code = "var x = 1;\nif (delete x) throw 0;"
        script = test_source(code, False)
        self.assertTrue(script.startswith(code))
        self.assertNotIn("eval", script)
        node = test_source(code, False, node=True)
        self.assertIn("runInThisContext", node)
        self.assertNotIn("eval", node)
        fresh = test_source(code, False, node=True, fresh=True)
        self.assertIn("runInNewContext", fresh)
        self.assertNotIn("eval", fresh)
        self.assertNotIn("$262", fresh)
        realm = test_source("var g = $262.createRealm().global;", True, node=True, fresh=True)
        self.assertIn("$262: globalThis.$262", realm)
        self.assertNotIn("require(", realm.split("runInNewContext(", 1)[1])
        self.assertEqual(test_source(code, False, fresh=True), script)
        self.assertTrue(test_source("let y;", True, harness="helper();\n").startswith('"use strict";\nhelper();\n'))
        helpers = {"compareArray.js": "compare;", "proxyTrapsHelper.js": "proxy;"}
        include = "includes: [compareArray.js, proxyTrapsHelper.js]"
        self.assertEqual(includes(include, helpers, WITH), "compare;proxy;")
        for line in (include + "\n" + include, "includes: [compareArray.js, compareArray.js]",
                     "includes: [missing.js]", "includes: [../compareArray.js]"):
            with self.assertRaises(ValueError):
                includes(line, helpers, WITH)
        with self.assertRaises(ValueError):
            includes(include, helpers, LOGICAL)

    def test_replay_the_matching_subset_without_accepting_a_second_conversion(self):
        case = Case("??=", "ChangeKey", None, False)
        conversion = ["convert", "key", "string"]
        events = ["base", "index", conversion, ["get", "child"], "right"]

        def row(writes, prefix=events):
            return case, observation([["ok", "replacement"], prefix + writes, [],
                                      ["accessor", 2, 3, False, True], None, ["accessor", None, 4, False, True]])

        write = [["set", 3, "child", "replacement"]]
        saved = row(write)
        rejected = [row([conversion, ["set", 4, "child", "replacement"]])]
        for wrong in [["convert", "child", "string"], ["convert", "key", "default"]]:
            rejected.append(row(write, events[:2] + [wrong] + events[3:]))
        with TemporaryDirectory(dir=TARGET) as tmp:
            self.assertEqual(classify(ASSIGNMENTS, [*rejected, saved], Path(tmp)), set(rejected))
            with self.assertRaises(ValueError):
                classify(ASSIGNMENTS, [(case, "unboundName")], Path(tmp))


class Check(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory(dir=TARGET)
        self.addCleanup(temp.cleanup)
        self.directory = Path(temp.name)
        self.file = self.directory / OUTPUT.name
        for file in DIRECTORY.glob("*.hthr"):
            shutil.copy(file, self.directory)

    def check(self, file, *options):
        return subprocess.run(
            [ROOT / "scripts/capped", TARGET / "release/heather", "check", "--cache",
             TARGET / "k1-cache", "--root", self.directory, self.directory / file, *options],
            cwd=ROOT, text=True,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )

    def test_date_hint_proofs_replay_in_the_reference_kernel(self):
        wire = self.directory / "date.k1"
        result = self.check("date_laws.hthr", "--wire-out", wire)
        self.assertEqual(result.returncode, 0, result.stdout)
        replay = subprocess.run(
            [ROOT / "scripts/capped", TARGET / "release/heather", "replay", "--json", wire],
            cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        )
        self.assertEqual(replay.returncode, 0, replay.stdout + replay.stderr)
        report = json.loads(replay.stdout)
        self.assertFalse(report["unfinished"])
        self.assertFalse(report["dependent"])
        self.assertEqual(report["axioms"], 0)

    def reject_mutation(self, file, old, wrong, law):
        path = self.directory / file.name
        source = file.read_text()
        self.assertEqual(source.count(old), 1)
        path.write_text(source.replace(old, wrong))
        try:
            valid = self.check(path.name)
            self.assertEqual(valid.returncode, 0, valid.stdout)
            failed = self.check(law)
            self.assertNotEqual(failed.returncode, 0, failed.stdout)
            self.assertIn(law + ":", failed.stdout)
        finally:
            path.write_text(source)

    def test_instantiation_laws_reject_wrong_function_objects(self):
        source = instantiation_model.RULES
        env = DIRECTORY / "instantiation_inputs.hthr"
        for file, old, wrong in (
            (source, "q, FunctionPrototype, ps, q.site.outer", "q, GeneratorFunctionPrototype, ps, q.site.outer"),
            (source, "q, AsyncFunctionPrototype, ps, ModuleCode", "q, AsyncFunctionPrototype, ps, q.site.outer"),
            (env, "false, q.environment, q.private_env", "false, q.environment, None"),
            (env, "FunctionFormals(Parsed::group(ps))", "FunctionFormals(EmptyGroup)"),
            (env, "writable, enumerable, configurable));", "writable, enumerable, true));"),
            (env, "q.realm.intrinsic(ObjectPrototype)", "q.realm.intrinsic(GeneratorPrototype)"),
        ):
            with self.subTest(change=old):
                self.reject_mutation(file, old, wrong, "instantiation_laws.hthr")

    def test_constructor_proofs_reject_changed_links_and_installation(self):
        for old, wrong in (
            ("ECMAScriptCall => ECMAScriptConstruct", "ECMAScriptCall => BuiltinConstruct"),
            ("Some(existing) => (existing, None)", "Some(existing) => (next, None)"),
            ("Object(t.id), writable, false, true", "Object(next), writable, false, true"),
            ("Object(id), writable, false, false", "Object(id), writable, false, true"),
            ("None => true", "None => false"),
            ("t.construct.is_some()) = false", "t.construct.is_some()) = true"),
            ("Object(id) => has_construct(id)", "Object(id) => true"),
        ):
            with self.subTest(change=old):
                self.reject_mutation(PROMOTION, old, wrong, "promotion_laws.hthr")

    def test_compiling_suspensions_preserves_exit_and_every_resume(self):
        for file, old, wrong, proof in (
            ("syntax", "Normal(None) => Some(Ok(EmptyResult))",
             "Normal(None) => Some(Ok(EndValue(Undefined)))", "compile"),
            ("syntax", "Some(_) => None", "Some(_) => Some(Ok(EmptyResult))", "compile"),
            ("syntax", "    _ => None,", "    _ => Some(Ok(UnusedResult)),", "compile"),
            ("machine", "End(ok.witness)", "End(Ok(EmptyResult))", "compile"),
            ("machine", "YieldValue(v, false", "YieldValue(v, true", "compile"),
            ("machine", "f(m), ok(m)", "f(Ok(None)), ok(Ok(None))", "compile"),
            ("machine", "Passing(v, d, more", "Passing(v, false, more", "history"),
            ("machine", "g.continue_with(k, m)", "g.continue_with(k, Ok(None))", "history"),
        ):
            with self.subTest(file=file, change=old):
                self.reject_mutation(DIRECTORY / f"generator_{file}.hthr", old, wrong, f"generator_{proof}.hthr")

    def test_block_proofs_require_the_right_capture_and_restoration_order(self):
        for old, wrong, proof in (
            ("Some(s.lexical)", "Some(s.next)", "frame"),
            ("chunk.web, s.next, s.private_env", "chunk.web, s.next, None", "frame"),
            ("lexical = old", "lexical = u.lexical", "restore"),
            ("k(c, u with", "k(c, s with", "restore"),
        ):
            with self.subTest(old=old):
                self.reject_mutation(STATEMENT_BLOCKS, old, wrong, f"statement_{proof}.hthr")
        for old, wrong, proof in (
            ("u.slots(t.lexical)", "u.slots(s.lexical)", "exit"),
            ("u.slots(t.lexical)", "t.slots(t.lexical)", "exit"),
            ("lexical = old", "lexical = v.lexical", "exit"),
            ("k(r, v with", "k(c, v with", "exit"),
            ("k(r, v with", "k(r, u with", "exit"),
        ):
            with self.subTest(old=old):
                self.reject_mutation(disposal.BLOCKS, old, wrong, f"resource_{proof}.hthr")

    def test_declaration_laws_need_the_right_name_value_state_and_order(self):
        for old, wrong, client in (
            ('JSString::ascii("yield")', 'JSString::ascii("await")', "declaration_self"),
            ("list(λ _ => last(done, exit), exit)", "last(λ _ => list(done, exit), exit)", "declaration_list"),
            ("dispatch(ref, Undefined", "dispatch(ref, Null", "declaration_ready"),
            ("make(name, λ obj", 'make(JSString::ascii("x"), λ obj', "declaration_ready"),
            ("λ init => insist(init, λ _ => done(Empty), u)",
             "λ init => insist(init, λ _ => done(Empty), t)", "declaration_ready"),
            ("bind(read.value, q.running(t)", "bind(Undefined, q.running(t)", "declaration_effects"),
        ):
            with self.subTest(before=old):
                self.reject_mutation(DECLARATION_STEPS, old, wrong, client + ".hthr")

    def test_draft_proofs_require_the_saved_handle_and_the_registered_state(self):
        for old, wrong, client in (
            ("list(Using(g, SyncDispose)", "list(Using(g, AsyncDispose)", "declaration_using"),
            ("Plain => write(u)", "Plain => write(t)", "declaration_agreement"),
            ("g.at_handle(handle, add)", "g.at_handle(0, add)", "declaration_registration"),
            ("λ _ => write, exit, u", "λ _ _ => write(u), exit, u", "declaration_registration"),
            ("λ init => propagate(init, λ _ => done(Unused), exit, w)",
             "λ init => insist(init, λ _ => done(Unused), w)", "declaration_registration"),
        ):
            with self.subTest(before=old):
                self.reject_mutation(resource_declaration.OUTPUT, old, wrong, client + ".hthr")

    def test_live_declarations_need_the_reserved_record_and_actual_value(self):
        for module, old, wrong, client in (
            ("live_record", "Some(_) => d.methods(s.lexical)",
             "Some(_) => d.methods(s.next)", "live_lookup"),
            ("live_record", "replace_record<S, A>(id);", "replace_record<S, A>(Succ(id));", "live_lookup"),
            ("record_access", "env.initialize_binding(name, value,", "env.initialize_binding(name, Undefined,", "binding_tdz"),
            ("record_access", "Some(Ok(v)) => (Ok(v), s)", "Some(Ok(v)) => (Ok(Null), s)", "declarative_scope"),
            ("live_entry", "block(b.chunk(keyword, xs, valid), slot, λ _ => body)", "body", "live_copy"),
        ):
            with self.subTest(module=module, before=old):
                self.reject_mutation(DIRECTORY / f"{module}.hthr", old, wrong, client + ".hthr")

    def test_live_cleanup_keeps_the_handle_wait_and_both_errors(self):
        for module, old, wrong, client in (
            ("live_record", "Some(id),", "Some(Succ(id)),", "live_resources"),
            ("live_resources", "Immutable(true), Some(v)", "Immutable(false), Some(v)", "live_null"),
            ("disposal_driver", "λ k => d.pause(rest(k))", "λ k => rest(k)", "disposal_direct"),
            ("disposal", "Suppress(fields(x, y)", "Suppress(fields(y, x)", "live_cleanup"),
            ("disposal", 'JSString::ascii("error")', 'JSString::ascii("suppressed")', "live_suppression"),
        ):
            with self.subTest(module=module, before=old):
                self.reject_mutation(DIRECTORY / f"{module}.hthr", old, wrong, client + ".hthr")

    def test_module_proofs_require_the_named_export_and_actual_initialization(self):
        for file, old, new, law in (
            (STATEMENTS, "Normal(None) => k(Record::mk(Normal(Some(Undefined)), None), t)",
             "Normal(_) => k(Record::mk(Normal(Some(Undefined)), None), t)", "module_items"),
            (STATEMENTS, "Normal(Some(Undefined)), None), t)", "Normal(Some(Undefined)), None), s)", "module_items"),
            (STATEMENTS, "Run<S, R> { sequence }", "Run<S, R> { λ a b => sequence(b, a) }", "module_items"),
            (DECLARATION_STEPS, "Normal(None), None), s)", "Normal(Some(Undefined)), None), s)", "module_exports"),
            (DECLARATION_STEPS, "q.ops.put_value(Located(ref), value)", "q.ops.put_value(Immediate(value), value)",
             "module_initialize"),
            (DECLARATION_STEPS, "insist(base.initialize_binding(name, value), λ _ => done(()), s)",
             "propagate(base.initialize_binding(name, value), done, exit, s)", "module_initialize"),
            (DECLARATION_STEPS, "Names::class_name(decl) == Names::marker", "false", "module_default"),
            (DECLARATION_STEPS, 'make(JSString::ascii("default"),', "make(Names::marker,", "module_default"),
            (DECLARATION_STEPS, "q, Names::marker, v, Some(q.running(t).head)",
             'q, JSString::ascii("default"), v, Some(q.running(t).head)', "module_default"),
            (DECLARATION_STEPS, "q.ops.get_value(ref), λ read => finish(read.value)",
             "q.ops.get_value(ref), λ read => finish(Undefined)", "module_default"),
        ):
            with self.subTest(change=old):
                self.reject_mutation(file, old, new, law + ".hthr")

    def test_statement_list_proofs_need_both_states_and_the_original_payload(self):
        for old, wrong, law in (
            ("item(λ c u => k(c.update_empty(x), u), t)", "item(λ c u => k(c.update_empty(x), u), s)", "sequence"),
            ("c.update_empty(x), u", "c.update_empty(x), t", "sequence"),
            ("c.update_empty(x), u", "c.update_empty(None), u", "sequence"),
            ("_ => k(prior, t)", "_ => item(k, t)", "sequence"),
            ("fn empty_statement<S, R> → Run<S, R> { λ k s => k(Record::mk(Normal(None)",
             "fn empty_statement<S, R> → Run<S, R> { λ k s => k(Record::mk(Normal(Some(Undefined))", "empty"),
        ):
            with self.subTest(before=old):
                self.reject_mutation(STATEMENTS, old, wrong, f"statement_{law}.hthr")

    def test_statements_preserve_target_final_state_and_earlier_throw(self):
        for old, wrong, proof in (
            ("effect = Breaking(value)", "effect = Continuing(value)", "statement_payload"),
            ("effect = Continuing(value)", "effect = Continuing(value), target = None", "statement_payload"),
            ("Normal(None) => c with", "Normal(_) => c with", "statement_payload"),
            ("handle(x, finish, t)", "handle(Undefined, finish, t)", "statement_finally"),
            ("handle(x, clean, t)", "handle(x, clean, s)", "statement_finally"),
            ("block(clean, s)", "block(finish, s)", "statement_finally"),
            ("_ => clean(b, t)", "_ => clean(b, s)", "statement_finally"),
        ):
            with self.subTest(old=old):
                self.reject_mutation(STATEMENTS, old, wrong, proof + ".hthr")

    def test_generator_parameter_depends_on_default_write_and_lookup_time(self):
        for old, wrong, law in (
            ("argument(args) = Undefined", "argument(args) = Null", "generator_order"),
            ("Realms::key, d.replacement, true", "Realms::key, Object(1), true", "generator_parameter"),
            ("bind_parameter(d.outcome)", "bind_parameter(Ok(Undefined))", "generator_parameter"),
            ("OtherProto(1) => 3", "OtherProto(1) => 1", "generator_timing"),
            ("q.at_time(time, d, mode)", "q.at_time(BeforeInit, d, mode)", "generator_timing"),
            ("out.snd.heap.own(0", "q.initial().heap.own(0", "generator_timing"),
        ):
            with self.subTest(change=old):
                self.reject_mutation(DIRECTORY / "generator_scene.hthr", old, wrong, law + ".hthr")

    def test_generator_entry_depends_on_arguments_freshness_and_saved_context(self):
        for old, wrong in (
            ("instantiate(func, args)", "instantiate(func, [])"),
            ("entry.construct(node, func, t)", "entry.construct(node, func, s)"),
            ("entry.ops, func, generator_proto", "entry.ops, func, OtherProto(0)"),
            ("GeneratorContextName, GeneratorBrandName", "GeneratorBrandName, GeneratorBrandName"),
            ("entry.install(node, id, t)", "entry.install(node, id, s)"),
            ("(id, None, SuspendedStart", "(id, Some(JSString::ascii(\"g\")), SuspendedStart"),
            ("FromSyntax(node,", "FromSyntax(node with { id = 0 },"),
            ("top = saved.context", "top = w.stack.top"),
            ("returned(Object(id))", "thrown(Object(id))"),
        ):
            with self.subTest(change=old):
                self.reject_mutation(GENERATOR_BODY, old, wrong, "generator_entry.hthr")

    def test_start_requires_context_completion_and_all_three_exits(self):
        for old, wrong, law in (
            ("generator = Some(initial.id)", "generator = None", "generator_create"),
            ("Slots::mk(initial.brand", "Slots::mk(None", "generator_create"),
            ("evaluate(node)", "evaluate(node with { id = 0 })", "generator_install"),
            ("Ok(_) => c.result(Undefined, true)", "Ok(_) => c.result(Null, true)", "generator_publish"),
            ("Err(Returned(v)) => c.result(v, true)", "Err(Returned(v)) => c.result(v, false)", "generator_epilogue"),
            ("Err(Raised(e)) => Iteration::resume(Err(e))", "Err(Raised(e)) => Eval::pure(e)", "generator_epilogue"),
            ("a.leave(active, Completed)", "a.leave(active, Executing)", "generator_publish"),
        ):
            with self.subTest(change=old):
                self.reject_mutation(GENERATOR_START, old, wrong, law + ".hthr")

    def test_string_iterator_must_step_by_code_points(self):
        for old, wrong, law in (
            ("vm.require_object_coercible(receiver)", "Eval::pure(())", "string_capture"),
            ("vm.to_string(symbol, digits, receiver)", "vm.to_string(symbol, digits, Null)", "string_trace"),
            ("vm.to_string(symbol, digits, receiver)", "vm.to_string(proto, digits, receiver)", "string_capture"),
            ("position + cp.count", "position + 1", "string_yields"),
            ("substring(text, position, next)", "substring(text, next, next)", "string_yields"),
            ("YieldValue(Str(item), false", "YieldValue(Str(item), true", "string_yields"),
            ("Ok(_) => Ok(next)", "Ok(_) => Ok(position)", "string_yields"),
            ("Err(e) => Err(e)", "Err(_) => Ok(next)", "string_yields"),
            ("normal(UnusedResult)", "normal(EndValue(Undefined))", "string_yields"),
            ("%StringIteratorPrototype%", "%MapIteratorPrototype%", "string_trace"),
        ):
            with self.subTest(change=old):
                self.reject_mutation(STRING_ITERATOR, old, wrong, law + ".hthr")

    def test_generator_yield_and_branded_calls_need_the_right_message(self):
        for file, old, wrong, law in (
            (GENERATOR_YIELD, "SuspendedYield(k)", "Completed", "generator_publish"),
            (GENERATOR_YIELD, "Completion::normal(Object(result))", "Completion::normal(Undefined)", "generator_publish"),
            (GENERATOR_YIELD, "g.body.step(q)", "g.body.step(g.body.capture)", "generator_turns"),
            (GENERATOR_METHODS, 'None, Some(JSString::ascii("%StringIteratorPrototype%"))',
             'Some(Undefined), Some(JSString::ascii("%StringIteratorPrototype%"))', "generator_message"),
            (GENERATOR_METHODS, "%MapIteratorPrototype%", "%SetIteratorPrototype%", "generator_message"),
        ):
            with self.subTest(change=old):
                self.reject_mutation(file, old, wrong, law + ".hthr")

    def test_generator_resume_proofs_depend_on_messages_and_state(self):
        for old, wrong, law in (
            ("ToYield(k, Completion::normal(sent))", "ToYield(k, Ok(None))", "generator_drive"),
            ("g.continue_with(k, Err(exit))", "g.continue_with(k, Ok(None))", "generator_drive"),
            ("c.result(Undefined, true)", "c.result(Undefined, false)", "generator_drive"),
            ("c.result(v, true)", "c.result(v, false)", "generator_drive"),
            ("run(cancel(s, id, g))", "run(s)", "generator_cancel"),
            ("let exit := returned(value)", "let exit := thrown(value)", "generator_command"),
            ("Raised(value)", "Returned(value)", "generator_command"),
        ):
            with self.subTest(change=old):
                self.reject_mutation(GENERATOR_METHODS, old, wrong, law + ".hthr")

    def test_generator_validation_proofs_depend_on_both_guards(self):
        for before, after, law in (
            ("λ i has => has(i)", "λ i has => true", "generator_verdict"),
            ("g.brand == brand", "g.brand == None", "generator_verdict"),
            ("Executing => ops.error(TypeError)", "Executing => ops.error(RangeError)", "generator_verdict"),
            ("None => NotGenerator", "None => Synchronous", "generator_busy"),
            ("if has_async_state(i)", "if !has_async_state(i)", "generator_busy"),
        ):
            with self.subTest(change=before):
                self.reject_mutation(GENERATORS, before, after, law + ".hthr")

    def test_generator_laws_reject_dropped_items_and_corrupted_context(self):
        for before, after, law in (
            ("caller.top.source", "None", "generator_create"),
            ("caller.top.realm", "proto", "generator_create"),
            ("YieldValue(v, false", "YieldValue(v, true", "generator_list"),
            ("Ok(_) => Ok(tail)", "Ok(_) => Ok([])", "generator_list"),
            ("Err(exit) => Err(exit)", "Err(_) => Ok(tail)", "generator_list"),
            ("rt.iterator_proto", "rt.object_proto", "generator_list"),
            ("rt.next_method", "rt.iterator_proto", "generator_list"),
        ):
            with self.subTest(before=before):
                self.reject_mutation(GENERATORS, before, after, law + ".hthr")

    def test_iterator_proofs_require_done_and_original_throw(self):
        for before, after, law in (
            ("mk(obj, method, false)", "mk(obj, method, true)", "iterator_order"),
            ('ascii("done")))', 'ascii("value")))', "iterator_order"),
            ('ascii("value")))', 'ascii("done")))', "iterator_order"),
            ('ascii("value")), value', 'ascii("done")), value', "iterator_result"),
            ('ascii("done")), Boolean(done)', 'ascii("done")), Boolean(false)', "iterator_result"),
            ("let args := value.map(λ v => [v]);", "let args := value.map(λ v => [Undefined]);", "iterator_next"),
            ("Ok(true) => { <- mark(true);", "Ok(true) => { <- mark(false);", "iterator_step"),
            ("Ok(v) => Eval::pure(Some(v))", "Ok(v) => Eval::pure(None)", "iterator_step"),
            ("Err(e) => combine(vm, prior, Err(e))", "Err(e) => resume(Err(e))", "iterator_close"),
            ("close(vm, first, inner)", "close(vm, first, prior)", "iterator_closing"),
            ("ExtendList(values ++ [v])", "ExtendList([v, ..values])", "iterator_prefix"),
            ("None => Eval::pure(CompleteList(values))", "None => Eval::pure(CompleteList([]))", "iterator_prefix"),
        ):
            with self.subTest(before=before):
                self.reject_mutation(ITERATORS, before, after, law + ".hthr")

    def test_arguments_tree_equations_check_without_external_files(self):
        tree = arguments_method_tree
        equations = (tree.OWN, tree.definition("false", "false", "true"), tree.GET, tree.setter("false"), tree.DELETE)
        path = self.directory / "arguments_witness.hthr"
        path.write_text("import self::arguments_methods;\n\n" + "\n\n".join(equations) + "\n")
        result = self.check(path.name)
        self.assertEqual(result.returncode, 0, result.stdout)

    def test_arguments_proofs_require_live_lookups_and_successful_cuts(self):
        for old, wrong, law in (
            ("own(rt.id, k);", "own(rt.table, k);", "arguments_visible"),
            ("ValueOnly(v).describe().amend(p)", "p", "arguments_visible"),
            ("! d.value().is_some()", "d.value().is_some()", "arguments_define"),
            ("rt.check(rt.own)", "rt.store.ops()", "arguments_define"),
            ("if ! allowed", "if allowed", "arguments_define"),
            ("rt.after(k, d)", "rt.after(k, request)", "arguments_define"),
            ("if d.is_accessor()", "if d.is_data()", "arguments_after"),
            ("if d.writable() == Some(false)", "if d.writable() == Some(true)", "arguments_after"),
            (".get(rt.id, k, receiver,", ".get(rt.id, k, Object(rt.id),", "arguments_visible"),
            ("! Object(rt.id).same_value(receiver)", "Object(rt.id).same_value(receiver)", "arguments_set"),
            (".set(rt.id, k, v, receiver,", ".set(rt.id, k, v, Object(rt.id),", "arguments_set"),
            ("k, receiver, rt.parent(vm))", "k, receiver, rt.parent(rt.other))", "arguments_visible"),
            ("v, receiver, rt.parent(vm))", "v, receiver, rt.parent(rt.other))", "arguments_set"),
            ("if ok && hit", "if ok || hit", "arguments_delete"),
        ):
            with self.subTest(change=old):
                self.reject_mutation(ARGUMENT_METHODS, old, wrong, law + ".hthr")

    def test_arguments_proofs_require_last_occurrence_and_correct_slots(self):
        for old, wrong, law in (
            ("later with { seen = seen }", "later", "arguments_scan"),
            ("i < len", "i <= len", "arguments_scan"),
            ("Getter::mk(name, env)", "Getter::mk(name, 0)", "arguments_links"),
            ("Setter::mk(name, env)", "Setter::mk(name, 0)", "arguments_links"),
            ("getter, setter, false, true", "getter, setter, true, true", "arguments_links"),
            ("Data(Undefined)", "Data(Null)", "arguments_objects"),
            ("[size, ..entries] ++ [iter, last]", "entries ++ [size, iter, last]", "arguments_store"),
            ("Some(c.throw_type_error), Some(c.throw_type_error)", "Some(c.values), Some(c.values)", "arguments_objects"),
            ("CreationHeap::ready(None, [])", "CreationHeap::ready(Some(c.parent), [])", "arguments_objects"),
            ("DataProperty(Object(func)", "DataProperty(Object(env)", "arguments_objects"),
        ):
            with self.subTest(change=old):
                self.reject_mutation(ARGUMENT_OBJECTS, old, wrong, law + ".hthr")

    def test_builtin_proofs_need_the_right_realm_slots_and_live_capture(self):
        for old, wrong, law in (
            ("rt.function_proto(realm)", "rt.function_proto(rt.current)", "builtin_laws"),
            ("Some(p) => p", "Some(p) => None", "builtin_laws"),
            ("initial, q.options.prefix, rt.overwrite", "initial, q.options.prefix, true", "builtin_laws"),
            ("[length, name]", "[name, length]", "builtin_laws"),
            ("Getter::mk(name, env)", "Getter::mk(name, 0)", "argument_access"),
            ("Setter::mk(name, env)", "Setter::mk(name, 0)", "argument_access"),
            ("s(f.environment).inspect", "s(0).inspect", "argument_access"),
            ("set_mutable_binding(f.name, v", "set_mutable_binding(f.name, Undefined", "argument_access"),
            ("save(s, f.environment, env)", "save(s, 0, env)", "argument_access"),
            ("Arity(1)", "Arity(0)", "argument_access"),
        ):
            with self.subTest(change=old):
                self.reject_mutation(BUILTINS, old, wrong, law + ".hthr")

    def test_creation_proofs_reject_wrong_mode_owner_or_length(self):
        for old, wrong, law in (
            ("[None, .._] with (older) => older", "[None, .._] with (older) => None", "closure_laws"),
            ("if strict { StrictThis }", "if strict { GlobalThis }", "closure_laws"),
            ("q.private_env, q.params", "None, q.params", "closure_laws"),
            ("[length(n)]", "[length(n + 1)]", "closure_publish"),
            ("            StrictField,", "            ThisModeField,", "closure_publish"),
        ):
            with self.subTest(change=old):
                self.reject_mutation(CLOSURES, old, wrong, law + ".hthr")

    def test_block_prototypes_reject_wrong_identity_and_constructibility(self):
        creator = DIRECTORY / "block_functions.hthr"
        read = DIRECTORY / "block_comparison.hthr"
        for file, old, wrong, law in (
            (creator, "Cell::PrototypeObject(p.allocation)", "Cell::FunctionObject(obj.function)", "block_companion"),
            (read, 'ascii("constructor")', 'ascii("prototype")', "block_identity"),
            (read, "identifier(hooks, right,", "identifier(hooks, left,", "block_identity"),
            (read, "strict_eq(original", "strict_ne(original", "block_identity"),
            (read, "f.construct.is_some()", "f.own.len() == 3", "block_reflection"),
        ):
            with self.subTest(change=old):
                self.reject_mutation(file, old, wrong, law + ".hthr")

    def test_block_creation_rejects_wrong_addresses_and_observations(self):
        creator = DIRECTORY / "block_functions.hthr"
        lookup = DIRECTORY / "block_lookup.hthr"
        for file, old, wrong, law in (
            (creator, "h.next + 2, h.index + 1", "h.next + 1, h.index + 1", "block_frame"),
            (creator, "src.site(h.index)", "src.site(h.next)", "block_present"),
            (creator, "h.next, handle, private_env)", "h.next, handle, None)", "block_present"),
            (creator, "(h.next, put(h,", "(h.next + 1, put(h,", "block_winner"),
            (lookup, "identifier(hooks, name,", "identifier(hooks, key,", "block_access"),
            (lookup, "member(ops, base, key, code)", "member(ops, base, name, code)", "block_access"),
        ):
            with self.subTest(change=old):
                self.reject_mutation(file, old, wrong, law + ".hthr")

    def test_block_initialization_rejects_wrong_flags_and_captures(self):
        for old, new in (
            ("create_immutable_binding(name, true", "create_immutable_binding(name, false"),
            ("! env.has_binding(name)", "env.has_binding(name)"),
            ("if web {\n                match f", "if ! web {\n                match f"),
            ("Some(HoistAsyncGen(x))", "None"),
            ("f, ctx.handle, private_env, s.objects", "f, ctx.handle + 1, private_env, s.objects"),
            ("f, ctx.handle, private_env, s.objects", "f, ctx.handle, None, s.objects"),
            ("State::mk(next, objects)", "State::mk(next, s.objects)"),
        ):
            with self.subTest(change=new):
                self.reject_mutation(BLOCK_CODE, old, new, "block_steps.hthr")
        self.reject_mutation(BLOCK_CODE, "Some(t) => rest(t)", "Some(t) => rest(s)", "block_total.hthr")

    def test_binding_access_proofs_reject_otherwise_well_typed_changes(self):
        for file, old, new, client in (
            (BINDING_ACCESS, "From(chain) => chain", "From(chain) => running", "binding_selection.hthr"),
            (BINDING_ACCESS, "Strict::is_strict(node)", "false", "binding_selection.hthr"),
            (BINDINGS, "if found { Eval::pure(Binding", "if ! found { Eval::pure(Binding", "binding_laws.hthr"),
            (BINDING_ACCESS, "base.initialize_binding(name, value)", "base.initialize_binding(name, Undefined)",
             "binding_tdz.hthr"),
            (BINDINGS, "ops, name, value, false", "ops, name, value, true", "binding_tdz.hthr"),
        ):
            with self.subTest(change=new):
                self.reject_mutation(file, old, new, client)

    def test_local_binding_laws_reject_reordered_effects_and_wrong_flags(self):
        # The initialization call itself requires evidence of the precise
        # newly reserved mode. Flipping the flag already breaks this proof.
        path = self.directory / DECLARATIVE.name
        original = path.read_text()
        self.assertEqual(original.count("Mutable(deletable), None"), 1)
        path.write_text(original.replace("Mutable(deletable), None", "Mutable(! deletable), None"))
        rejected = self.check(path.name)
        self.assertNotEqual(rejected.returncode, 0, rejected.stdout)
        self.assertIn("fresh.initialize_binding", rejected.stdout)
        path.write_text(original)
        for old, new in (("Immutable(strict), None", "Immutable(! strict), None"),
                         ("if cell.mode.strict() { true }", "if cell.mode.strict() { false }"),
                         ("None => Err(ReferenceError),\n        Some(v)", "None => Ok(Undefined),\n        Some(v)"),
                         ("if checked { Err(TypeError) }", "if checked { Err(ReferenceError) }"),
                         ("(true, env.replace_entry(name, None))", "(true, env)")):
            with self.subTest(change=old):
                self.reject_mutation(DECLARATIVE, old, new, "declarative_laws.hthr")
        path = self.directory / "declarative_scope.hthr"
        good = self.check(path.name)
        self.assertEqual(good.returncode, 0, good.stdout)
        source = path.read_text()
        last = "match p.load(t).set_mutable_binding"
        self.assertEqual(source.count(last), 1)
        # A retained reference must consult the state after the RHS.
        path.write_text(source.replace(last, "match p.load(s).set_mutable_binding"))
        rejected = self.check(path.name)
        self.assertNotEqual(rejected.returncode, 0, rejected.stdout)
        self.assertIn(path.name + ":", rejected.stdout)

    def test_lexical_rearrangement_uses_the_binding_role_and_initializers(self):
        path = self.directory / "lexical_spelling.hthr"
        good = self.check(path.name)
        self.assertEqual(good.returncode, 0, good.stdout)
        original = path.read_text()
        for old, new in (("! IdentifierUse::name_error(c, Binding,", "! IdentifierUse::name_error(c, Reference,"),
                         ("init: k = Const", "init: k = Let"),
                         ("Names::bindings(e.tree)),", "Names::bindings(d.tree)),")):
            self.assertEqual(original.count(old), 1, old)
            path.write_text(original.replace(old, new))
            result = self.check(path.name)
            self.assertNotEqual(result.returncode, 0, old)
            self.assertIn(path.name + ":", result.stdout)

    def test_lexical_laws_need_the_full_list_and_containing_declaration(self):
        for before, after in (
            ('JSString::ascii("let")', 'JSString::ascii("var")'),
            ("Early::duplicates(names)", "false"), ("! present && constant", "! present || constant"),
            ("LexName(_) => initializer(false, constant)", "LexName(_) => false"),
            ("LexPattern(_) => false", "LexPattern(_) => constant"),
            ("Constant::lex_decl(d)", "true"),
        ):
            with self.subTest(change=after):
                self.reject_mutation(lexical_model.OUTPUT, before, after, "lexical_laws.hthr")
        self.reject_mutation(DIRECTORY / "lexical_inputs.hthr", "previous || test(b)", "test(b)",
                             "lexical_laws.hthr")

    def test_edition_proof_rejects_a_changed_lexical_error(self):
        a, = (r for r in read_algorithms(SNAPSHOT) if r.lexical)
        path = self.directory / "candidate_lexical.hthr"

        def compare(rules):
            path.write_text("import self::lexical_rules;\n\n" +
                            lexical_model.comparison([replace(a, lexical=rules)]) + "\n")
            return self.check(path.name)

        run = compare(a.lexical)
        self.assertEqual(run.returncode, 0, run.stdout)
        for changes in (dict(word="var"), dict(duplicates=False), dict(conjunction=False)):
            run = compare(replace(a.lexical, **changes))
            self.assertNotEqual(run.returncode, 0, run.stdout)
            self.assertIn("Lexical::", run.stdout)

    def test_spelling_laws_detect_independent_token_and_projection_changes(self):
        path = syntax_forms.OUTPUT
        self.reject_mutation(path, 'x1.tokens ++ ["else"] ++ x2.tokens',
                             'x2.tokens ++ ["else"] ++ x1.tokens', "phrase_laws.hthr")
        self.reject_mutation(path, "Scope::Tree::IfElse(x1.tree, x2.tree)",
                             "Scope::Tree::IfElse(x2.tree, x1.tree)", "phrase_laws.hthr")
        self.reject_mutation(path, '⟨Let, ["let"]⟩', '⟨Let, ["const"]⟩', "phrase_laws.hthr")

    def test_scope_error_laws_require_the_optional_cases(self):
        rules = conflict_model.OUTPUT
        self.reject_mutation(rules, "let region := Scope::fold(body).ordinary;",
                             "let region := Scope::fold(body).top;", "conflict_bodies.hthr")
        self.reject_mutation(rules, "web && identifier(p)", "web && ! identifier(p)", "conflict_bindings.hthr")
        inputs = DIRECTORY / "conflict_inputs.hthr"
        self.reject_mutation(inputs, "Inner(Function(_)) => []", "Inner(Generator(_)) => []", "conflict_names.hthr")

    def test_scope_error_laws_require_the_right_list(self):
        rules = conflict_model.OUTPUT
        self.reject_mutation(rules, 'ascii("let")', 'ascii("var")', "conflict_bindings.hthr")
        call = ("let names := Names::async_cover(p);\n"
                "        let region := Scope::fold(body);\n"
                "        overlap(names, region.lexical.names)")
        self.reject_mutation(rules, call, call.replace("lexical", "variable"), "conflict_parameters.hthr")
        inputs = DIRECTORY / "conflict_head.hthr"
        self.reject_mutation(inputs, "Arrow(ps, b) => ScopeCheck::arrow(ps, arrow(b))",
                             "Arrow(ps, _) => ScopeCheck::arrow(ps, Scope::Tree::ArrowExpression)",
                             "conflict_parameters.hthr")

    def test_scope_accounts_detects_lost_or_reordered_names(self):
        self.reject_mutation(scope_model.OUTPUT, "var_names_if_statement_0_0(x, y)",
                             "var_names_if_statement_0_0(y, x)", "scope_accounts.hthr")
        self.reject_mutation(scope_model.OUTPUT, "lex_decls_case_block_1_0(None, x, Some(y))",
                             "lex_decls_case_block_1_0(None, x, None)", "scope_accounts.hthr")
        self.reject_mutation(scope_model.RULES, "lex_names_module_item_0_0(x: Names::ImportDeclaration) → "
                             "List<JSString> { Names::import_decl(x) }",
                             "lex_names_module_item_0_0(_: Names::ImportDeclaration) → List<JSString> { [] }",
                             "scope_accounts.hthr")

    def test_scope_order_detects_matching_mistakes_in_both_queries(self):
        # Accounting alone would still hold if BOTH answers were
        # reversed. The separate order law must reject that change.
        old = "var_names_if_statement_0_0(x, y), var_decls_if_statement_0_0(x, y)"
        self.reject_mutation(scope_model.OUTPUT, old, old.replace("x, y", "y, x"), "scope_laws.hthr")

    def test_declaration_part_round_trip_detects_lost_information(self):
        self.reject_mutation(part_model.OUTPUT, "DeclareLexical(x) => declaration_2_0(x)",
                             "DeclareLexical(LexDecl(_, y)) => declaration_2_0(LexDecl(Let, y))",
                             "part_laws.hthr")
        self.reject_mutation(part_model.OUTPUT, "HoistFunction(x) => hoistable_0_0(x)",
                             "HoistFunction(NamedFunction(_, y)) => hoistable_0_0(UnnamedFunction(y)),\n"
                             "            HoistFunction(x) => hoistable_0_0(x)",
                             "part_laws.hthr")

    def test_constant_classification_needs_the_keyword_and_exact_export_domain(self):
        self.reject_mutation(constant_model.RULES, "keyword_1_0 → Bool { true }",
                             "keyword_1_0 → Bool { false }", "constant_laws.hthr")
        for old, wrong in (("ExportWith => None", "ExportWith => Some(false)"),
                           ("ExportVar(_) => None", "ExportVar(_) => Some(true)"),
                           ("DefaultExpression => Some(export_decl_0_0)", "DefaultExpression => Some(true)"),
                           ("ExportDecl(x) => Some(declaration(x))", "ExportDecl(_) => Some(false)"),
                           ("LexDecl(x, _) => lex_decl_0_0(keyword(x))", "LexDecl(_, _) => true")):
            self.reject_mutation(constant_model.OUTPUT, old, wrong, "constant_laws.hthr")

    def test_identifier_upgrades_depend_on_the_controls_and_additions(self):
        self.reject_mutation(identifier_editions.GENERATED, "n == 8204 || n == 8205", "n == 8205",
                             "identifier_joiners.hthr")
        self.reject_mutation(unicode_updates.OUTPUT, "span(0x2ebf0, 0x2ee5e", "span(0x2ebf1, 0x2ee5e",
                             "identifier_growth.hthr")

    def test_escaping_cannot_change_identifier_acceptance(self):
        file = reserved_model.OUTPUT
        self.reject_mutation(file, "f.reserved && ! f.is_yield && ! f.is_await",
                             "f.reserved && ! f.is_await", "reserved_routes.hthr")
        self.reject_mutation(file, "LiteralAwait => c.module_goal || binds(r) && c.await_flag",
                             "LiteralAwait => c.module_goal", "reserved_routes.hthr")
        self.reject_mutation(file, "c.yield_flag && f.is_yield", "c.await_flag && f.is_yield", "reserved_routes.hthr")
        self.reject_mutation(file, "binds(r) && c.strict && f.restricted",
                             "c.strict && f.restricted", "reserved_roles.hthr")

    def test_lexing_needs_the_alphabet_order_and_character_check(self):
        self.reject_mutation(digit_model.OUTPUT, "letters.find(λ d => symbol(d) == n)",
                             "letters.find(λ d => symbol(d) == n + 1)", "hex_glyphs.hthr")
        self.reject_mutation(digit_model.OUTPUT, "UpperA => 65,", "UpperA => 71,", "hex_glyphs.hthr")
        self.reject_mutation(DIRECTORY / "identifier_lexer.hthr", "Emit(Fixed(a, b, d, e))",
                             "Emit(Fixed(a, b, e, d))", "identifier_scan.hthr")
        self.reject_mutation(DIRECTORY / "identifier_lexer.hthr", "More(Inside(DigitValue::Digits::Next(ds, d)))",
                             "More(Inside(ds))", "identifier_scan.hthr")
        self.reject_mutation(DIRECTORY / "identifier_parse.hthr", "if Identifiers::admitted(name)",
                             "if true", "identifier_source.hthr")

    def test_escaped_identifier_checks_need_the_right_class_and_polarity(self):
        self.reject_mutation(identifier_checks.OUTPUT, "! start_char(escape(e))",
                             "start_char(escape(e))", "identifier_validity.hthr")
        self.reject_mutation(identifier_checks.OUTPUT, "! part_char(escape(e))",
                             "! start_char(escape(e))", "identifier_validity.hthr")
        # Admit '*' in both classes. Order and the subset law still hold,
        # but a named default export could collide with the marker.
        self.reject_mutation(unicode_id.OUTPUT, "span(0x30, 0x3a, false, gap(), gap())",
                             "span(0x30, 0x3a, false, span(0x2a, 0x2b, true, gap(), gap()), gap())",
                             "identifier_exports.hthr")
        self.reject_mutation(unicode_id.OUTPUT, "0x30, 0x3a, false", "0x30, 0x3a, true",
                             "identifier_class_examples.hthr")

    def test_the_unicode_table_requires_a_proof_of_order(self):
        path = self.directory / unicode_id.OUTPUT.name
        original = path.read_text(encoding="utf-8")
        self.assertEqual(original.count("0x30, 0x3a, false"), 1)
        path.write_text(original.replace("0x30, 0x3a, false", "0x30, 0x42, false"), encoding="utf-8")
        failed = self.check(path.name)
        self.assertNotEqual(failed.returncode, 0)
        self.assertIn(path.name + ":", failed.stdout)
        self.assertIn("gap", failed.stdout)

    def test_digit_values_need_case_pairs_and_exact_weights(self):
        self.reject_mutation(digit_model.OUTPUT, "UpperA => 10,", "UpperA => 11,", "digit_laws.hthr")
        self.reject_mutation(digit_model.OUTPUT, "sep && before && allowed(r, d)",
                             "before && allowed(r, d)", "digit_laws.hthr")
        self.reject_mutation(digit_model.OUTPUT, "4096 * digit(a)", "4095 * digit(a)", "hex_escapes.hthr")
        self.reject_mutation(digit_model.OUTPUT, "16 * digit(a) + digit(b)",
                             "16 * digit(b) + digit(a)", "hex_escapes.hthr")

    def test_identifier_values_need_order_scalar_encoding_and_the_keyword_spelling(self):
        self.reject_mutation(identifier_model.RULES, "x0 ++ [x1]", "[x1, ..x0]", "identifier_laws.hthr")
        self.reject_mutation(identifier_model.RULES, "UTF16::encode_all(x0)", "[]", "identifier_laws.hthr")
        self.reject_mutation(identifier_model.RULES, 'JSString::ascii("yield")', 'JSString::ascii("await")',
                             "identifier_binding.hthr")
        self.reject_mutation(identifier_model.OUTPUT, "InitialEscape(a0) => escape(a0)",
                             "InitialEscape(_) => UTF16::replacement", "identifier_laws.hthr")

    def test_expression_proofs_need_computed_keys_defaults_and_rest(self):
        rules, output = expression_model.RULES, expression_model.OUTPUT
        for path, original, wrong in (
            (rules, "computed_1_0 → Bool { true }", "computed_1_0 → Bool { false }"),
            (rules, "element_1_1 → Bool { true }", "element_1_1 → Bool { false }"),
            (rules, "if computed_test { true } else { element_test }", "computed_test"),
            (output, "ElementsHolesRest(x, y) => array_pattern_2_1(elements(x), rest(y))",
             "ElementsHolesRest(x, _) => elements(x)"),
            (output, "FormalsRest(x, y) => formals_4_0(series(x), end(y))", "FormalsRest(x, _) => series(x)"),
        ):
            with self.subTest(change=original):
                self.reject_mutation(path, original, wrong, "binding_order.hthr")
        self.reject_mutation(rules, "arrow_1_0(head_test: Bool) → Bool { head_test }",
                             "arrow_1_0(head_test: Bool) → Bool { false }", "expression_arity.hthr")

    def test_bound_names_need_binding_order_and_exactly_one_default(self):
        for left, right in (("properties", "binding_property"), ("elements", "elided"),
                            ("properties", "rest_property"), ("elements", "rest"), ("series", "end")):
            with self.subTest(left=left, right=right):
                self.reject_mutation(bound_model.RULES,
                                     f"{left}_names ++ {right}_names", f"{right}_names ++ {left}_names",
                                     "binding_order.hthr")
        for name in ("hoistable", "class_decl"):
            with self.subTest(name=name):
                self.reject_mutation(bound_model.RULES,
                                     f'Names::append_missing({name}_names, JSString::ascii("*default*"))',
                                     f'{name}_names ++ [JSString::ascii("*default*")]', "bound_default.hthr")
        self.reject_mutation(bound_model.OUTPUT, "CommaFormals(x) => series(x)",
                             "CommaFormals(x) => []", "bound_comma.hthr")
        self.reject_mutation(bound_model.OUTPUT, "SetParameter(x) => formal(x)",
                             "SetParameter(x) => []", "bound_arity.hthr")

    def test_a_local_repair_recovers_binding_order(self):
        rule, = (r for r in read_algorithms(SNAPSHOT) if r.name == "FormalParameterList[1,0].BoundNames")
        join = rule.steps[2]
        wrong = join.replace("_names1_ and _names2_", "_names2_ and _names1_")
        fix = Correction(*rule.key, wrong, join, "Keep the left-to-right binding order.", (3,))
        changed = read_algorithms(change_step(rule, 3, wrong))
        for repairs in (CORRECTIONS, (*CORRECTIONS, fix)):
            model = generate(changed, repairs)
            self.assertEqual(model[bound_model.OUTPUT], bound_model.OUTPUT.read_text())
            (self.directory / bound_model.RULES.name).write_text(model[bound_model.RULES])
            valid = self.check(bound_model.OUTPUT.name)
            self.assertEqual(valid.returncode, 0, valid.stdout)
            proof = self.check("binding_order.hthr")
            self.assertEqual(proof.returncode == 0, fix in repairs, proof.stdout)
            if fix in repairs:
                self.assertIn(fix.reason, model[bound_model.RULES])
            else:
                self.assertIn("binding_order.hthr:", proof.stdout)
        with self.assertRaises(ValueError):
            correct([rule], [fix])

    def test_early_error_proofs_require_the_guard_and_its_scope(self):
        for old, new, law in (
            ("Regular(ps) =>", "TrailingComma(ps) =>", "parameter_repair"),
            ("! Parameters::series(ps).simple", "Parameters::series(ps).simple", "parameter_repair"),
            ("! Parameters::setter(ps).simple", "Parameters::setter(ps).simple", "early_local"),
            ("! Parameters::async_cover(ps)", "Parameters::async_cover(ps)", "early_local"),
            ("Setter(_, _) => duplicates(names)", "Setter(_, _) => false", "early_coverage"),
            ("Function(Generator, _, _) => Strict::is_strict", "Function(Generator, _, _) => ! Strict::is_strict",
             "early_coverage"),
        ):
            with self.subTest(old=old):
                self.reject_mutation(early_model.OUTPUT, old, new, law + ".hthr")

    def test_edition_proof_rejects_changed_early_error_conditions(self):
        rule, = (r for r in read_algorithms(SNAPSHOT) if r.clause == strict_schema.IS_STRICT)
        path = self.directory / "candidate_head.hthr"

        def compare(candidate):
            path.write_text("import self::early_rules;\n\n" + early_model.comparison(candidate) + "\n")
            return self.check(path.name)

        run = compare(rule)
        self.assertEqual(run.returncode, 0, run.stdout)
        for target, name in (("strict", "enforce"), ("complex", "published"), ("directive", "directive")):
            changed = tuple((site, tuple(replace(r, first=not r.first) if r.test == target else r for r in entries))
                            for site, entries in rule.early)
            other = replace(rule, early=changed)
            self.assertEqual(emit(rule), emit(other))
            failed = compare(other)
            self.assertNotEqual(failed.returncode, 0, failed.stdout)
            self.assertIn("Early::" + name, failed.stdout)

    def test_insertion_and_continuation_proofs_reject_mutations(self):
        for before, after in (("c == 8233", "c == 133"), ("paren && loop_end", "paren || loop_end"),
                              ("empty || header", "empty && header"), ("AllowedToken => false", "AllowedToken => true")):
            with self.subTest(before=before):
                self.reject_mutation(asi_model.OUTPUT, before, after, "semicolon_laws.hthr")
        self.reject_mutation(DIRECTORY / "directive_asi.hthr", "insert(AllowedToken", "insert(RestrictedToken",
                             "directive_terminators.hthr")

    def test_insertion_replay_checks_predicates_even_if_is_strict_agrees(self):
        rule, = (r for r in read_algorithms(SNAPSHOT) if r.clause == strict_schema.IS_STRICT)
        path = self.directory / "insertion.hthr"

        def compare(candidate):
            proof = asi_model.comparison(candidate)
            path.write_text("import self::semicolon_rules;\n\n" + proof + "\n")
            return self.check(path.name)

        run = compare(rule)
        self.assertEqual(run.returncode, 0, run.stdout)
        for change, name in (({"terms": (10, 13, 8232, 133)}, "line"),
                             ({"alternatives": "&&"}, "required"), ({"exceptions": "&&"}, "insert")):
            other = replace(rule, semicolons=replace(rule.semicolons, **change))
            self.assertEqual(emit(rule), emit(other))
            run = compare(other)
            self.assertNotEqual(run.returncode, 0, run.stdout)
            self.assertIn("ASI::" + name, run.stdout)

    def test_directive_proofs_detect_prose_and_step_mutations(self):
        self.reject_mutation(strict_model.MODE, "direct && caller", "direct || caller", "directive_scope.hthr")
        self.reject_mutation(strict_model.MODE, "OtherStatement, .._] => false",
                             "OtherStatement, .._] => true", "directive_prefix.hthr")
        self.reject_mutation(strict_model.RULES, "if Strict::mode(node) { true }",
                             "if Strict::mode(node) { false }", "directive_scope.hthr")
        member = PROPERTY_ACCESS.read_text().split("// CallExpression :", 1)[0]
        self.assertIn("RefRecord::named(value, name, strict)", member)
        path = self.directory / PROPERTY_ACCESS.name
        path.write_text(PROPERTY_ACCESS.read_text().replace("RefRecord::named(value, name, strict)",
                                                           "RefRecord::named(value, name, false)", 1))
        self.assertEqual(self.check(path.name).returncode, 0)
        run = self.check("directive_write.hthr")
        self.assertNotEqual(run.returncode, 0)
        self.assertIn("directive_write.hthr:", run.stdout)

    def test_edition_replay_needs_the_new_predicates_even_if_operation_steps_agree(self):
        rule, = (r for r in read_algorithms(SNAPSHOT) if r.clause == strict_schema.IS_STRICT)
        path = self.directory / "mode.hthr"

        def compare(candidate):
            proof = strict_model.comparison(candidate)
            path.write_text("import self::strict_code;\n\n" + proof + "\n")
            return self.check(path.name)

        run = compare(rule)
        self.assertEqual(run.returncode, 0, run.stdout)
        for change, name in (({"double": '"use sloppy"'}, "directive"),
                             ({"function_join": "&&"}, "mode")):
            other = replace(rule, strictness=replace(rule.strictness, **change))
            self.assertEqual(emit(rule), emit(other))
            run = compare(other)
            self.assertNotEqual(run.returncode, 0, run.stdout)
            self.assertIn("Strict::" + name, run.stdout)
            self.assertIn("`Refl()` proves an equality only", run.stdout)

    def test_parameter_note_detects_a_typed_change_and_accepts_a_local_repair(self):
        name = "FormalParameterList[1,0].ExpectedArgumentCount"
        baseline = read_algorithms(SNAPSHOT)
        rule, = (r for r in baseline if r.name == name)
        good = rule.steps[1]
        wrong = good.replace(" or ", " and ")
        source = change_step(rule, 2, wrong)
        rules = read_algorithms(source)
        fix = Correction(*rule.key, wrong, good, "Stop on either initializer.", (2,))
        for repaired in (False, True):
            model = generate(rules, (*CORRECTIONS, fix) if repaired else CORRECTIONS)
            self.assertIn(" || " if repaired else " && ", model[parameter_model.RULES])
            self.assertEqual(model[parameter_model.OUTPUT], parameter_model.OUTPUT.read_text())
            (self.directory / parameter_model.RULES.name).write_text(model[parameter_model.RULES])
            valid = self.check(parameter_model.OUTPUT.name)
            self.assertEqual(valid.returncode, 0, valid.stdout)
            proof = self.check("parameter_fold.hthr")
            self.assertEqual(proof.returncode == 0, repaired, proof.stdout)
            if repaired:
                self.assertIn(fix.reason, model[parameter_model.RULES])
            else:
                self.assertIn("parameter_fold.hthr:", proof.stdout)
        with self.assertRaises(ValueError):
            correct(baseline, [fix])

    def test_parameter_proofs_require_all_three_rules_and_the_implicit_edges(self):
        for old, wrong, law in (
            ("initialized_element_1_0 → Bool { false }", "initialized_element_1_0 → Bool { true }", "parameter_fold"),
            ("simple_single_0_1 → Bool { false }", "simple_single_0_1 → Bool { true }", "parameter_fold"),
            ("series_count + 1", "series_count + 2", "parameter_fold"),
            ("count_group_0_0 → ℕ { 0 }", "count_group_0_0 → ℕ { 1 }", "parameter_note"),
            ("count_arrow_1_0(head_count: ℕ) → ℕ { head_count }",
             "count_arrow_1_0(head_count: ℕ) → ℕ { 1 }", "parameter_note"),
        ):
            with self.subTest(old=old):
                self.reject_mutation(parameter_model.RULES, old, wrong, law + ".hthr")
        self.reject_mutation(parameter_model.OUTPUT, "simple_async_cover_0_0(part)",
                             "simple_async_cover_0_0(false)", "parameter_note.hthr")
        self.reject_mutation(parameter_model.OUTPUT, "TrailingComma(child) => {\n                let part := series(child);",
                             "TrailingComma(child) => {\n                let part := series(First(PatternOnly));",
                             "parameter_note.hthr")

    def test_function_setters_require_exact_spelling_slot_updates_and_attributes(self):
        for old, wrong, law in (
            ("OfNat(n)", "OfNat(Succ(n))", "function_store"),
            ("Inf(false, ())", "Inf(true, ())", "function_store"),
            ("Number(as_number(input)), false", "Number(as_number(input)), true", "function_store"),
            ("literal(91)", "literal(40)", "function_text"),
            ("Some(text) => bracket(text)", "Some(text) => Some(text)", "function_text"),
            ("Some(key.description)", "Some(JSString::units([]))", "function_text"),
            ("literal(32)", "literal(9)", "function_text"),
            ("if overwrite", "if ! overwrite", "function_initial"),
            ("Str(plan.name), false, false, true", "Str(plan.name), false, true, true", "function_store"),
            ("obj, name_key, desc", "obj, length_key, desc", "function_store"),
        ):
            with self.subTest(old=old):
                self.reject_mutation(FUNCTION_PROPERTIES, old, wrong, law + ".hthr")

    def test_enumeration_laws_reject_mistimed_and_misdirected_reads(self):
        for old, wrong, law in (
            ("if ! key.symbol()", "if key.symbol()", "enum_steps"),
            ("methods.lookup(obj, key)", "methods.lookup(Succ(obj), key)", "enum_steps"),
            ("p.enumerable() == true", "p.enumerable() == false", "enum_steps"),
            ("collect(keys,", "collect(keys.rev(),", "enum_steps"),
            ("EmitValue(key.value())", "EmitValue(Undefined)", "enum_simple"),
            ("get_object(obj, key).map", "get_object(Succ(obj), key).map", "enum_simple"),
            ("[key.value(), v]", "[v, key.value()]", "enum_pair"),
            ("obj, EnumKeys)", "obj, EnumValues)", "enum_api"),
            ("obj, EnumValues)", "obj, EnumEntries)", "enum_api"),
            ("obj, EnumEntries)", "obj, EnumKeys)", "enum_api"),
        ):
            with self.subTest(old=old):
                self.reject_mutation(ENUMERATION, old, wrong, law + ".hthr")

    def test_reentrant_descriptor_keeps_the_write_and_both_callbacks(self):
        script = DIRECTORY / "proxy_moment.hthr"
        for old, wrong, law in (
            ("Object(0), js.key.value()", "Object(3), js.key.value()", "write"),
            ("define(js).map(λ _ => Boolean(true))", "Eval::pure(Boolean(true))", "reply"),
            ("data(Boolean(true))", "data(Boolean(false))", "reply"),
            ("Called(id, receiver, args)", "Called(id, receiver, [])", "path"),
        ):
            with self.subTest(change=wrong):
                self.reject_mutation(script, old, wrong, "proxy_moment_" + law + ".hthr")

    def test_proxy_descriptor_proofs_need_both_reads_and_the_complete_proposal(self):
        query = "        let open <- ext.is_extensible(target);\n"
        scan = "        let desc <- vm.to_property_descriptor(host, Object(obj));\n"
        for old, wrong, law in (
            ('ascii("getOwnPropertyDescriptor")', 'ascii("get")', "proxy_get_path"),
            ("[Object(link.target), k.value()]", "[k.value(), Object(link.target)]", "proxy_get_path"),
            ("None => method(link.target, k)", "None => method(link.handler, k)", "proxy_get_path"),
            ("if ! old.configurable()", "if old.configurable()", "proxy_get_report"),
            (query + scan, scan + query, "proxy_get_present"),
            ("let offered := desc.complete()", "let offered := PropertyDescriptor::empty.complete()", "proxy_get_present"),
            ("compatible(open, current)", "compatible(true, current)", "proxy_get_laws"),
            ("old.describe().writable() == Some(true)", "false", "proxy_get_fixed"),
        ):
            with self.subTest(old=old):
                self.reject_mutation(PROXY_LOOKUP, old, wrong, law + ".hthr")

    def test_proxy_laws_reject_bad_key_protocols(self):
        for old, wrong, law in (
            ("! p.configurable()", "p.configurable()", "proxy_seen"),
            ("m.lookup(id, k)", "m.lookup(Succ(id), k)", "proxy_trace"),
            ("next(rest)", "next(xs)", "proxy_consume"),
            ("if open &&", "if ! open &&", "proxy_verdict"),
            ("consume(g.other, rest)", "consume(g.other, offered)", "proxy_verdict"),
            ("duplicate(offered)", "! duplicate(offered)", "proxy_check"),
            ("m.keys(target)", "m.keys(Succ(target))", "proxy_check"),
            ('ascii("ownKeys")', 'ascii("keys")', "proxy_route"),
            ("Some([Object(link.target)])", "Some([handler])", "proxy_route"),
        ):
            with self.subTest(old=old):
                self.reject_mutation(PROXY_OWN, old, wrong, law + ".hthr")

    def test_list_reader_laws_require_the_checked_item_and_saved_count(self):
        for old, wrong, law in (
            ("num(index)", "num(Succ(index))", "list_read"),
            ("None => vm.ops.error(TypeError)", "None => vm.ops.error(RangeError)", "list_read"),
            ("len.value, 0)", "len.value, 1)", "list_trace"),
            ("valid.unwrap_or(EveryValue)", "valid.unwrap_or(PropertyKeys)", "list_read"),
            ("ArrayLike::as_key).map", "(λ _ => Some(SymbolKey(0)))).map", "list_read"),
        ):
            with self.subTest(old=old):
                self.reject_mutation(ARRAY_LIKE, old, wrong, law + ".hthr")

    def test_key_array_laws_need_order_filter_selection_and_object_guard(self):
        for old, wrong, law in (
            (", elements, 0)", ", elements.rev(), 0)", "array_build"),
            ("next(Succ(n))", "next(n)", "array_build"),
            ("KeepStrings => ! key.symbol()", "KeepStrings => key.symbol()", "key_split"),
            ("input, KeepSymbols)", "input, KeepStrings)", "key_methods"),
            ("input, KeepStrings)", "input, KeepSymbols)", "key_methods"),
            ("factory.vm.ops.error(TypeError)", "factory.vm.ops.error(RangeError)", "key_abrupt"),
        ):
            with self.subTest(old=old):
                self.reject_mutation(KEY_ARRAYS, old, wrong, law + ".hthr")

    def test_array_proofs_require_conversion_order_and_partial_failure_state(self):
        for old, wrong, law in (
            (".rank()).rev()", ".rank())", "array_order"),
            ("Succ(k.rank())", "k.rank()", "array_repair"),
            ("d.writable().map(λ _ => true)", "d.writable()", "array_shrink"),
            ("vm.to_number(symbol, policy, v).bind", "Eval::pure(n).bind", "array_conversion"),
            ("vm.ops.error(RangeError)", "vm.ops.error(TypeError)", "array_conversion"),
            ("cell(Succ(i), w)", "cell(i, w)", "array_indexed"),
            ("num(size)), true, false, false", "num(size)), false, false, false", "array_created"),
        ):
            with self.subTest(old=old):
                self.reject_mutation(ARRAY_OPERATIONS, old, wrong, law + ".hthr")

    def test_view_access_requires_the_right_order_and_byte_range(self):
        index = "let index <- p.views.vm.to_index(p.symbol, p.policy, request);"
        value = "let number <- p.convert(t, value);"
        self.reject_mutation(VIEW_IO, index + "\n        " + value, value + "\n        " + index, "view_order.hthr")
        self.reject_mutation(VIEW_IO, "t, false, UnorderedRead, little", "t, true, UnorderedRead, little",
                             "view_guards.hthr")
        self.reject_mutation(DIRECTORY / "view_store.hthr", "state.replace(w.view.buffer, pair.fst)",
                             "state.replace(w.view.buffer + 1, pair.fst)", "view_local.hthr")

    def test_view_default_and_setter_comparison_are_observable(self):
        default = "None => Undefined,\n            Some(x) => x,\n        },\n        EBigInt64,\n    )"
        self.reject_mutation(VIEW_BUILTINS, default, default.replace("Undefined", "Boolean(true)"), "view_flags.hthr")
        self.reject_mutation(VIEW_BUILTINS, "Boolean(true), EInt8, value", "Boolean(true), EUint8, value",
                             "view_setters.hthr")

    def test_view_bounds_require_the_end_and_the_strict_inequalities(self):
        for before, after in (("n < start || n < stop", "n <= start || n < stop"),
                              ("n < start || n < stop", "n < start && n < stop"),
                              ("n - w.view.offset", "n + w.view.offset")):
            with self.subTest(change=after):
                self.reject_mutation(VIEW_WITNESS, before, after, "view_bounds.hthr")

    def test_view_getter_proofs_catch_signs_slots_and_read_effects(self):
        signed = "zero(false)))),\n        Some(false) => Eval::pure(Some(Views::size(view.offset)))"
        self.reject_mutation(view_editions.OUTPUT, signed, signed.replace("false", "true", 1), "view_changes.hthr")
        self.reject_mutation(VIEW_GETTERS, "Object(view.buffer)", "Object(view.offset)", "view_dispatch.hthr")
        self.reject_mutation(DIRECTORY / "view_state.hthr", "events = pair.snd", "events = state.events",
                             "view_changes.hthr")

    def test_ordinary_keys_require_bounds_order_and_membership(self):
        for old, new, law in (
            ("k.below(2 ^ 53)", "k.below(2 ^ 52)", "key_spelling"),
            ("k.below(JSSize::maximum(32).value)", "k.below(2 ^ 32)", "key_spelling"),
            ("! k.symbol() && ! k.indexed()", "! k.symbol()", "key_partition"),
            ("Some(i) => i", "Some(i) => i + 1", "key_rank"),
            ("merge_sort(PropertyKey::rank, keys.filter(PropertyKey::indexed))",
             "keys.filter(PropertyKey::indexed)", "key_partition"),
            ("keys.filter(PropertyKey::other_name)\n        ++ keys.filter(PropertyKey::symbol)",
             "keys.filter(PropertyKey::symbol)\n        ++ keys.filter(PropertyKey::other_name)", "key_partition"),
        ):
            with self.subTest(change=new):
                self.reject_mutation(KEY_ORDER, old, new, law + ".hthr")
        self.reject_mutation(KEY_ORDER, "history.ordinary(obj, s)", "history.ordinary(obj + 1, s)",
                             "key_snapshot.hthr")
        self.reject_mutation(KEY_ORDER.with_name("key_order_inputs.hthr"), "SymbolKey(_) => true",
                             "SymbolKey(_) => false", "key_partition.hthr")

    def test_all_descriptors_requires_live_reads_fresh_storage_and_abrupt_completion(self):
        for old, new, law in (
            ("own.lookup(obj, key)", "own.lookup(target, key)", "dictionary_visit"),
            ("Undefined => Eval::pure(())", "Undefined => vm.ops.error(TypeError)", "dictionary_visit"),
            ("target, key, value)", "obj, key, value)", "dictionary_visit"),
            ("own.keys(obj)", "own.keys(obj + 1)", "dictionary_call"),
            ("factory.create(Some(factory.proto), None)", "factory.create(None, None)", "dictionary_call"),
            ("for_each(keys,", "for_each([],", "dictionary_call"),
            ("Object(target)", "Object(obj)", "dictionary_call"),
        ):
            with self.subTest(change=new):
                self.reject_mutation(ALL_DESCRIPTORS, old, new, law + ".hthr")

    def test_batch_requires_snapshot_order_and_both_passes(self):
        for old, new in (("own.lookup(props, key)", "own.lookup(props + 1, key)"),
                         ("get_object(props, key)", "get_object(props + 1, key)"),
                         ("p.enumerable() == true", "p.enumerable() == false"),
                         ("own.keys(props)", "own.keys(props + 1)")):
            self.reject_mutation(BATCH, old, new, "batch_read.hthr")
        self.reject_mutation(BATCH, "define_property_or_throw(obj, p.key", "define_property_or_throw(obj + 1, p.key",
                             "batch_apply.hthr")
        self.reject_mutation(BATCH, "create(proto, None)", "create(None, None)", "batch_create.hthr")
        self.reject_mutation(BATCH.with_name("eval_list.hthr"), "rest.map(λ tail => [v, ..tail])",
                             "rest.map(λ tail => tail ++ [v])", "batch_order.hthr")

    def test_own_property_proofs_detect_a_different_order_or_answer(self):
        box = "    let obj <- vm.ops.to_object(target);\n"
        key = "    let k <- vm.to_property_key(symbol, digits, input);\n"
        check = "    OwnLookup::has_own_property(method, obj, k)"
        for old, wrong, proof in (
            (box + key + check, key + box + check, "own_priority.hthr"),
            (key + box + check, box + key + check, "own_queries.hthr"),
            ("Some(_) => Eval::pure(true)", "Some(_) => Eval::pure(false)", "own_queries.hthr"),
            ("Eval::pure(p.enumerable())", "Eval::pure(p.configurable())", "own_queries.hthr"),
        ):
            with self.subTest(change=wrong):
                self.reject_mutation(PUBLIC_LOOKUP, old, wrong, proof)

    def test_returned_descriptors_require_the_right_keys_order_and_creation(self):
        self.reject_mutation(PUBLIC_LOOKUP,
                             "factory: DescriptorFactory<S>,\n) → Eval<S, Value> {\n    let obj <- vm.ops.to_object(target)",
                             "factory: DescriptorFactory<S>,\n) → Eval<S, Value> {\n    let obj <- vm.ops.to_object(input)",
                             "lookup_laws.hthr")
        self.reject_mutation(PUBLIC_LOOKUP, "_ => vm.ops.error(TypeError)", "_ => Eval::pure(Undefined)",
                             "lookup_laws.hthr")
        self.reject_mutation(PUBLIC_LOOKUP, "None => Eval::pure(Undefined)", "None => Eval::pure(Null)",
                             "display_fresh.hthr")
        self.reject_mutation(PUBLIC_LOOKUP, "factory.create(Some(factory.proto), None)",
                             "factory.create(None, None)", "display_fresh.hthr")
        for old, new in (("ValueKey, WritableKey", "WritableKey, ValueKey"),
                         ("GetterKey, SetterKey", "SetterKey, GetterKey"),
                         ("EnumerableKey, ConfigurableKey", "ConfigurableKey, EnumerableKey")):
            with self.subTest(change=new):
                self.reject_mutation(PUBLIC_LOOKUP, old, new, "display_order.hthr")

    def test_disposal_recovery_requires_the_right_allocation_writes_and_reads(self):
        for old, changed, law in (
            ("allocate(Some(proto),", "allocate(None,", "error"),
            ("Some([ErrorDataName])", "Some([NumberDataName])", "error"),
            ("f.first, f.x, f.second, f.y", "f.second, f.y, f.first, f.x", "error"),
            ("f.first, f.x, f.second, f.y", "f.first, f.y, f.second, f.x", "error"),
            ("Eval::pure(id)", "Eval::pure(proto)", "error"),
            ("get_object(i, Disposal::error_key)", "get_object(i, Disposal::suppressed_key)", "read"),
            ("rest(prev).map", "rest(x).map", "read"),
            ("Some([v])", "Some([])", "read"),
        ):
            with self.subTest(old=old, changed=changed):
                self.reject_mutation(DIRECTORY / "suppressed_ops.hthr", old, changed, f"suppressed_{law}.hthr")

    def test_disposal_comparison_needs_the_heap_and_sync_result_rule(self):
        for old, wrong in (
            ("n == 7", "n == 8"),
            ("DataProperty(newer, true, false, true)", "DataProperty(newer, true, true, true)"),
            ("inspect(heap(o.state.errors), o.allocations,", "inspect(heap(o.state.errors), o.awaits,"),
        ):
            with self.subTest(old=old):
                self.reject_mutation(DIRECTORY / "disposal_observe.hthr", old, wrong, "disposal_report.hthr")
        self.reject_mutation(disposal.OUTPUT, "(Ok(v), AsyncDispose) =>", "(Ok(v), _) =>", "disposal_ignore.hthr")

    def test_get_dispose_method_repair_rechecks_the_same_theorem(self):
        text = disposal.snapshot()
        right = "1. Let _syncMethod_ be ? GetMethod(_value_, %Symbol.dispose%)."
        wrong = right.replace("Symbol.dispose", "Symbol.asyncDispose")
        bad = text.replace(right, wrong)
        fix = Correction(registration.GET, "", wrong, right, "Use the synchronous fallback key.", (6,))
        client = "registration_select.hthr"
        path = self.directory / registration.OUTPUT.name
        broken, _ = disposal.translate(bad)
        path.write_text(broken[registration.OUTPUT])
        valid = self.check(path.name)
        self.assertEqual(valid.returncode, 0, valid.stdout)
        failed = self.check(client)
        self.assertNotEqual(failed.returncode, 0, failed.stdout)
        self.assertIn(client + ":", failed.stdout)

        repaired, index = disposal.translate(bad, [fix])
        path.write_text(repaired[registration.OUTPUT])
        trace = disposal.explain(index, "GetDisposeMethod")
        for part in (wrong[3:], right[3:], fix.reason):
            self.assertIn(part, trace)
        accepted = self.check(client)
        self.assertEqual(accepted.returncode, 0, accepted.stdout)
        with self.assertRaisesRegex(ValueError, "stale"):
            disposal.translate(text, [fix])

        # A comparison with ESMeta still has to see the two async lookups.
        raw = disposal_tree.definitions(bad, [fix])
        self.assertNotIn(fix.reason, raw)
        self.assertIn("g.keys.async_dispose)).map(adapted", raw)
        self.assertNotIn("g.keys.async_dispose)).map(adapted", path.read_text())
        probe = self.directory / "uncorrected.hthr"
        probe.write_text(raw)
        checked = self.check(probe.name)
        self.assertEqual(checked.returncode, 0, checked.stdout)

    def test_imports_are_live_and_only_the_original_is_writable(self):
        for old, wrong in (
            ("if strict {", "if ! strict {"),
            ("Some(_) => Outside", "Some(_) => Answer(Ok(Undefined))"),
            ("table(link.module_id)", "table(0)"),
            ("Answer(Err(ReferenceError))", "Answer(Err(TypeError))"),
            ("next(target, link.name, true)", "next(env, link.name, true)"),
            ("next(target, link.name, true)", "next(target, name, true)"),
            ("next(target, link.name, true)", "next(target, link.name, false)"),
            ("None => Err(ReferenceError)", "None => Ok(Undefined)"),
            ("Some(v) => Ok(v)", "Some(v) => Ok(Undefined)"),
            ("Bool { true }", "Bool { false }"),
            ("Value { Undefined }", "Value { Null }"),
            ("Indirection::mk(id, target)", "Indirection::mk(id, name)"),
            ("Indirection::mk(id, target)", "Indirection::mk(0, target)"),
            ("else { env.imports(key) }", "else { None }"),
        ):
            with self.subTest(old=old, wrong=wrong):
                self.reject_mutation(MODULE_BINDINGS, old, wrong, "module_read.hthr")
        for old, wrong, proof in (
            ("let id := g.handle(m)", "let id := m", "module_import"),
            ("ops.error(TypeError)", "ops.error(ReferenceError)", "module_reference"),
            ("table(g, s), 1, record", "table(g, s), 0, record", "module_reference"),
            ("Answer(Ok(v)) => (Ok(v), s)", "Answer(Ok(v)) => (Ok(Undefined), s)", "module_reference"),
            ("ModuleCode, d.global", "GlobalCode([]), d.global", "module_reference"),
        ):
            with self.subTest(old=old):
                self.reject_mutation(DIRECTORY / "module_live.hthr", old, wrong, proof + ".hthr")
        for old, wrong in (
            ("immediate(old)", "immediate(Undefined)"),
            ("if yes { Statement::module_sequence(prefix, Declaration::export_names) }",
             "if yes { Declaration::export_names }"),
            ("Declaration::load(q, c.count)", "Declaration::load(q, c.resource)"),
            ("module_sequence(first, use)", "module_sequence(use, first)"),
            ("listing(export_r, prefix), last", "last, listing(export_r, prefix)"),
        ):
            with self.subTest(old=old):
                self.reject_mutation(DIRECTORY / "module_program.hthr", old, wrong, "module_counter.hthr")
        result = self.check("module_consumer.hthr")
        self.assertEqual(result.returncode, 0, result.stdout)

    def test_exit_proofs_require_cleanup_at_the_module_and_correct_settlement(self):
        for old, wrong, proof in (
            ("Some(outer)", "None", "module_exit_laws"),
            ("! m.has_tla", "m.has_tla", "module_exit_laws"),
            ("UseParseNode }", "UseCleanupClosure }", "module_exit_laws"),
            ("UseCleanupClosure }", "UseParseNode }", "module_exit_laws"),
            ("g.read(m.environment, t)", "g.read(0, t)", "module_exit_laws"),
            ("m.body(λ c t => Async::clean(g.cleanup, p, g.read(m.environment, t), c, k, t))",
             "m.body(k)", "module_exit_laws"),
            ("Some(c) => asynchronous(rule, g, p, m, c, s)", "Some(c) => synchronous(g, p, m, s)", "module_exit_laws"),
            ("f.enter(m.context, s)", "s", "module_contrast"),
            ("cleanup(g, p, m, exit(f)", "m.body(exit(f)", "module_contrast"),
            ("back(parent)", "back(m.context)", "module_contrast"),
            ("Some(Err(e))", "Some(Ok(Unused))", "module_contrast"),
        ):
            with self.subTest(old=old):
                self.reject_mutation(module_exit.OUTPUT, old, wrong, proof + ".hthr")
        for old, wrong, proof in (
            ("Undefined, insist(k)", "Null, insist(k)", "module_pause"),
            ("Throwing(e) => k(Err(e), s)", "Throwing(e) => k(Ok(e), s)", "module_await"),
            ("Normal(Some(v)) => k(Ok(v), s)", "Normal(Some(v)) => k(Err(v), s)", "module_await"),
            ("Normal(_) => k(s)", "Normal(_) => None", "module_pause"),
            ("p, v, captured(k)", "p, Undefined, captured(k)", "module_await"),
        ):
            with self.subTest(old=old):
                self.reject_mutation(DIRECTORY / "async_disposal.hthr", old, wrong, proof + ".hthr")
        for name in ("module_null", "module_registration", "module_await"):
            result = self.check(name + ".hthr")
            self.assertEqual(result.returncode, 0, result.stdout)

    def test_async_proofs_detect_reordered_or_lost_transfers(self):
        for old, wrong, proof in (
            ("resume(caller)", "resume(ctx)", "laws"),
            ("f.enter(ctx, s)", "s", "laws"),
            ("Protocol::mk(false, None)", "Protocol::mk(true, Some(UnusedReply))", "laws"),
            ("p.accepts_unused", "true", "laws"),
            ("Normal(None) => false", "Normal(None) => true", "laws"),
            ("next(thrown(e), t)", "next(thrown(e), s)", "laws"),
            ("f.enter(saved, s)", "s", "laws"),
            ("rt.frames.enter(saved, t)", "t", "laws"),
            ("rt.frames.enter(saved, u)", "u", "laws"),
            ("λ e => thrown(e)", "λ e => normal(Some(e))", "callbacks"),
            ("λ v => normal(Some(v))", "λ v => normal(Some(Undefined))", "callbacks"),
            ("Some(normal(Some(Undefined)))", "Some(normal(None))", "callbacks"),
            ("cap.resolve, Undefined, t", "cap.reject, Undefined, t", "callbacks"),
            ("cap.resolve, v, t", "cap.resolve, Undefined, t", "laws"),
            ("(Err(_), _) => FailedPremise", "(Err(_), _) => Completed(normal(Some(UnusedReply)), t)", "laws"),
            ("promises.vm.ops.get_value(ref)", "promises.vm.ops.get_value(Immediate(Undefined))", "callbacks"),
        ):
            with self.subTest(old=old):
                self.reject_mutation(async_context.OUTPUT, old, wrong, f"async_{proof}.hthr")
        for old, wrong in (("p.state_slot(id, s)", "false"),
                           ('ascii("constructor")', 'ascii("other")'),
                           ("Eval::pure(id)", "Eval::pure(ctor)"),
                           ("Object(cap.resolve)", "Object(cap.reject)")):
            with self.subTest(old=old):
                self.reject_mutation(async_context.RESOLUTION, old, wrong, "promise_laws.hthr")
        result = self.check("async_items.hthr")
        self.assertEqual(result.returncode, 0, result.stdout)

    def test_registration_proofs_require_lookup_capture_and_error_order(self):
        for old, wrong, proof in (
            ("g.keys.dispose)).map(direct)", "g.keys.async_dispose)).map(direct)", "select"),
            ("g.keys.async_dispose));", "g.keys.dispose));", "select"),
            ("g.keys.dispose)).map(adapted", "g.keys.async_dispose)).map(adapted", "select"),
            ("object_id(v), m", "None, m", "add"),
            ("Some(EmptyAsync)", "None", "add"),
            ("s.stack ++ [x]", "[x, ..s.stack]", "add"),
            ("Err(e), Active::mk(s.stack, u)", "Err(e), Active::mk([], u)", "add"),
            ("Object(f.code), obj, None", "Object(f.code), Undefined, None", "wrap"),
            ("make(f.realm, s)", "make(0, s)", "wrap"),
            ("Object(cap.reject)", "Object(cap.resolve)", "wrap"),
        ):
            with self.subTest(old=old):
                self.reject_mutation(registration.OUTPUT, old, wrong, f"registration_{proof}.hthr")

    def test_disposal_laws_reject_changed_calls_flags_and_errors(self):
        for old, wrong, proof in (
            ("stack.rev()", "stack", "order"),
            ("method, receiver(obj)", "method, Undefined", "order"),
            ("p with { needs = true }", "p with { needs = false }", "wait"),
            ("p with { needs = false }", "p with { needs = true }", "timing"),
            ("p with { awaited = true }", "p with { awaited = false }", "timing"),
            ("rest(p with { output = raised(x) })", "rest(p)", "counts"),
            ("fields(x, y)", "fields(y, x)", "timing"),
            ('ascii("suppressed")', 'ascii("error")', "timing"),
        ):
            with self.subTest(old=old):
                self.reject_mutation(disposal.OUTPUT, old, wrong, f"disposal_{proof}.hthr")

    def test_hidden_property_laws_reject_changed_attributes_and_value(self):
        for change in ("v, false, false, true", "v, true, true, true", "v, true, false, false",
                       "Undefined, true, false, true"):
            with self.subTest(change=change):
                self.reject_mutation(PUBLIC_DEFINE, "DataProperty(v, true, false, true)",
                                     f"DataProperty({change})", "hidden_property.hthr")

    def test_public_definitions_require_read_order_validation_and_failure_polarity(self):
        self.reject_mutation(PUBLIC_DEFINE, "attribute(EnumerableKey, true)", "attribute(ConfigurableKey, true)",
                             "descriptor_order.hthr")
        self.reject_mutation(PUBLIC_DEFINE, "! (v == Undefined)", "! (v == Null)", "descriptor_errors.hthr")
        self.reject_mutation(PUBLIC_DEFINE, "method(SetterKey, true, TypeError)",
                             "method(GetterKey, true, TypeError)", "descriptor_order.hthr")
        self.reject_mutation(PUBLIC_DEFINE, "if success == false", "if success == true", "define_public_laws.hthr")
        self.reject_mutation(PUBLIC_DEFINE, "map(λ _ => target)", "map(λ _ => input)", "define_public_laws.hthr")

    def test_definition_laws_detect_wrong_writes_and_missing_fields(self):
        self.reject_mutation(DESCRIPTOR_SOURCE, "d.setter().is_some()", "d.getter().is_some()",
                             "descriptor_laws.hthr")
        self.reject_mutation(DESCRIPTOR_SOURCE, "d.writable().unwrap_or(false)", "d.writable().unwrap_or(true)",
                             "descriptor_laws.hthr")
        self.reject_mutation(DEFINE_SOURCE, "Some(ok) => if ok { Unchanged }", "Some(ok) => if ok { Install(old) }",
                             "define_specialization.hthr")
        self.reject_mutation(DEFINE_SOURCE, "d.value().map(λ v => v.same_value(x))",
                             "d.value().map(λ v => v.is_strictly_equal(x))", "descriptor_allowed.hthr")
        self.reject_mutation(DEFINE_SOURCE, "Some(ops.put(id))", "Some(ops.put(id + 1))",
                             "property_store.hthr")

    def test_define_on_an_element_needs_the_first_test_and_converts_the_given_value(self):
        self.reject_mutation(TYPED_OWN, "! d.enumerable.unwrap_or(false)", "d.enumerable.unwrap_or(false)",
                             "typed_limits.hthr")
        self.reject_mutation(TYPED_OWN, "Some(false) => Eval::pure(Some(false))",
                             "Some(false) => Eval::pure(Some(true))", "typed_definition.hthr")
        self.reject_mutation(TYPED_OWN, "n, v, nan)", "n, Undefined, nan)", "typed_definition.hthr")
        self.reject_mutation(TYPED_OWN, "define_own(t.id, key, desc)", "define_own(t.id + 1, key, desc)",
                             "typed_definition.hthr")

    def test_descriptor_proofs_require_the_flags_and_both_deletion_results(self):
        self.reject_mutation(OWN_LOOKUP, "=> Some(AccessorProperty(g, p, e, c))",
                             "=> Some(AccessorProperty(p, g, e, c))", "own_lookup_laws.hthr")
        self.reject_mutation(TYPED_OWN, "DataProperty(v, true, true, true)",
                             "DataProperty(v, true, true, false)", "typed_own_laws.hthr")
        self.reject_mutation(TYPED_OWN, "if b { false } else { true }",
                             "if b { true } else { true }", "typed_own_laws.hthr")
        self.reject_mutation(TYPED_OWN, "slots.remove", "λ _ _ s => s", "typed_copies.hthr")
        self.reject_mutation(REFLECT, "input, delete)", "target, delete)", "typed_delete.hthr")

    def test_reflect_proofs_require_the_actual_method_receiver_and_argument_order(self):
        self.reject_mutation(REFLECT, "method(id, key, value, receiver)",
                             "method(id, key, receiver, value)", "reflect_laws.hthr")
        default = "None => target,\n                Some(given) => given,\n            };\n            method(id, key, receiver)"
        self.reject_mutation(REFLECT, default, default.replace("target", "Undefined"), "reflect_laws.hthr")
        self.reject_mutation(REFLECT, "value, receiver, vm.ops.set)",
                             "input, receiver, vm.ops.set)", "reflect_laws.hthr")
        failure = "vm.ops.error(TypeError),\n    }\n}\n\nfn Calls::reflect_has"
        self.reject_mutation(REFLECT, failure, failure.replace("TypeError", "RangeError"), "reflect_laws.hthr")

    def test_canonical_and_receiver_proofs_require_signed_zero_and_distinct_receivers(self):
        self.reject_mutation(CANONICAL_SOURCE, "JSNumber::zero(true)", "JSNumber::zero(false)",
                             "canonical_laws.hthr")
        self.reject_mutation(CANONICAL_SOURCE, "to_string(digits) == text", "to_string(digits) != text",
                             "canonical_laws.hthr")
        self.reject_mutation(TYPED_METHODS, "if Object(t.id).same_value(receiver)",
                             "if ! Object(t.id).same_value(receiver)", "typed_keys.hthr")
        self.reject_mutation(TYPED_METHODS, "Some(false) => Eval::pure(Some(true))",
                             "Some(false) => ordinary", "typed_keys.hthr")
        self.reject_mutation(TYPED_METHODS, "t.id, key, value, receiver,", "t.id, key, receiver, value,",
                             "typed_keys.hthr")

    def test_element_proofs_need_signed_zero_bound_width_and_call_order(self):
        self.reject_mutation(TYPED_ELEMENTS, "index == JSNumber::zero(true)", "index == JSNumber::zero(false)",
                             "typed_indices.hthr")
        self.reject_mutation(TYPED_ELEMENTS, "Some(i < length)", "Some(i <= length)", "typed_positions.hthr")
        self.reject_mutation(TYPED_ELEMENTS, "m.observe(view, UnorderedRead", "m.observe(view, SequentialRead",
                             "typed_actions.hthr")
        self.reject_mutation(TYPED_ELEMENTS, "m.read_bytes(view.buffer, address,", "m.read_bytes(view.buffer, i,",
                             "typed_actions.hthr")
        self.reject_mutation(TYPED_ELEMENTS, "number, true, OrderUnordered, nan)",
                             "number, false, OrderUnordered, nan)", "typed_actions.hthr")
        self.reject_mutation(TYPED_ELEMENTS, "m.convert_element(symbol, policy, view.name, value)",
                             "m.convert_element(symbol, policy, view.name, Undefined)", "typed_actions.hthr")

    def test_construction_proofs_require_the_generated_slot_writes_and_guard_order(self):
        self.reject_mutation(TYPED_CREATION, "let bytes := k * width;", "let bytes := k + width;",
                             "typed_layout.hthr")
        self.reject_mutation(TYPED_CREATION, "if n < offset + bytes", "if n <= offset + bytes",
                             "typed_layout.hthr")
        self.reject_mutation(TYPED_CREATION, "m.vm.to_index(symbol, policy, length)",
                             "m.vm.to_index(symbol, policy, Undefined)", "typed_built.hthr")
        self.reject_mutation(TYPED_CREATION, "m.vm.to_index(symbol, policy, start)",
                             "m.vm.to_index(symbol, policy, length)", "typed_built.hthr")
        self.reject_mutation(TYPED_CREATION, "Some(true) => m.vm.ops.error(TypeError)",
                             "Some(true) => m.vm.ops.error(RangeError)", "typed_validation.hthr")

    def test_typed_lengths_require_whole_elements_and_a_consistent_byte_slot(self):
        self.reject_mutation(TYPED_WITNESS, "w.view.offset + n *", "w.view.offset + n +", "typed_bounds.hthr")
        self.reject_mutation(TYPED_WITNESS, "(n - w.view.offset) /", "(n + w.view.offset) /", "typed_bounds.hthr")
        self.reject_mutation(TYPED_WITNESS, "Some(n) => Some(n),", "Some(n) => Some(0),", "typed_size.hthr")
        self.reject_mutation(view_editions.TYPED_OUTPUT, "w.early_byte_length()", "w.length()", "typed_size.hthr")

    def test_typed_observations_need_an_actual_view_and_the_selected_read(self):
        self.reject_mutation(TYPED_GETTERS, "m.table(id).view().is_some()", "m.table(id).typed().is_some()",
                             "typed_dispatch.hthr")
        self.reject_mutation(TYPED_GETTERS, "Object(view.buffer)", "Object(view.offset)", "typed_dispatch.hthr")
        path = DIRECTORY / "view_objects.hthr"
        self.reject_mutation(path, "next(pair.fst)), state with { events = pair.snd }",
                             "next(pair.fst)), state with { events = state.events }", "typed_effects.hthr")

    def test_two_buffer_proof_depends_on_the_control_read(self):
        self.reject_mutation(DIRECTORY / "two_control.hthr", "{ t.check_source }", "{ t.source }",
                             "two_control_laws.hthr")

    def test_read_proofs_need_both_locations_and_correct_payload_indices(self):
        self.reject_mutation(memory_model.OUTPUT, "Policy::mk(Offset, Offset)",
                             "Policy::mk(InBlock, Offset)", "two_reads.hthr")
        self.reject_mutation(memory_model.OUTPUT, "Policy::mk(Offset, Offset)",
                             "Policy::mk(Offset, InBlock)", "two_reads.hthr")
        self.reject_mutation(memory_model.OUTPUT, "bytes.get(address - a.index)",
                             "bytes.get(address)", "memory_observations.hthr")

    def test_read_proofs_need_order_and_later_write_exclusion(self):
        self.reject_mutation(memory_model.OUTPUT, "t.source(r, j) < v", "v < t.source(r, j)", "memory_latest.hthr")
        self.reject_mutation(memory_model.CHECKS, "Edge(t, i, j) → i < j",
                             "Edge(t, i, j) → j < i", "memory_order.hthr")

    def test_allocation_proofs_need_size_and_both_event_kinds(self):
        self.reject_mutation(shared_allocation.BLOCK, "OrderInit, true", "OrderInit, false", "allocation_events.hthr")
        self.reject_mutation(shared_allocation.BUFFER, "SeqCst, true", "OrderUnordered, true", "allocation_length.hthr")
        self.reject_mutation(shared_allocation.BUFFER, "create(p, ops, size)", "create(p, ops, n)", "allocation_paths.hthr")

    def test_race_guard_and_partial_overlap_cannot_be_substituted(self):
        self.reject_mutation(race_model.OUTPUT, "Together(Ask(BeforeAB), Ask(BeforeBA))",
                             "Alternative(Ask(BeforeAB), Ask(BeforeBA))", "race_laws.hthr")
        self.reject_mutation(race_model.OUTPUT, "Ask(Overlap)", "Ask(FirstSC)", "race_laws.hthr")

    def test_buffer_comparison_compiles_changed_boolean_branches(self):
        path = self.directory / "buffer_change.hthr"
        rules = {a.name: a for a in read_algorithms(SNAPSHOT)}
        for name, old, new, needle in [
            ("IsFixedLengthArrayBuffer", "return *false*", "return *true*", "{ true }"),
            ("GetRawBytesFromSharedBlock", "let _noTear_ be *true*", "let _noTear_ be *false*",
             "let no_tear := false;"),
        ]:
            with self.subTest(name=name):
                rule = rules[name]
                changed = replace(rule, steps=tuple(line.replace(old, new) for line in rule.steps))
                source = "import self::array_buffer;\n" + buffer_model.comparison(changed)
                self.assertIn(needle, source)
                # The new operation must type check by itself.
                path.write_text(source.split("theorem compare_buffer_")[0], encoding="utf-8")
                valid = self.check(path.name)
                self.assertEqual(valid.returncode, 0, valid.stdout)
                path.write_text(source, encoding="utf-8")
                result = self.check(path.name)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("`Refl()` proves an equality only", result.stdout)

    def test_buffer_events_require_the_right_bytes_and_the_right_agent(self):
        for before, after, law in [
            ("index + size), ex))", "index + size + 1), ex))", "local_buffer.hthr"),
            ("put_window(index, bytes)", "put_window(index + 1, bytes)", "local_buffer.hthr"),
            ("ex.events(who).len(), order.tag()", "0, order.tag()", "buffer_events.hthr"),
            ("logged.record(event, bytes)", "logged.record(event, [])", "buffer_events.hthr"),
            ("WriteSharedMemory(event, bytes)", "WriteSharedMemory(event, [])", "shared_buffer.hthr"),
            ("EBigUint64, true, order", "EBigUint64, false, order", "shared_buffer.hthr"),
        ]:
            with self.subTest(change=before):
                self.reject_mutation(BUFFER, before, after, law)

    def test_one_string_needs_both_the_table_and_the_two_parsers(self):
        # A different Number conversion still has exactly the right type.
        self.reject_mutation(TYPED_ARRAY, "EInt16, 2, Some(UseInt16)", "EInt16, 2, Some(UseInt32)",
                             "element_width.hthr")
        self.reject_mutation(DIRECTORY / "element_convert.hthr",
                             "UseUint8Clamp => Number(n.to_uint8_clamp())",
                             "UseUint8Clamp => Number(n.to_uint8())", "element_calls.hthr")
        # One step towards zero makes Int8, Uint8 and Uint8Clamped all read zero.
        path = self.directory / "array_text.hthr"
        source = path.read_text()
        self.assertEqual(source.count('"-4295033089"'), 1)
        path.write_text(source.replace('"-4295033089"', '"-4295033088"'))
        failed = self.check(path.name)
        self.assertNotEqual(failed.returncode, 0, failed.stdout)
        self.assertIn(path.name + ":", failed.stdout)

    def test_exact_count_of_rounding_disagreements(self):
        result = self.check("half_count.hthr")
        self.assertEqual(result.returncode, 0, result.stdout)

    def test_one_number_distinguishes_all_rounding_chains(self):
        result = self.check("half_complete.hthr")
        self.assertEqual(result.returncode, 0, result.stdout)

    def test_rounding_chains_must_preserve_input_conversion(self):
        result = self.check("cast_effects.hthr")
        self.assertEqual(result.returncode, 0, result.stdout)
        # A second evaluation on Number input is invisible. An arbitrary
        # object can observe it, even when both numeric results agree.
        call = "vm.to_number(symbol, policy, argument)"
        self.reject_mutation(MATH_ROUND, call + ".map(JSNumber::math_f16round)",
                             f"{call}.bind(λ _ => {call}.map(JSNumber::math_f16round))", "cast_effects.hthr")

    def test_enumerate_float_words_invisible_to_byte_order(self):
        result = self.check("endian_ieee.hthr")
        self.assertEqual(result.returncode, 0, result.stdout)

    def test_collisions_on_arbitrary_input_bytes(self):
        result = self.check("raw_collisions.hthr")
        self.assertEqual(result.returncode, 0, result.stdout)

    def test_twelve_readings_survive_byte_round_trips(self):
        result = self.check("array_raw.hthr")
        self.assertEqual(result.returncode, 0, result.stdout)

    def test_both_byte_operations_must_match_the_readings(self):
        for old, wrong in (
            ("order(little, raw)", "order(! little, raw)"),
            ("order(little, bs)", "order(! little, bs)"),
            ("t.is_unsigned(),", "! t.is_unsigned(),"),
            ("read_half(bs)", "read_single(bs)"),
            ("write_double(v, nan.double)", "write_single(v, nan.single)"),
        ):
            with self.subTest(old=old):
                self.reject_mutation(RAW_BYTES, old, wrong, "raw_roundtrip.hthr")

    def test_element_rows_and_no_tear_preserve_distinctions(self):
        self.reject_mutation(TYPED_ARRAY, "EInt16, 2, Some(UseInt16)", "EInt16, 4, Some(UseInt16)",
                             "element_identity.hthr")
        self.reject_mutation(TYPED_ARRAY, "Some(UseBigInt64)", "Some(UseInt16)", "element_laws.hthr")
        # Change both the search and the compiled cases together. The
        # compiler proof still holds but the conversion column disagrees.
        rule = next(r for r in read_algorithms(SNAPSHOT) if r.name == "IsUnsignedElementType")
        steps = tuple(s.replace("~uint16~", "~int16~") for s in rule.steps)
        self.reject_mutation(TYPED_ARRAY, element_model.operation(rule),
                             element_model.operation(replace(rule, steps=steps)), "element_laws.hthr")
        rule = next(r for r in read_algorithms(SNAPSHOT) if r.name == "IsNoTearConfiguration")
        steps = tuple(s.replace("~unordered~", "~seq-cst~") for s in rule.steps)
        self.reject_mutation(TYPED_ARRAY, element_model.operation(rule),
                             element_model.operation(replace(rule, steps=steps)), "element_laws.hthr")

    def test_element_compilation_must_agree_with_interpretation(self):
        path = self.directory / TYPED_ARRAY.name
        text = path.read_text()
        self.assertEqual(text.count("EUint8Clamped => true"), 1)
        path.write_text(text.replace("EUint8Clamped => true", "EUint8Clamped => false"))
        failed = self.check(path.name)
        self.assertNotEqual(failed.returncode, 0, failed.stdout)
        self.assertIn("typed_array.hthr:", failed.stdout)

    def test_version_dictionary_and_getters_need_proofs(self):
        for source, change, law in (
            ('ascii("oldVersion")', 'ascii("newVersion")', "idl_binding.hthr"),
            ("<- read(GetNewVersion)", "<- read(GetOldVersion)", "idl_indexeddb.hthr"),
            ("Null => Eval::pure(None)", "Null => Eval::pure(Some(0))", "idl_event_versions.hthr"),
            ("e.flags.bubbles, e.flags.cancelable", "false, false", "idl_event_flags.hthr"),
            ("IDLInteger::to_js(e.old_version)", "IDLInteger::to_js(0)", "idl_event_versions.hthr"),
        ):
            with self.subTest(source=source):
                self.reject_mutation(web_versions.OUTPUT, source, change, law)

    def test_web_integer_modes_and_readback_need_proofs(self):
        for source, change, law in [
            ("<= r { r -", "< r { r -", "idl_words.hthr"),
            ("z < t.lower()", "z <= t.lower()", "idl_enforce.hthr"),
            ("JSRound::nearest(x, true)", "JSRound::nearest(x, false)", "idl_clamp.hthr"),
            ("None => vm.ops.error(TypeError)", "None => vm.ops.error(RangeError)", "idl_calls.hthr"),
        ]:
            with self.subTest(source=source):
                self.reject_mutation(web_integers.OUTPUT, source, change, law)

    def test_decimal_readback_depends_on_roundmvresult(self):
        self.reject_mutation(DIRECTORY / "numeric_value.hthr", "Truncate => option1,",
                             "Truncate => option2,", "numeric_value_laws.hthr")
        self.reject_mutation(DIRECTORY / "numeric_value.hthr", "if p.radix == 10 {",
                             "if p.radix == 8 {", "numeric_value_laws.hthr")

    def test_changing_the_first_ambiguous_offset_breaks_minimality(self):
        model = "decimal_minimum.hthr"
        source = (DIRECTORY / model).read_text()
        self.assertEqual(source.count("base + 8191"), 1)
        (self.directory / model).write_text(source.replace("base + 8191", "base + 8192"))
        failed = self.check(model)
        self.assertNotEqual(failed.returncode, 0, failed.stdout)
        self.assertIn(model + ":", failed.stdout)

    def test_ordinary_creation_requires_an_open_object_with_private_elements(self):
        self.reject_mutation(CREATION, "ExtensibleName, Data(Boolean(true))",
                             "ExtensibleName, Data(Boolean(false))", "creation_laws.hthr")
        self.reject_mutation(CREATION, "PrivateElementsName, Privates([])",
                             "PrivateElementsName, Data(Undefined)", "creation_laws.hthr")

    def test_bitwise_step_and_sign_mutations(self):
        for before, after in [
            ("if x && y", "if x || y"),
            ("s.shift + 1", "s.shift + 2"),
            ("s.y - BitLoop::weight(y)", "s.y - BitLoop::weight(x)"),
            ("s.result - OfNat", "s.result + OfNat"),
            ("x == -1", "x == 1"),
        ]:
            with self.subTest(before=before):
                self.reject_mutation(BIGINT_BITWISE, before, after, "bigint_bit_laws.hthr")
        self.reject_mutation(bitwise_model.OUTPUT, "DraftBits::sign_bit(op, s.x", "DraftBits::sign_bit(BAnd, s.x",
                             "draft_bitwise_laws.hthr")
        self.reject_mutation(BIGINT_BITWISE, "bitwise(BAnd, x, y)", "bitwise(BOr, x, y)", "bigint_context.hthr")

    def test_shift_mutations_break_the_bit_laws(self):
        for before, after in [
            ("left_shift(x, -y)", "left_shift(x, y)"),
            ("x / OfNat", "x * OfNat"),
            ("x * OfNat", "y * OfNat"),
        ]:
            with self.subTest(before=before):
                self.reject_mutation(BIGINT_SHIFTS, before, after, "bigint_shift_bits.hthr")

    def test_partial_methods_detect_wrong_values_or_error_allocations(self):
        for before, after, law in [
            ("if y == 0", "if x == 0", "bigint_division.hthr"),
            ("n - d * q", "n + d * q", "bigint_division.hthr"),
            ("ops.error(TypeError)", "ops.error(RangeError)", "bigint_errors.hthr"),
            ("if exponent < 0", "if exponent <= 0", "bigint_errors.hthr"),
        ]:
            with self.subTest(before=before):
                self.reject_mutation(BIGINT_PARTIAL, before, after, law)
        self.reject_mutation(DIRECTORY / "bigint_compiler.hthr", "Power(k) => x.pow(k)",
                             "Power(k) => x.pow(w)", "bigint_context.hthr")

    def test_arithmetic_mutations_break_the_word_proofs(self):
        self.reject_mutation(BIGINT_ARITHMETIC, "-x - 1", "-x + 1", "bigint_polynomial.hthr")
        self.reject_mutation(BIGINT_ARITHMETIC, "x * y", "x + y", "bigint_context.hthr")
        self.reject_mutation(DIRECTORY / "bigint_compiler.hthr", "BigN::recast(sign, w, size.value, x)",
                             "BigN::recast(false, w, size.value, x)", "bigint_context.hthr")

    def test_reordering_or_reversing_operands_breaks_transport(self):
        compiler = DIRECTORY / "bigint_compiler.hthr"
        self.reject_mutation(compiler, "Minus => x.sub(y)", "Minus => y.sub(x)", "bigint_context.hthr")
        self.reject_mutation(compiler, "left.bind(λ x => right.bind(alg.binary(op, x)))",
                             "right.bind(λ y => left.bind(λ x => alg.binary(op, x, y)))",
                             "bigint_rewrite.hthr")

    def test_radix_mutations_break_the_proofs(self):
        self.reject_mutation(BIGINT_TEXT, "87 + d", "55 + d", "radix_code.hthr")
        self.reject_mutation(BIGINT_TEXT, "Integral(10)", "Integral(16)", "radix_method.hthr")
        self.reject_mutation(BIGINT_TEXT, "None => vm.ops.error(RangeError)", "None => vm.ops.error(TypeError)",
                             "radix_method.hthr")
        self.reject_mutation(radix_draft.OUTPUT, "arg, Truncate, Some(2)", "arg, Reject, Some(2)",
                             "draft_radix_laws.hthr")

    def test_early_float_returns_and_format_are_proved(self):
        self.reject_mutation(MATH_ROUND, "n.half()", "n.single()", "math_float_laws.hthr")
        self.reject_mutation(MATH_ROUND, "n.single()", "n.half()", "math_float_laws.hthr")
        self.reject_mutation(MATH_ROUND, "n } else { n.half()", "JSNumber::zero(false) } else { n.half()",
                             "math_float_laws.hthr")

    def test_changed_rounding_policy_breaks_math_laws(self):
        self.reject_mutation(MATH_ROUND, "-JSRound::half <= q", "-JSRound::half < q", "math_round_laws.hthr")
        self.reject_mutation(MATH_ROUND, "nearest(q, false)", "nearest(q, true)", "math_round_laws.hthr")
        self.reject_mutation(MATH_ROUND, "nearest(q, true)", "nearest(q, false)", "clamp_laws.hthr")
        self.reject_mutation(MATH_ROUND, "clamp(fval(binary64, f), 0, 255)", "clamp(fval(binary64, f), 0, 254)",
                             "clamp_laws.hthr")

    def test_number_width_changes_fail_the_checked_notes_and_draft(self):
        self.reject_mutation(NUMBER_WIDTH, "narrow(true, 32, n)", "narrow(true, 16, n)", "number_width_notes.hthr")
        self.reject_mutation(NUMBER_WIDTH, "narrow(false, 8, n)", "narrow(true, 8, n)", "draft_number_laws.hthr")
        self.reject_mutation(fixed_width.OUTPUT, "to_fixed_size_integer(z, true, 31)",
                             "to_fixed_size_integer(z, false, 31)", "draft_number_laws.hthr")

    def test_width_mutations_break_word_and_effect_proofs(self):
        self.reject_mutation(BIGINT_WIDTH, "BigN::signed(width.value, z)", "BigN::unsigned(width.value, z)",
                             "bigint_width_laws.hthr")
        self.reject_mutation(DIRECTORY / "bigint_bits.hthr", "<= r + r", "< r + r", "bigint_mod.hthr")
        self.reject_mutation(fixed_width.OUTPUT, "OfNat(2 ^ k) <= r", "OfNat(2 ^ k) < r", "draft_width_laws.hthr")

    def test_bigint_table_and_number_errors_have_distinct_laws(self):
        for old, wrong in [("PNull) => ops.error(TypeError)", "PNull) => ops.error(SyntaxError)"),
                           ("None => ops.error(SyntaxError)", "None => ops.error(TypeError)"),
                           ("None => ops.error(RangeError)", "None => ops.error(SyntaxError)"),
                           ("if b { 1 } else { 0 }", "if b { 0 } else { 1 }")]:
            with self.subTest(old=old):
                self.reject_mutation(BIGINT_CONVERSIONS, old, wrong, "bigint_laws.hthr")

    def test_constructor_proofs_check_sign_and_prototype_selection(self):
        self.reject_mutation(CONSTRUCTORS, "JSNumber::zero(false)", "JSNumber::zero(true)", "constructor_laws.hthr")
        self.reject_mutation(CONSTRUCTORS, "NumberProto", "BooleanProto", "constructor_laws.hthr")

    def test_wrong_constructor_key_breaks_prototype_lookup(self):
        self.reject_mutation(REALMS, 'ascii("prototype")', 'ascii("constructor")', "realm_laws.hthr")

    def test_type_correct_empty_slot_breaks_unboxing(self):
        self.reject_mutation(UNBOX, "slots.number_data", "PrimitiveSlots::vacant.number_data", "unbox_laws.hthr")

    def test_strengthening_may_to_every_breaks_the_draft_proof(self):
        self.reject_mutation(safe_notes.OUTPUT, "∃ k: ℕ, 2 ^ 53 <= k ∧ SafeInteger::Shared(OfNat(k))",
                             "∀ k: ℕ, 2 ^ 53 <= k → SafeInteger::Shared(OfNat(k))", "note_laws.hthr")

    def test_typed_number_predicate_error(self):
        self.reject_mutation(PREDICATES, "in_range(z, 53)", "in_range(z, 52)", "predicate_laws.hthr")

    def test_typed_decimal_mutations_break_rendering(self):
        for old, wrong in (("OfNat(21)", "OfNat(15)"), ("0x0030", "0x0031"), ('ascii("0")', 'ascii("1")')):
            with self.subTest(old=old):
                self.reject_mutation(index_format.OUTPUT, old, wrong, "decimal_render.hthr")

    def test_length_errors_are_well_typed_but_break_the_proofs(self):
        before = "    let len <- vm.length_of_array_like(symbol, policy, obj);\n"
        index = "    let p <- vm.to_integer_or_infinity(symbol, policy, index);\n"
        for file, old, wrong, law in (
                (LENGTHS, "fit(n, JSSize::maximum(53))", "fit(n, JSSize::maximum(52))", "size_laws.hthr"),
                (LENGTHS, "None => vm.ops.error(RangeError)", "None => vm.ops.error(TypeError)", "size_laws.hthr"),
                (LENGTHS, before + index, index + before, "array_laws.hthr"),
                (draft.INDEX_OUTPUT, "JSSize::fit(n, JSSize::maximum(53))",
                                     "JSSize::fit(n, JSSize::maximum(52))", "draft_size_laws.hthr")):
            with self.subTest(file=file, change=wrong):
                self.reject_mutation(file, old, wrong, law)
        for file in ("array_laws.hthr", "draft_size_laws.hthr"):
            restored = self.check(file)
            self.assertEqual(restored.returncode, 0, restored.stdout)

    def test_index_errors_are_well_typed_but_break_the_proofs(self):
        for file, old, wrong, law in [
                (POSITION, "=> Unbounded(sign)", "=> Unbounded(! sign)", "position_laws.hthr"),
                (STRING_ACCESS, "p.relative(s.value.len()).offset(s)", "p.offset(s)", "draft_index_laws.hthr"),
                (draft.INDEX_OUTPUT, "z < 0", "z > 0", "draft_index_laws.hthr"),
                (STRING_ACCESS, "None => Undefined,\n        Some(k) => Number",
                                "None => Null,\n        Some(k) => Number", "access_laws.hthr")]:
            with self.subTest(file=file, law=law):
                self.reject_mutation(file, old, wrong, law)
        for file in ("draft_index_laws.hthr", "access_identity.hthr"):
            restored = self.check(file)
            self.assertEqual(restored.returncode, 0, restored.stdout)

    def test_url_encoding_errors_are_well_typed_but_break_the_proofs(self):
        for file, old, wrong, law in [
                (opaque_model.PERCENT, "[0x2b]", "[0x25]", "percent_laws.hthr"),
                (opaque_model.OPAQUE, "if delimit(t)", "if ! delimit(t)", "opaque_laws.hthr"),
                (opaque_model.FORM_DATA, "field(r.name)", "field(r.value)", "form_laws.hthr"),
                (opaque_model.OPAQUE, "query = value", "query = url.query", "url_associated.hthr")]:
            with self.subTest(file=file, law=law):
                self.reject_mutation(file, old, wrong, law)
        for file in ("url_associated.hthr", "percent_ascii.hthr"):
            restored = self.check(file)
            self.assertEqual(restored.returncode, 0, restored.stdout)

    def test_encoder_errors_are_well_typed_but_break_the_proofs(self):
        for file, old, wrong, law in [
                (text_encoder.BUFFER, "width <= space", "width < space", "encode_into_laws.hthr"),
                (text_encoder.BUFFER, "destination.drop(written)", "destination", "encode_into_laws.hthr"),
                (text_encoder.BUFFER, "{ 2 } else { 1 }", "{ 3 } else { 1 }", "encode_resume.hthr"),
                (text_encoder.ENCODER, "bytes(word(c), 3, 0xf0)", "bytes(word(c), 3, 0xf1)", "byte_laws.hthr")]:
            with self.subTest(file=file, law=law):
                self.reject_mutation(file, old, wrong, law)
        for file in ("encode_resume.hthr", "byte_laws.hthr"):
            restored = self.check(file)
            self.assertEqual(restored.returncode, 0, restored.stdout)

    def test_query_errors_are_well_typed_but_break_the_proofs(self):
        for file, old, wrong, law in [
                (url_methods.OUTPUT, "delete(t, name, None)", "t", "url_laws.hthr"),
                (url_methods.OUTPUT, "rows.sort_by(key)", "rows.rev().sort_by(key)", "url_sort_laws.hthr"),
                (url_methods.CALLS, "            Some(Undefined) => Eval::pure(None),\n", "", "url_arguments.hthr")]:
            with self.subTest(file=file, law=law):
                self.reject_mutation(file, old, wrong, law)
        restored = self.check("url_arguments.hthr")
        self.assertEqual(restored.returncode, 0, restored.stdout)

    def test_wrong_replacement_preserves_length_but_breaks_infra(self):
        # Still a well-typed and length-preserving repair to a scalar value.
        # Only comparison with the independent Infra conversion distinguishes it.
        path = self.directory / CODE_POINTS.name
        broken = CODE_POINTS.read_text().replace("literal(0xfffd)", "literal(0x003f)")
        self.assertNotEqual(broken, CODE_POINTS.read_text())
        path.write_text(broken)
        valid = self.check("repair_laws.hthr")
        self.assertEqual(valid.returncode, 0, valid.stdout)
        failed = self.check("infra_laws.hthr")
        self.assertNotEqual(failed.returncode, 0, failed.stdout)
        self.assertIn("infra_laws.hthr", failed.stdout)
        path.write_text(CODE_POINTS.read_text())
        restored = self.check("web_string_laws.hthr")
        self.assertEqual(restored.returncode, 0, restored.stdout)

    def test_well_typed_iteration_errors_fail_the_laws(self):
        rule = next(a for a in read_algorithms(SNAPSHOT) if a.name == "Map.prototype.forEach")
        call = next(i for i, line in enumerate(rule.steps, 1) if "Perform ? Call" in line)
        original = "_e_.[[Value]], _e_.[[Key]]"
        swapped = rule.steps[call - 1].replace(original, "_e_.[[Key]], _e_.[[Value]]")
        path = self.directory / VISITS.name
        for broken in (
            generate(read_algorithms(change_step(rule, call, swapped)))[VISITS],
            VISITS.read_text().replace("Succ(index), answer.snd", "Succ(index), h"),
        ):
            self.assertNotEqual(broken, VISITS.read_text())
            path.write_text(broken)
            checked = self.check(path.name)
            self.assertEqual(checked.returncode, 0, checked.stdout)
            failed = self.check("visit_laws.hthr")
            self.assertNotEqual(failed.returncode, 0, failed.stdout)
            self.assertIn("visit_laws.hthr", failed.stdout)
        path.write_text(VISITS.read_text())
        restored = self.check("visit_repeat.hthr")
        self.assertEqual(restored.returncode, 0, restored.stdout)

    def test_wrong_conversion_order_or_zero_rule_breaks_comparison_laws(self):
        rules = {r.name: r for r in read_algorithms(SNAPSHOT)}
        path = self.directory / ORDER.name
        for name, number, before, after, law in (
                (">", 5, "*false*", "*true*", "order_operators.hthr"),
                ("Number::lessThan", 4, "*false*", "*true*", "numeric_order.hthr")):
            rule = rules[name]
            step = rule.steps[number - 1]
            self.assertIn(before, step)
            broken = change_step(rule, number, step.replace(before, after))
            path.write_text(generate(read_algorithms(broken))[ORDER])
            checked = self.check(path.name)
            self.assertEqual(checked.returncode, 0, checked.stdout)
            failed = self.check(law)
            self.assertNotEqual(failed.returncode, 0, failed.stdout)
            self.assertIn(law, failed.stdout)
        path.write_text(ORDER.read_text())
        restored = self.check("order_operators.hthr")
        self.assertEqual(restored.returncode, 0, restored.stdout)

    def test_wrong_result_in_the_primitive_table_breaks_a_client_proof(self):
        rule = next(a for a in read_algorithms(SNAPSHOT) if a.name == "IsLooselyEqual")
        self.assertIn("If _x_ is *null* and _y_ is *undefined*", rule.steps[2])
        broken = change_step(rule, 3, rule.steps[2].replace("*true*", "*false*"))
        code = generate(read_algorithms(broken))[LOOSE_OPERATIONS]
        path = self.directory / LOOSE_OPERATIONS.name
        path.write_text(code)
        generated = self.check(path.name)
        self.assertEqual(generated.returncode, 0, generated.stdout)
        failed = self.check("loose_laws.hthr")
        self.assertNotEqual(failed.returncode, 0, failed.stdout)
        self.assertIn("loose_laws.hthr", failed.stdout)
        self.assertIn("Refl()", failed.stdout)
        path.write_text(LOOSE_OPERATIONS.read_text())
        restored = self.check("loose_laws.hthr")
        self.assertEqual(restored.returncode, 0, restored.stdout)

    def test_symmetric_bad_table_breaks_the_independent_equations(self):
        table = self.directory / LOOSE_OPERATIONS.name
        text = table.read_text()
        self.assertEqual(text.count("None => false"), 2)
        table.write_text(text.replace("None => false", "None => true"))
        laws = self.check("loose_laws.hthr")
        self.assertEqual(laws.returncode, 0, laws.stdout)
        failed = self.check("loose_equations.hthr")
        self.assertNotEqual(failed.returncode, 0, failed.stdout)
        self.assertIn("loose_equations.hthr", failed.stdout)
        table.write_text(text)
        restored = self.check("loose_equations.hthr")
        self.assertEqual(restored.returncode, 0, restored.stdout)

    def test_equations_detect_a_missing_edit_in_the_ordered_body(self):
        raw = next(a for a in read_algorithms(SNAPSHOT) if a.name == "IsLooselyEqual")
        partly, = correct([raw], [CORRECTIONS[0]])
        body = loose_unfold.generate(raw, partly, WEB_HOST)
        path = self.directory / LOOSE_UNFOLD.name
        path.write_text("import self::loose_spec;\n" + body + "\n")
        generated = self.check(path.name)
        self.assertEqual(generated.returncode, 0, generated.stdout)
        failed = self.check("loose_equations.hthr")
        self.assertNotEqual(failed.returncode, 0, failed.stdout)
        self.assertIn("loose_equations.hthr", failed.stdout)

    def test_both_sides_of_the_rounding_comparison_require_proofs(self):
        path = self.directory / "bits.hthr"
        one = 0x3ff0000000000000
        rows = [numeric_probes.Case("-0"), numeric_probes.Case("1.00000000000000011102")]
        raw = round_probes.proof_file(rows, [32], [[0, 1 << 63], [one, one + 1, one + 2]])
        self.assertIn("theorem mismatch_2_3", raw)
        self.assertIn("theorem match_1_2: Permits(", raw)
        self.assertIn("exact_fields(text_2", raw)
        path.write_text(raw)
        result = self.check(path.name)
        self.assertEqual(result.returncode, 0, result.stdout)
        path.write_text(raw.replace("Digits(true, 0, 0)", "Digits(false, 0, 0)", 1))
        result = self.check(path.name)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("pair_1", result.stdout)

    def test_conflict_certificate_survives_decimal_aliases(self):
        a = "1.00000000000000011102"
        b = " -00010000000000000001110200e-22 "
        rows = [numeric_probes.Case(text) for text in (a, b)]
        choices = [round_probes.endpoints(case.text, [32]) for case in rows]
        low, high = choices[0]
        sign = round_probes.SIGN
        self.assertNotEqual(low, high)
        self.assertEqual(choices[1], (low | sign, high | sign))
        self.assertEqual(round_probes.coefficient(a, [32]), round_probes.coefficient(b, [32]))
        self.assertEqual(round_probes.conflict(rows, [32], choices, (low, high | sign)), (0, 1))
        self.assertEqual(round_probes.conflict(rows, [32], choices, (low, 0)), (1, 1))
        self.assertIsNone(round_probes.conflict(rows, [32], choices, (high, high | sign)))
        path = self.directory / "aliases.hthr"
        observed = [[low, high], [high | sign]]
        policies = [(high, high | sign)]
        def certify(first):
            raw = round_probes.proof_file(rows, [32], observed, policies, [(0, first, 1, high | sign)])
            self.assertIn("theorem conflict_1: ¬Compatible", raw)
            self.assertIn("listed(c, [text_1])", raw)
            path.write_text(raw)
            return self.check(path.name)

        ok = certify(low)
        self.assertEqual(ok.returncode, 0, ok.stdout)
        wrong = certify(high)
        self.assertNotEqual(wrong.returncode, 0, wrong.stdout)
        self.assertIn("aliases.hthr:", wrong.stdout)

    def test_pointwise_legal_can_still_violate_the_shared_rounding_policy(self):
        path = self.directory / "joint.hthr"
        text = "1.00000000000000011102"
        rows = [numeric_probes.Case(text), numeric_probes.Case("-" + text)]
        a, b = round_probes.endpoints(text, [32])
        answers = (a, b | round_probes.SIGN)
        path.write_text(round_probes.proof_file(rows, [32], [[v] for v in answers], [answers]))
        result = self.check(path.name)
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertIn("text_1.to_number(NumericProbe::policy_1)", result.stdout)
        self.assertNotIn("match_", result.stdout)

    def test_carry_digit_and_radix_evidence_in_the_generated_table(self):
        path = self.directory / numeric_grammar.OUTPUT.name
        original = path.read_text()
        good = self.check(path.name)
        self.assertEqual(good.returncode, 0, good.stdout)
        for before, after in (("Q3, WholeDigit(0)", "Q3, WholeDigit(10)"),
                              ("Q3, WholeDigit(0)", "Q3, WholeDigit(1)"),
                              ("WholeDigit(c - 48)", "WholeDigit(c - 49)"),
                              ("FractionDigit(c - 48)", "FractionDigit(c - 47)"),
                              ("ExponentDigit(c - 48)", "ExponentDigit(c - 49)"),
                              ("seen: c == 45", "seen: c == 44"),
                              ("Q8, Radix(2)", "Q8, Radix(8)"),
                              ("Q1, Minus", "Q3, Minus"),
                              ("c, 49, 57, 48, 10", "c, 49, 58, 48, 10")):
            with self.subTest(after=after):
                self.assertIn(before, original)
                path.write_text(original.replace(before, after, 1))
                rejected = self.check(path.name)
                self.assertNotEqual(rejected.returncode, 0, rejected.stdout)
                self.assertRegex(rejected.stdout, r"error: (?:`Refl\(\)`|type mismatch|K1 rejected declaration)")

    def test_proposal_correction_only_matches_the_intended_projected_step(self):
        path = self.directory / nonextensible.OUTPUT.name
        original = "If ? IsExtensible(_O_) is *false*, throw a *TypeError* exception."
        wrong = original.replace("TypeError", "RangeError")
        text = nonextensible.pinned().replace(original, wrong)
        path.write_text(nonextensible.generate(text), encoding="utf-8")
        result = self.check("proposal_laws.hthr")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("proposal_laws.hthr:", result.stdout)
        fix = Correction(nonextensible.FIELD, "", "1. " + wrong, "1. " + original,
                         "Restore the error for a non-extensible receiver.", path=(2,))
        for stale in (replace(fix, path=(3,)), replace(fix, clause=nonextensible.MEMBER)):
            with self.assertRaisesRegex(ValueError, "stale"):
                nonextensible.generate(text, (stale,))
        repaired = nonextensible.generate(text, (fix,))
        self.assertIn(f"// Correction: {fix.reason}", repaired)
        path.write_text(repaired, encoding="utf-8")
        result = self.check("proposal_laws.hthr")
        self.assertEqual(result.returncode, 0, result.stdout)

    def test_extensibility_drift_reaches_the_agreement_proof(self):
        rules = {r.name: r for r in read_algorithms(SNAPSHOT)}
        path = self.directory / "review.hthr"
        for name, step, before, after, expected in [
                ("Object.isExtensible", 1, "*false*", "*true*", "Extensibility_object_value"),
                ("ProxyExoticObject.[[IsExtensible]]", 10, "TypeError", "RangeError", "ProxyStatus_is_extensible")]:
            with self.subTest(operation=name):
                rule = rules[name]
                line = rule.steps[step - 1]
                self.assertIn(before, line)
                changed = change_step(rule, step, line.replace(before, after))
                path.write_text(agreement(changed.encode()), encoding="utf-8")
                result = self.check(path.name)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("candidate_" + expected, result.stdout)

    def test_inlined_bitwise_review_checks_both_dispatches(self):
        path = self.directory / "review.hthr"
        before = clauses(SNAPSHOT)
        merged = bitwise_model.SNAPSHOT.read_text(encoding="utf-8")
        candidate = SNAPSHOT.replace(before[bitwise_model.BITWISE_LOOP], merged)
        for clause in bitwise_model.DIGIT_HEADERS:
            candidate = candidate.replace(before[clause], "")
        with self.assertRaisesRegex(ValueError, "missing clauses"):
            agreement(candidate.replace(merged, merged.replace("oldids=", "changed=")).encode())
        path.write_text(agreement(candidate.encode()), encoding="utf-8")
        ok = self.check(path.name)
        self.assertEqual(ok.returncode, 0, ok.stdout)
        for variable, method in [("_resultBit_", "result_bit"), ("_signBit_", "sign_bit")]:
            old = f"Let {variable} be the result of applying the single-bit <code>AND</code>"
            self.assertEqual(candidate.count(old), 1)
            wrong = candidate.replace(old, old.replace("AND</code>", "OR</code> (inclusive OR)"))
            path.write_text(agreement(wrong.encode()), encoding="utf-8")
            result = self.check(path.name)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("candidate_DraftBits_" + method, result.stdout)

    def test_date_upgrade_checks_both_sides_of_the_new_call(self):
        path = self.directory / "review.hthr"
        candidate = SNAPSHOT.replace(clauses(SNAPSHOT)[DATE], draft.SNAPSHOT.read_text(encoding="utf-8"))
        path.write_text(agreement(candidate.encode()), encoding="utf-8")
        result = self.check(path.name)
        self.assertEqual(result.returncode, 0, result.stdout)
        for before, after, definition in [
            ('*"number"*, *"default"* »', '*"number"*, *"other"* »', "candidate_date_to_primitive"),
            ("~reject~, «", "~coerce~, «", "candidate_date_to_primitive"),
            ("Else, throw a *RangeError*", "Else, throw a *TypeError*", "candidate_validate_string_option"),
        ]:
            with self.subTest(before=before):
                self.assertEqual(candidate.count(before), 1)
                path.write_text(agreement(candidate.replace(before, after).encode()), encoding="utf-8")
                result = self.check(path.name)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn(definition, result.stdout)

    def test_review_distinguishes_renaming_from_a_changed_branch(self):
        path = self.directory / "review.hthr"
        renamed = EARLIER_BRANCH.replace("_lVal_", "_leftValue_")
        path.write_text(agreement(renamed.encode()), encoding="utf-8")
        self.assertIn("match left.read().run(s).fst", path.read_text())
        result = self.check(path.name)
        self.assertEqual(result.returncode, 0, result.stdout)
        path.write_text(agreement(BROKEN.encode()), encoding="utf-8")
        result = self.check(path.name)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("candidate_Operand_coalesce", result.stdout)
        self.assertIn("`Refl()` proves an equality only", result.stdout)

    def test_read_cannot_save_a_different_key_for_the_write(self):
        path = self.directory / REFERENCES.name
        good = path.read_text()
        self.assertEqual(good.count("ref.rename(key)"), 1)
        path.write_text(good.replace("ref.rename(key)", "ref.rename(SymbolKey(0))"))
        # The interface permits the substitution. The one-key proof must
        # relate the saved key to this particular Get, even across effects.
        check = self.check("locations.hthr")
        self.assertEqual(check.returncode, 0, check.stdout)
        check = self.check("reference_laws.hthr")
        self.assertNotEqual(check.returncode, 0)
        self.assertIn("fetch", check.stdout)

    def test_public_field_refusal_can_be_corrected_at_the_exact_step(self):
        rule = next(r for r in read_algorithms(SNAPSHOT) if r.name == "CreateDataPropertyOrThrow")
        original = rule.steps[1]
        bug = original.replace("TypeError", "RangeError")
        changed = change_step(rule, 2, bug)
        self.assertIn("ops.error(RangeError)", generate(read_algorithms(changed))[INSTANCES])
        path = self.directory / "review.hthr"
        path.write_text(agreement(changed.encode()), encoding="utf-8")
        result = self.check(path.name)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("candidate_Ordinary_create_or_throw", result.stdout)
        fix = Correction(rule.clause, "", bug, original, "Restore the public field failure kind", path=(2,))
        path.write_text(agreement(changed.encode(), (*CORRECTIONS, fix)), encoding="utf-8")
        result = self.check(path.name)
        self.assertEqual(result.returncode, 0, result.stdout)

    def test_private_method_refusal_is_translated_and_compared_in_heather(self):
        before = "If _entry_.[[Kind]] is ~method~, throw a *TypeError*"
        self.assertEqual(SNAPSHOT.count(before), 1)
        changed = SNAPSHOT.replace(before, before.replace("TypeError", "RangeError"))
        code = generate(read_algorithms(changed))[PRIVATE_ELEMENTS]
        self.assertIn("PrivateMethod(_)) => vm.ops.error(RangeError)", code)
        path = self.directory / "review.hthr"
        path.write_text(agreement(changed.encode()), encoding="utf-8")
        result = self.check(path.name)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("candidate_Calls_private_set", result.stdout)

    def test_private_membership_branch_order_and_return_values(self):
        rules = {r.name: r for r in read_algorithms(SNAPSHOT)}
        rule = rules["#in"]
        earlier = change_step(rule, 8, rule.steps[7].replace("is ~empty~", "is not ~empty~").replace("false", "true"))
        earlier = change_step(rule, 9, "1. Return *false*.", earlier)
        path = self.directory / "review.hthr"
        path.write_text(agreement(earlier.encode()), encoding="utf-8")
        result = self.check(path.name)
        self.assertEqual(result.returncode, 0, result.stdout)
        for name, step, original, changed, function in [
                ("#in", 9, "true", "false", "PrivateIdentifier_has"),
                ("in", 5, "TypeError", "ReferenceError", "Calls_contains"),
                ("MakePrivateReference", 4, "true", "false", "PrivateIdentifier_make")]:
            with self.subTest(name=name):
                rule = rules[name]
                line = rule.steps[step - 1]
                bad = change_step(rule, step, line.replace(original, changed))
                path.write_text(agreement(bad.encode()), encoding="utf-8")
                result = self.check(path.name)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("candidate_" + function, result.stdout)

    def test_candidate_cannot_change_a_setter_argument(self):
        path = self.directory / "review.hthr"
        changed = SNAPSHOT.replace("« _V_ »", "« *undefined* »")
        path.write_text(agreement(changed.encode()), encoding="utf-8")
        result = self.check(path.name)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("candidate_Ordinary_set_with_own_descriptor", result.stdout)
        self.assertIn("`Refl()` proves an equality only", result.stdout)

    def test_group_comparison_keeps_and_checks_nested_candidates(self):
        import proxy_emit
        import proxy_model
        from proof_groups import compare_group

        rule, = (a for a in read_algorithms(SNAPSHOT) if a.name == "ProxyExoticObject.[[OwnPropertyKeys]]")
        plan = proxy_model.read(rule)
        text = proxy_emit.compare(rule, plan)
        self.assertEqual(text.count("theorem "), 6)
        self.assertIn("ProxyKeys::candidate_check(vm.ops, ext, m, link.target, offered)", text)
        self.assertIn("rw(step, ProxyKeys::compare_check)", text)
        self.assertIn("ProxyStatus::candidate_own_keys<S> = ProxyStatus::own_keys<S>", text)

        def check(source):
            path = self.directory / "group.hthr"
            path.write_text("import self::proxy_keys;\n\n" + source + "\n")
            return self.check(path.name)

        run = check(text)
        self.assertEqual(run.returncode, 0, run.stdout)
        changed = replace(plan, configurable="true")
        run = check(proxy_emit.compare(rule, changed))
        self.assertNotEqual(run.returncode, 0, run.stdout)
        self.assertIn("candidate_classify", run.stdout)
        self.assertIn("`Refl()` proves an equality only", run.stdout)

        candidate = proxy_emit.definition(plan, "candidate_")
        with self.assertRaisesRegex(ValueError, "incomplete group"):
            compare_group(rule, candidate.replace("fn ProxyStatus::candidate_", "fn ProxyStatus::"))
        with self.assertRaisesRegex(ValueError, "unknown helper"):
            compare_group(rule, candidate.replace("candidate_classify(k, desc", "candidate_missing(k, desc"))

    def test_review_checks_helpers_as_well_as_callers(self):
        path = self.directory / "review.hthr"
        for before, after, definition in [
                ('be *"default"*', 'be *"number"*', 'candidate_Hint_argument'),
                ('« *"toString"*, *"valueOf"* »', '« *"valueOf"*, *"toString"* »',
                 'candidate_Calls_ordinary_to_primitive'),
                ('*null*, return *"null"*', '*null*, return *"nil"*', 'candidate_Stringable_to_string')]:
            with self.subTest(definition=definition):
                self.assertIn(before, SNAPSHOT)
                path.write_text(agreement(SNAPSHOT.replace(before, after).encode()), encoding="utf-8")
                result = self.check(path.name)
                self.assertNotEqual(result.returncode, 0, result.stdout)
                self.assertIn(definition, result.stdout)
                self.assertIn("`Refl()` proves an equality only", result.stdout)

    def test_delete_review_rejects_inverted_permission_and_changed_errors(self):
        path = self.directory / "review.hthr"
        for before, after, definition in [
                ("_desc_.[[Configurable]] is *true*", "_desc_.[[Configurable]] is *false*",
                 "candidate_Ordinary_delete"),
                ("If _deleteStatus_ is *false*", "If _deleteStatus_ is *true*", "candidate_PropertyOps_delete"),
                ("IsSuperReference(_ref_) is *true*, throw a *ReferenceError*",
                 "IsSuperReference(_ref_) is *true*, throw a *TypeError*", "candidate_PropertyOps_delete")]:
            with self.subTest(before=before):
                self.assertEqual(SNAPSHOT.count(before), 1)
                path.write_text(agreement(SNAPSHOT.replace(before, after).encode()), encoding="utf-8")
                result = self.check(path.name)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn(definition, result.stdout)
                self.assertIn("`Refl()` proves an equality only", result.stdout)

    def test_super_review_catches_wrong_error_even_when_the_key_would_throw(self):
        path = self.directory / "review.hthr"
        before = "is ~uninitialized~, throw a *ReferenceError*"
        self.assertEqual(SNAPSHOT.count(before), 1)
        path.write_text(agreement(SNAPSHOT.replace(before, before.replace("Reference", "Type")).encode()), encoding="utf-8")
        result = self.check(path.name)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("candidate_FunctionEnvironment_get_this_binding", result.stdout)
        self.assertIn("`Refl()` proves an equality only", result.stdout)

    def test_callable_host_objects_do_not_bypass_the_web_rule(self):
        path = self.directory / "review.hthr"
        before = 'has an [[IsHTMLDDA]] internal slot, return *"undefined"*.'
        changed = SNAPSHOT.replace(before, before.replace("undefined", "function"))
        path.write_text(agreement(changed.encode()), encoding="utf-8")
        result = self.check(path.name)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("candidate_PropertyOps_type_of", result.stdout)
        self.assertIn("`Refl()` proves an equality only", result.stdout)

    def test_strict_assignment_must_notice_a_disappearing_binding(self):
        before = "If _stillExists_ is *false* and _S_ is *true*"
        after = "If _stillExists_ is *true* and _S_ is *true*"
        bad = generate(read_algorithms(SNAPSHOT.replace(before, after)))[BINDINGS]
        self.assertIn("if found && strict", bad)
        (self.directory / BINDINGS.name).write_text(bad)
        parsed = self.check(BINDINGS.name)
        self.assertEqual(parsed.returncode, 0, parsed.stdout)
        proof = self.check("binding_laws.hthr")
        self.assertNotEqual(proof.returncode, 0)
        self.assertIn("`Refl()` proves an equality only", proof.stdout)
        self.assertIn("ReferenceError", proof.stdout)

    def test_the_type_guard_must_discharge_the_generated_proof(self):
        changed = SNAPSHOT.replace("_x_ is a Number and _y_ is a Number",
                                   "_x_ is a Number and _y_ is an Object")
        self.file.write_text(translate(changed), encoding="utf-8")
        result = self.check(self.file.name)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("impossible_ft(same)", result.stdout)
        self.assertIn("same_type(Object(", result.stdout)

    def test_the_generated_equation_rejects_swapped_operands(self):
        wrong = translate(SNAPSHOT).replace("host.logical_or(left, right)", "host.logical_or(right, left)")
        self.file.write_text(wrong, encoding="utf-8")
        result = self.check(self.file.name)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("`Refl()` proves an equality only", result.stdout)
        self.assertIn("LogicalOr(a, b).operand", result.stdout)

    def test_assignment_schedule_catches_a_well_typed_wrong_guard(self):
        rule = next(a for a in read_algorithms(SNAPSHOT) if a.name == "??=")
        only_assignment = change_step(rule, 3, FIX.before)
        wrong = translate(only_assignment)
        self.file.write_text(wrong, encoding="utf-8")
        self.assertEqual(self.check(self.file.name).returncode, 0)
        result = self.check("assignment_laws.hthr")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("Coalesce.assign(host, ops, left, right)", result.stdout)
        self.assertIn("Coalesce.keeps(host, read.value)", result.stdout)
        corrected = translate(only_assignment, (*CORRECTIONS, replace(FIX, clause=rule.clause, production=rule.production)))
        self.file.write_text(corrected, encoding="utf-8")
        self.assertEqual(self.check("assignment_laws.hthr").returncode, 0)

    def test_the_generated_congruence_rejects_swapped_branches(self):
        path = self.directory / TRAVERSAL.name
        wrong = TRAVERSAL.read_text().replace("Branch(l_val, Read(yes), Read(no))", "Branch(l_val, Read(no), Read(yes))")
        path.write_text(wrong, encoding="utf-8")
        result = self.check(path.name)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("`Refl()` proves an equality only", result.stdout)
        self.assertIn("== host.conditional(condition.before, yes.before, no.before)", result.stdout)
        self.assertIn("Read(no), Read(yes)", result.stdout)

    def test_a_well_typed_bug_fails_the_proof_then_a_local_correction_repairs_it(self):
        (self.directory / "witness.hthr").write_text("""import self::algorithms;

theorem zero_kept:
    let zero := Number(JSNumber::zero(false));
    Operand::literal(zero).coalesce(Operand::throwing(Null)).run(()) = (Ok(zero), ())
{
    Refl()
}
""", encoding="utf-8")
        # The direct translation and its traversal still agree with one another.
        for path, code in generate(read_algorithms(BROKEN)).items():
            (self.directory / path.name).write_text(code, encoding="utf-8")
        result = self.check(TRAVERSAL.name)
        self.assertEqual(result.returncode, 0, result.stdout)
        result = self.check("witness.hthr")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("`Refl()` proves an equality only", result.stdout)
        model = generate(read_algorithms(BROKEN), (*CORRECTIONS, FIX))
        repaired = model[OUTPUT]
        self.assertIn(FIX.reason, repaired)
        self.assertEqual(repaired.replace(f"// Correction: {FIX.reason}\n", ""), translate(SNAPSHOT))
        self.assertEqual(model[TRAVERSAL], TRAVERSAL.read_text())
        self.file.write_text(repaired, encoding="utf-8")
        result = self.check("witness.hthr")
        self.assertEqual(result.returncode, 0, result.stdout)


if __name__ == "__main__":
    unittest.main()
