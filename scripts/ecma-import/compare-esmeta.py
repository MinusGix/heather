#!/usr/bin/env python3
"""Audit ESMeta extract -extract:log for the pinned source, before any corrections."""
import argparse
from collections import Counter, defaultdict
import dataclasses
import json
from pathlib import Path
import re
import subprocess
import sys

from probe_results import check_bundle
from textwrap import dedent

import format_tree
import predicate_tree
import receiver_tree
import block_tree
import arguments_schema
import arguments_tree
import generator_schema
import generator_tree
import statement_schema
import statement_tree
import export_tree
import iterator_schema
import iterator_tree
import arguments_method_tree
import builtin_schema
import builtin_tree
import closure_schema
import closure_tree
import promotion_tree
from source import PROMOTE
import binding_access_tree
import declarative_tree
import module_tree
import module_schema
import request_tree
import resolve_tree
import module_names_tree
import namespace_schema
import namespace_tree
import namespace_access_tree
import parse_module_tree
from source import BLOCK_INIT, DECLARATIVE_HEADERS, MODULE_HEADERS
import number_width_tree
import radix_tree
import rounding_tree
import allocation_tree
import memory_tree
import buffer_tree
import view_tree
import typed_tree
import typed_create_tree
import typed_index_tree
import descriptor_tree
import define_tree
import write_tree
import display_tree
import array_tree
import enumeration_tree
import function_tree
import syntax_families
from syntax_trees import Evidence, structured_part
import digit_schema
import sv_schema
import reserved_schema
import reserved_model
import strict_schema
import asi_schema
import strict_tree
import entries_tree
import proxy_tree
import proxy_get_tree
import list_tree
from source import LIST_FROM_ARRAY, PROXY_KEYS, PROXY_GET
from source import ARRAY_METHODS, PUBLIC_KEYS, ENUMERABLE_OPS, FUNCTION_LABELS
import batch_tree
import key_order_tree
from source import BATCH_ENTRY, KEY_HEADERS
from source import WRITE_ENTRY, LOOKUP_ENTRY
from source import DESCRIPTOR_RULES, DEFINE_RULES
import typed_key_tree
import reflect_tree
from source import REFLECT_METHODS
from source import INDEX_KEYS, TYPED_CONSTRUCTION, TYPED_ELEMENT_OPS, TYPED_VIEWS
import element_tree
import raw_tree
from source import VIEW_HEADERS, BUFFER_HEADERS, ELEMENT_HEADERS, ELEMENT_LOOKUPS, RAW_HEADERS, RAW_WRITE
from source import FORMAT, FORMAT_HEADERS
import width_tree
import arithmetic_tree
import partial_tree
import shift_tree
import bitwise_tree
import creation_tree
from assignment_tree import assignment_witness
from call_sites import calls as source_calls, compare_calls, coverage
from dependencies import Call, audit, check_header, entry_names, operation_name, plan, scan, signature
from delete_tree import delete_witness
from loose_tree import loose_steps, loose_witness
from order_tree import order_steps, order_witness
from source import COLLECTION_HEADERS, ORDER_HEADERS, ORDER_OPERATORS, INDEX_HEADERS, SIZE_HEADERS, PREDICATE_HEADERS, UNBOX_HEADERS, REALM_HEADERS, CREATION_HEADERS, CONSTRUCTOR_HEADERS, BIGINT_HEADERS, NUMBER_WIDTH_HEADERS, ROUNDING_HEADERS, WIDTH_HEADERS, ARITHMETIC_HEADERS, PARTIAL_HEADERS, SHIFT_HEADERS, BITWISE_HEADERS, BITWISE_LOOP, UNICODE_HEADERS
from unicode_tree import unicode_steps
from object_tree import object_steps
from property_tree import property_witness
from reference_tree import reference_steps
from references import ENV_LINK
from source import (ACCESS_HEADERS, ASSIGNMENT, BINDING_HEADERS, CLASS_HEADERS, CONVERSION_HEADERS, CORRECTIONS,
                    DELETE, EXT_HEADERS, MAKE_PRIVATE, MAKE_SUPER, MEMBER, NUMBER_HEADERS, OBJECT_HEADERS, PRIVATE_HEADERS, RECEIVERS,
                    REFERENCE_HEADERS, RELATIONAL, RESOLVE, REVISION, SUPER, TARGET, THIS_HEADERS, TYPEOF, parse, pinned_snapshot, read_algorithms)
from structured import require, witness
from super_tree import super_witness
from translate import WEB_HOST, generate, verify
from type_tree import TYPEOF_WEB, typeof_witness
from value_steps import value_steps


def compare(directory, roots, *, strict=False, replay=False):
    summary = (directory / "summary").read_text(encoding="utf-8")
    if not re.match(rf"^- version: {REVISION}(?:\s|$)", summary):
        raise ValueError(f"expected ESMeta logs for tc39/ecma262@{REVISION}")
    algorithms = read_algorithms(pinned_snapshot())
    verify(generate(algorithms, CORRECTIONS))
    # Syntax-directed bodies can have identical source text on distinct targets.
    syntax = {f.key: Evidence(f) for f in syntax_families.FAMILIES}
    body_targets = {}
    exports = {}
    by_steps = defaultdict(list)
    operations = {}
    entries = {}
    # The extraction decodes the mathematical less-than sign and the AND token in code.
    # Keep the escaped text for source offsets and tree reconstruction.
    def raw(a):
        return tuple(s.replace(" &lt; ", " < ").replace("`&amp;`", "`&`") for s in a.bodies()[0])

    selected = {raw(a) for a in algorithms}
    allocations = {}
    memory = {}
    formatting = None
    for file in sorted((directory / "algos-json").glob("*.json")):
        obj = json.loads(file.read_text(encoding="utf-8"))["Algorithm"]
        for family in syntax.values():
            family.add(file.stem, obj)
        strict_tree.collect(body_targets, file.stem, obj["head"], obj)
        export_tree.collect(exports, file.stem, obj)
        if roots:
            for entry in entry_names(obj["head"]):
                require(entry not in entries, f"duplicate planner entry {entry}")
                entries[entry] = obj["body"]
        name = operation_name(obj["head"])
        if name is not None:
            require(name not in operations, f"duplicate operation {name}")
            operations[name] = obj["body"]
            if name in memory_tree.PROSE:
                memory[name] = obj
            if name in allocation_tree.PROSE:
                allocations[name] = obj
            if name == "Number::toString":
                formatting = obj
        steps = tuple(dedent(obj["code"]).strip("\n").splitlines())
        if steps in selected:
            by_steps[steps].append((file.stem, obj))

    require(formatting is not None, "missing Number::toString")
    format_tree.check(formatting)
    allocation_tree.check(allocations, strict=strict)
    memory_tree.check(memory, strict=strict)
    print("Number::toString: decimal index prefix matched including two prose steps (choice and padding)")
    arities = {a.name: len(a.parameters) for a in algorithms if not a.production}
    grammar = (directory / "grammar").read_text(encoding="utf-8")
    for family in syntax.values():
        family.validate(grammar)
    digit_schema.validate(grammar)
    sv_schema.validate(grammar)
    reserved_schema.validate(grammar, reserved_model.shared(algorithms))
    strict_schema.validate(grammar)
    asi_schema.validate(grammar)
    require(body_targets.keys() == strict_schema.TARGETS, "missing directive target in ESMeta")
    require(exports.keys() == export_tree.HEADS.keys(), "missing export target in ESMeta")
    directives = []
    directive_blocks = export_blocks = 0
    values = gaps = 0
    sites = Counter()
    invocations = defaultdict(list)
    table_calls = {}
    evaluations = []
    generator_bodies = []
    properties = []
    predicates = []
    receivers = []
    local_bindings = []
    module_bindings = []
    requests = []
    resolutions = []
    namespace_methods = []
    namespaces = []
    enumerations = []
    parses = []
    accesses = []
    block_proofs = []
    arguments = []
    exotic = []
    iterators = []
    generators = []
    statements = []
    builtins = []
    creations = []
    promotions = []
    widths = []
    numbers = []
    radix = []
    rounding = []
    elements = []
    buffers = []
    views = []
    typed_views = []
    arithmetic = []
    def syntax_body(rule, name, parsed):
        require(any(n == name for n, _ in by_steps[raw(rule)]), f"{name}: different raw steps")
        structured = []
        calls = scan(parsed["body"], sites=structured)
        invocations[rule.key].append(tuple(structured))
        body = structured_part(rule, calls.prose) if rule.clause in syntax_families.BY_CLAUSE else rule
        compare_calls(body, structured)
        audit(rule, calls, arities)
        sites.update(site.marker + site.name for site in calls.named)
        sites.update(calls.other)
        return calls.prose

    for algorithm in algorithms:
        if group := syntax_families.BY_CLAUSE.get(algorithm.clause):
            syntax[group.key].compare(algorithm, syntax_body, strict)
            continue
        if op := strict_schema.METHOD.get(algorithm.clause):
            directive_blocks += 1
            for name in strict_schema.targets(op, algorithm.production):
                parsed = body_targets[name]
                prose = syntax_body(algorithm, name, parsed)
                directives.append(strict_tree.witness(algorithm, name, parsed["body"], prose))
            continue
        if algorithm.clause == statement_schema.EXPORT:
            export_blocks += 1
            for alt in export_tree.GROUPS[algorithm.production]:
                parsed = exports[alt.target]
                prose = syntax_body(algorithm, alt.target, parsed)
                evaluations.append(export_tree.witness(algorithm, alt, parsed["body"], prose))
            continue
        candidates = by_steps[raw(algorithm)]
        matches = (statement_tree.matches(algorithm, candidates, grammar) if algorithm.clause in statement_schema.SYNTAX
                   else receiver_tree.matches(algorithm, candidates))
        if len(matches) != 1:
            raise ValueError(f"{algorithm.label}: {len(matches)} matches in ESMeta")
        name, parsed = matches[0]
        try:
            structured = []
            calls = scan(parsed["body"], sites=structured)
            invocations[algorithm.key].append(tuple(structured))
            primary, *cells = algorithm.bodies()
            if algorithm.clause in ACCESS_HEADERS or algorithm.name == "InitializeBinding":
                accesses.append(binding_access_tree.witness(algorithm, parsed["body"], calls.prose))
                if calls.prose:
                    (site,) = source_calls("1. " + binding_access_tree.STRICT)
                    structured.insert(0, site.identity)
                    table_calls[name] = [Call(site.name, len(site.args), site.marker)]
                    print(f"{name}: checked IsStrict of the current production as exact prose")
            if algorithm.clause in module_schema.REQUESTS:
                requests.append(request_tree.witness(algorithm, parsed["body"], calls.prose))
                if algorithm.clause == module_schema.IMPORTED:
                    site, = source_calls("1. " + request_tree.SEARCH[0])
                    structured.append(site.identity)
                    table_calls[name] = [Call(site.name, len(site.args), site.marker)]
                    print(f"{name}: checked the search and its assertion as prose, including {site.name}")
            if algorithm.clause == BITWISE_LOOP:
                # The three calls inside the loop precede the three
                # structured calls used to compute the final sign.
                embedded = bitwise_tree.loop(algorithm, parsed["body"], calls.prose)
                structured[:0] = embedded
                print(f"{name}: checked four prose fragments including three digit calls")
            if algorithm.clause in BUFFER_HEADERS:
                extra = buffer_tree.compare(algorithm, parsed["body"], calls.prose, structured)
                if extra:
                    table_calls[name] = extra
                    print(f"{name}: checked {len(extra)} calls in unparsed buffer steps")
            compare_calls(dataclasses.replace(algorithm, steps=primary), structured)
            if cells:
                # ESMeta leaves the reference as prose. Its JSON does
                # not include calls from the referenced result cells.
                extra = [Call(s.name, len(s.args), s.marker) for cell in cells for line in cell for s in source_calls(line)]
                require(name == "ToBigInt" and extra == [Call("StringToBigInt", 1, "")],
                        "unexpected dependency in conversion table")
                table_calls[name] = extra
                print(f"{name}: StringToBigInt checked from the ecmarkup table only")
            audit(algorithm, calls, arities)
            sites.update(site.marker + site.name for site in calls.named)
            sites.update(calls.other)
            if algorithm.clause == generator_schema.BODY:
                generator_bodies.append(generator_tree.body_witness(algorithm, name, parsed, calls.prose))
            elif algorithm.clause in statement_schema.SYNTAX:
                evaluations.append(statement_tree.witness(algorithm, parsed, grammar, calls.prose))
            elif algorithm.production:
                if algorithm.clause == TYPEOF:
                    require(calls.prose == [TYPEOF_WEB], "unexpected unparsed typeof steps")
                    evaluations.append(typeof_witness(algorithm, parsed, grammar))
                    print(f"{name}: reviewed prose for Host::Web")
                    continue
                require(not calls.prose, "unparsed Evaluation steps")
                if algorithm.name in ("==", "!="):
                    evaluations.append(loose_witness(algorithm, parsed, grammar))
                    continue
                if algorithm.name in ORDER_OPERATORS:
                    evaluations.append(order_witness(algorithm, parsed, grammar))
                    continue
                reader = {ASSIGNMENT: assignment_witness, DELETE: delete_witness,
                          MEMBER: property_witness, RELATIONAL: property_witness,
                          SUPER: super_witness}.get(algorithm.clause, witness)
                evaluations.append(reader(algorithm, parsed, grammar))
            else:
                header = signature(parsed["head"], algorithm.receiver, RECEIVERS.get(algorithm.clause))
                if gap := check_header(algorithm, header, strict=strict):
                    print(f"{name}: {gap}")
                    gaps += 1
                if algorithm.clause == PROMOTE:
                    promotions.append(promotion_tree.witness(algorithm, parsed["body"], calls.prose))
                    print(f"{name}: reviewed the prototype assertion and both property definitions")
                    values += 1
                    continue
                if algorithm.clause in ACCESS_HEADERS or algorithm.name == "InitializeBinding":
                    values += 1
                    continue
                if algorithm.clause == statement_schema.BOUND:
                    require(not calls.prose, "unparsed InitializeBoundName step")
                    statements.append(export_tree.initialize(parsed["body"]))
                    values += 1
                    continue
                if algorithm.clause == statement_schema.UPDATE:
                    statements.append(statement_tree.witness(algorithm, parsed, grammar, calls.prose))
                    values += 1
                    continue
                if algorithm.clause in generator_schema.HEADERS:
                    generators.append(generator_tree.witness(algorithm, parsed["body"], calls.prose))
                    if calls.prose:
                        condition = "condition" if len(calls.prose) == 1 else "conditions"
                        print(f"{name}: checked {len(calls.prose)} context {condition} as exact prose")
                    values += 1
                    continue
                if algorithm.clause in iterator_schema.HEADERS:
                    iterators.append(iterator_tree.witness(algorithm, parsed["body"], calls.prose))
                    values += 1
                    continue
                if algorithm.clause in arguments_schema.INTERNAL:
                    exotic.append(arguments_method_tree.witness(algorithm, parsed["body"], calls.prose))
                    if calls.prose:
                        print(f"{name}: checked {len(calls.prose)} arguments method fragments as prose")
                    values += 1
                    continue
                if algorithm.clause in arguments_schema.HEADERS:
                    arguments.append(arguments_tree.witness(algorithm, parsed["body"], calls.prose))
                    if calls.prose:
                        print(f"{name}: checked the parameter assertion as prose")
                    values += 1
                    continue
                if algorithm.clause in builtin_schema.HEADERS:
                    builtins.append(builtin_tree.witness(algorithm, parsed["body"], calls.prose))
                    if calls.prose:
                        print(f"{name}: checked {len(calls.prose)} allocation steps as prose")
                    values += 1
                    continue
                if algorithm.clause in closure_schema.HEADERS:
                    make = closure_tree.active if algorithm.clause == closure_schema.ACTIVE else closure_tree.create
                    creations.append(make(algorithm, parsed["body"], calls.prose))
                    if calls.prose:
                        print(f"{name}: checked {len(calls.prose)} context search fragments against the source")
                    values += 1
                    continue
                if algorithm.clause == BLOCK_INIT:
                    block_proofs.append(block_tree.witness(algorithm, parsed["body"], calls.prose))
                    print(f"{name}: checked {len(calls.prose)} unparsed block fragments against the source")
                    values += 1
                    continue
                if algorithm.clause == module_schema.PARSE:
                    parses.append(parse_module_tree.witness(parsed["body"], calls.prose))
                    print(f"{name}: checked the search for the matching import as exact prose")
                    values += 1
                    continue
                if algorithm.clause in namespace_schema.ACCESS:
                    namespace_methods.append(namespace_access_tree.witness(algorithm, parsed["body"], calls.prose))
                    values += 1
                    continue
                if algorithm.clause in namespace_schema.HEADERS:
                    namespaces.append(namespace_tree.witness(algorithm, parsed["body"], calls.prose))
                    if calls.prose:
                        print(f"{name}: checked {len(calls.prose)} namespace creation steps as exact prose")
                    values += 1
                    continue
                if algorithm.clause in module_schema.ENUMERATORS:
                    enumerations.append(module_names_tree.witness(algorithm, parsed["body"], calls.prose))
                    if calls.prose:
                        print(f"{name}: checked {len(calls.prose)} enumeration assertions as exact prose")
                    values += 1
                    continue
                if algorithm.clause in module_schema.RESOLVERS:
                    resolutions.append(resolve_tree.witness(algorithm, parsed["body"], calls.prose))
                    if calls.prose:
                        print(f"{name}: checked {len(calls.prose)} export assertions as exact prose")
                    values += 1
                    continue
                if algorithm.clause in module_schema.REQUESTS:
                    values += 1
                    continue
                if algorithm.clause in MODULE_HEADERS:
                    module_bindings.append(module_tree.witness(algorithm, parsed["body"], calls.prose))
                    if calls.prose:
                        print(f"{name}: checked {len(calls.prose)} module fragments as exact prose")
                    values += 1
                    continue
                if algorithm.clause in DECLARATIVE_HEADERS:
                    local_bindings.append(declarative_tree.witness(algorithm, parsed["body"], calls.prose))
                    if calls.prose:
                        print(f"{name}: checked {len(calls.prose)} unparsed binding fragments against the source")
                    values += 1
                    continue
                if algorithm.clause == strict_schema.IS_STRICT:
                    properties.append(strict_tree.strict(parsed["body"], calls.prose))
                    values += 1
                    continue
                if algorithm.clause in (CREATION_HEADERS | CONSTRUCTOR_HEADERS | BIGINT_HEADERS):
                    actual = creation_tree.steps(parsed["body"], calls.prose)
                    for i, (a, b) in enumerate(zip(actual, primary, strict=True), 1):
                        require(a == b, f"step {i}: JSON produced {a!r}, expected {b!r}")
                    if calls.prose:
                        print(f"{name}: checked {len(calls.prose)} unparsed fragments against the source")
                    values += 1
                    continue
                if algorithm.clause in BITWISE_HEADERS:
                    if algorithm.clause != BITWISE_LOOP:
                        require(not calls.prose, "unparsed bitwise expression")
                        arithmetic.append(bitwise_tree.witness(algorithm, parsed["body"]))
                    values += 1
                    continue
                if algorithm.clause in PARTIAL_HEADERS | ARITHMETIC_HEADERS | SHIFT_HEADERS:
                    require(not calls.prose, "unparsed BigInt arithmetic")
                    reader = (partial_tree if algorithm.clause in PARTIAL_HEADERS else
                              shift_tree if algorithm.clause in SHIFT_HEADERS else arithmetic_tree)
                    arithmetic.append(reader.witness(algorithm, parsed["body"]))
                    values += 1
                    continue
                if algorithm.clause in FORMAT_HEADERS:
                    require(len(calls.prose) == int(algorithm.clause == FORMAT), "unexpected BigInt format prose")
                    radix.append(radix_tree.witness(algorithm, parsed["body"]))
                    values += 1
                    continue
                if algorithm.clause in REFLECT_METHODS:
                    properties.append(reflect_tree.witness(algorithm, parsed["body"], calls.prose))
                    values += 1
                    continue
                if algorithm.clause == LIST_FROM_ARRAY:
                    properties.append(list_tree.witness(parsed["body"], calls.prose))
                    values += 1
                    continue
                if algorithm.clause == PROXY_GET:
                    properties.append(proxy_get_tree.witness(parsed["body"], calls.prose))
                    values += 1
                    continue
                if algorithm.clause == PROXY_KEYS:
                    properties.append(proxy_tree.witness(parsed["body"], calls.prose))
                    values += 1
                    continue
                if algorithm.clause in FUNCTION_LABELS:
                    properties.append(function_tree.witness(algorithm, parsed["body"], calls.prose))
                    values += 1
                    continue
                if algorithm.clause in ENUMERABLE_OPS:
                    properties.append(enumeration_tree.witness(algorithm, parsed["body"], calls.prose))
                    values += 1
                    continue
                if algorithm.clause in PUBLIC_KEYS:
                    properties.append(entries_tree.witness(algorithm, parsed["body"], calls.prose))
                    values += 1
                    continue
                if algorithm.clause in ARRAY_METHODS:
                    properties.append(array_tree.witness(algorithm, parsed["body"], calls.prose))
                    values += 1
                    continue
                if algorithm.clause in KEY_HEADERS:
                    properties.append(key_order_tree.witness(algorithm, parsed["body"], calls.prose))
                    values += 1
                    continue
                if algorithm.clause in BATCH_ENTRY:
                    properties.append(batch_tree.witness(algorithm, parsed["body"], calls.prose))
                    values += 1
                    continue
                if algorithm.clause in LOOKUP_ENTRY:
                    properties.append(display_tree.witness(algorithm, parsed["body"], calls.prose))
                    values += 1
                    continue
                if algorithm.clause in WRITE_ENTRY:
                    properties.append(write_tree.witness(algorithm, parsed["body"], calls.prose))
                    values += 1
                    continue
                if algorithm.clause in DEFINE_RULES:
                    properties.append(define_tree.witness(algorithm, parsed["body"], calls.prose))
                    values += 1
                    continue
                if algorithm.clause in DESCRIPTOR_RULES:
                    properties.append(descriptor_tree.witness(algorithm, parsed["body"], calls.prose))
                    values += 1
                    continue
                if algorithm.clause in INDEX_KEYS:
                    typed_views.append(typed_key_tree.witness(algorithm, parsed["body"], calls.prose))
                    values += 1
                    continue
                if algorithm.clause in TYPED_ELEMENT_OPS:
                    typed_views.append(typed_index_tree.witness(algorithm, parsed["body"], calls.prose))
                    values += 1
                    continue
                if algorithm.clause in TYPED_CONSTRUCTION:
                    typed_views.append(typed_create_tree.witness(algorithm, parsed["body"], calls.prose))
                    values += 1
                    continue
                if algorithm.clause in TYPED_VIEWS:
                    typed_views.append(typed_tree.witness(algorithm, parsed["body"], calls.prose))
                    values += 1
                    continue
                if algorithm.clause in VIEW_HEADERS:
                    views.append(view_tree.witness(algorithm, parsed["body"], calls.prose))
                    values += 1
                    continue
                if algorithm.clause in BUFFER_HEADERS:
                    buffers.append(buffer_tree.witness(algorithm, parsed["body"]))
                    values += 1
                    continue
                if algorithm.clause in RAW_HEADERS:
                    elements.append(raw_tree.witness(algorithm, parsed["body"]))
                    if algorithm.clause == RAW_WRITE:
                        table_calls[name] = [Call(r.operation, 1, "!") for r in algorithm.elements if r.operation]
                    print(f"{name}: checked {len(calls.prose)} unparsed fragments against the byte rules")
                    values += 1
                    continue
                if algorithm.clause in ELEMENT_HEADERS:
                    lookup = algorithm.clause in ELEMENT_LOOKUPS
                    require(len(calls.prose) == int(lookup), "unexpected unparsed element step")
                    elements.append(element_tree.witness(algorithm, parsed["body"]))
                    if lookup:
                        print(f"{name}: whole step checked as prose against the table lookup")
                    values += 1
                    continue
                if algorithm.clause in ROUNDING_HEADERS:
                    rounding.append(rounding_tree.witness(algorithm, parsed["body"]))
                    print(f"{name}: checked {len(calls.prose)} unparsed fragments against the source")
                    values += 1
                    continue
                if algorithm.clause in NUMBER_WIDTH_HEADERS:
                    require(not calls.prose, "unparsed part of a Number conversion")
                    numbers.append(number_width_tree.witness(algorithm, parsed["body"]))
                    values += 1
                    continue
                if algorithm.clause in WIDTH_HEADERS:
                    require(not calls.prose, "unparsed part of an integer width conversion")
                    widths.append(width_tree.witness(algorithm, parsed["body"]))
                    values += 1
                    continue
                if algorithm.clause in UNBOX_HEADERS:
                    require(not calls.prose, "unparsed primitive receiver")
                    receivers.append(receiver_tree.witness(algorithm, parsed["body"]))
                    values += 1
                    continue
                if algorithm.clause in (UNICODE_HEADERS | INDEX_HEADERS | SIZE_HEADERS | PREDICATE_HEADERS):
                    actual = unicode_steps(algorithm.name, parsed["body"], calls.prose)
                    for i, (a, b) in enumerate(zip(actual, algorithm.steps, strict=True), 1):
                        require(a == b, f"step {i}: JSON produced {a!r}, expected {b!r}")
                    if calls.prose:
                        print(f"{name}: reviewed {len(calls.prose)} unparsed UTF-16 fragments")
                    if algorithm.clause in PREDICATE_HEADERS:
                        predicates.append(predicate_tree.witness(algorithm, parsed["body"]))
                    if algorithm.name == "CodePointAt":
                        print(f"{name}: used the narrower ECMA-262 non-negative integer type")
                    values += 1
                    continue
                if algorithm.clause in ORDER_HEADERS:
                    actual = order_steps(algorithm.name, parsed["body"], calls.prose)
                    require(actual == algorithm.steps, "different ordering steps")
                    if calls.prose:
                        print(f"{name}: checked the unparsed assertion of finiteness")
                    values += 1
                    continue
                if algorithm.name == "IsLooselyEqual":
                    require(loose_steps(parsed["body"], calls.prose, WEB_HOST) == algorithm.steps,
                            "different comparison rules before corrections")
                    print("IsLooselyEqual: checked optional host guard, both slot tests and all 12 raw ! sites")
                    values += 1
                    continue
                if (algorithm.clause in REFERENCE_HEADERS | BINDING_HEADERS | CONVERSION_HEADERS | THIS_HEADERS | CLASS_HEADERS
                        or algorithm.clause in PRIVATE_HEADERS | EXT_HEADERS | NUMBER_HEADERS | COLLECTION_HEADERS
                        or algorithm.clause in (RESOLVE, MAKE_PRIVATE, MAKE_SUPER)):
                    expected = tuple(s.removesuffix(ENV_LINK + ".") + "." if s.endswith(ENV_LINK + ".") else s
                                     for s in algorithm.steps)
                    wrappers = algorithm.name == "ToObject"
                    replace = algorithm.name in ("Set.prototype.delete", "Set.prototype.clear")
                    if algorithm.name in ("SetDataIndex", "SetDataSize", "RequireInternalSlot"):
                        print(f"{name}: used the narrower ECMA-262 type for " +
                              ("slot names" if algorithm.name == "RequireInternalSlot" else "non-negative integers"))
                    actual = reference_steps(parsed["body"], allocation=wrappers, replacement=replace)
                    require(len(actual) == len(expected), "unexpected number of operation steps")
                    if replace:
                        require(calls.prose == [s.strip()[3:] for s in expected if "Replace the element of " in s],
                                "unexpected Set replacement prose")
                        print(f"{name}: checked one unparsed element replacement")
                    elif wrappers:
                        require(calls.prose == [line[3:] for line in expected[1:-2]], "unexpected wrapper prose")
                        print(f"{name}: checked {len(calls.prose)} unparsed wrapper allocations")
                    elif algorithm.name in ("PrivateFieldAdd", "PrivateMethodOrAccessorAdd"):
                        require(calls.prose == ["the host is a web browser"], "unexpected private-element host test")
                        print(f"{name}: interpreted unparsed web browser condition")
                    else:
                        require(not calls.prose, "unexpected unparsed step")
                    for i, (a, b) in enumerate(zip(actual, expected), 1):
                        require(a == b, f"step {i}: JSON produced {a!r}, expected {b!r}")
                    values += 1
                    continue
                reader = object_steps if algorithm.clause in (OBJECT_HEADERS | REALM_HEADERS) else value_steps
                steps, reviewed = reader(algorithm.name, parsed["body"])
                # Both readers now feed the very same Heather generator. Require
                # identical branches, parameters, tests and source step numbers.
                require(steps == parse(algorithm), "different step trees from JSON and ecmarkup")
                require(len(reviewed) == len(calls.prose), "unreviewed prose")
                if reviewed:
                    print(f"{name}: reviewed prose for {', '.join(reviewed)}")
                values += 1
        except (KeyError, ValueError, TypeError) as err:
            raise ValueError(f"{name}: cannot read structured algorithm: {err}") from err

    evaluation_blocks = len(evaluations) - len(exports) + export_blocks
    syntax_blocks = evaluation_blocks + len(generator_bodies) + directive_blocks + sum(f.blocks for f in syntax.values())
    require(syntax_blocks == sum(bool(a.production) for a in algorithms)
            and len(directives) == len(body_targets)
            and syntax_blocks + values == len(algorithms),
            "expected one grammar witness per production and one step tree per operation")
    print(f"{len(algorithms)} source bodies matched. {values} operation step trees matched after normalization.")
    print(f"{values - gaps}/{values} normalized operation signatures matched. Reviewed discrepancies: {gaps}.")
    print(f"{len(evaluations)} Evaluation targets in {evaluation_blocks} blocks matched their grammar productions.")
    proofs = [proof for family in syntax.values() for proof in family.finish(strict)]
    print(f"{len(directives)} directive targets in {directive_blocks} blocks. "
          "Four structured arrow cases, one prose test and two ScriptIsStrict targets assuming strict code. "
          "See Strict::disagrees for the exact difference.")
    print(coverage(algorithms, invocations, sites.total()))
    print(f"{sites.total()} calls audited: " + ", ".join(f"{k} × {n}" for k, n in sorted(sites.items())))
    for name in roots:
        if group := syntax_families.BY_METHOD.get(name):
            print(syntax[group.key].plan(name))
        else:
            print(plan(name, operations, arities, table_calls, entries=entries))

    # Independently check the trees translated from JSON, on arbitrary operands.
    path = TARGET / "ecma/esmeta.hthr"
    path.parent.mkdir(parents=True, exist_ok=True)
    imports = "import contexts;\nimport super_access;\nimport property_access;\nimport loose;\nimport order;\n\n"
    imports += "import number_predicates;\nimport unbox;\nimport bigint_mod;\nimport bigint_arithmetic;\nimport bigint_partial;\nimport bigint_shifts;\nimport bigint_shift_floor;\nimport bigint_bitwise;\nimport number_width_laws;\nimport math_round_laws;\nimport math_float_laws;\nimport clamp_laws;\nimport radix_method;\nimport typed_array;\nimport raw_codec;\nimport array_buffer;\nimport allocation_laws;\nimport read_latest;\nimport two_observed;\nimport memory_determined;\nimport memory_restrict;\nimport view_getters;\nimport view_methods;\nimport typed_getters;\nimport typed_creation;\nimport typed_elements;\nimport typed_methods;\nimport typed_own;\nimport descriptor_kind;\nimport define_property;\nimport public_define;\nimport public_lookup;\nimport define_properties;\nimport all_descriptors;\nimport property_keys;\nimport array_operations;\nimport key_arrays;\nimport enumeration;\nimport function_properties;\nimport array_like;\nimport proxy_keys;\nimport proxy_lookup;\nimport reflect;\n\n"
    imports += "".join(f"import {f.model.OUTPUT.stem};\n" for f in syntax_families.FAMILIES)
    imports += "import promotion;\nimport builtin_creation;\nimport arguments_creation;\nimport arguments_methods;\nimport iterators;\nimport generators;\nimport generator_methods;\nimport generator_body;\nimport statements;\nimport statement_blocks;\nimport declaration_steps;\nimport binding_access;\nimport string_iterator;\nimport function_creation;\nimport block_instantiation;\nimport declarative;\nimport module_bindings;\nimport module_requests;\nimport module_resolution;\nimport module_names;\nimport module_object;\nimport module_access;\nimport module_parse;\nimport strict_assumption;\n\n"
    path.write_text(imports + "\n\n".join(properties + evaluations + proofs + directives + predicates + receivers + widths + numbers + rounding + radix + arithmetic + elements + buffers + views + typed_views + local_bindings + module_bindings + requests + resolutions + enumerations + namespaces + namespace_methods + parses + accesses + block_proofs + creations + builtins + arguments + exotic + iterators + generators + generator_bodies + statements + promotions) + "\n", encoding="utf-8")
    check_bundle(path, replay)
    print(f"{len(evaluations)} structured Evaluation bodies provably agree with the generated operators.")
    print(f"{len(properties)} property operations agree with independent projections.")
    print(f"{len(arguments)} operations agree on arguments creation and the parameter map.")
    print(f"{len(generators)} generator operations agree with independent projections.")
    print(f"Checked {len(generator_bodies)} runtime SDO target for generator bodies.")
    print(f"{len(iterators)} iterator and completion operations agree with independent projections.")
    print(f"{len(exotic)} arguments methods agree on the two receivers, descriptors and map effects.")
    print(f"{len(builtins)} operations agree on built-in creation, captured access and normal completion.")
    print(f"{len(creations)} operations agree on ordinary function creation and the active script or module.")
    print(f"{len(block_proofs)} block instantiation algorithm agrees with the tree projection.")
    print(f"{len(local_bindings)} declarative operations agree with the tree projections.")
    print(f"{len(module_bindings)} module binding operations agree with the tree projections.")
    print(f"{len(requests)} module request operations agree with the tree projections.")
    print(f"{len(resolutions)} module resolution methods agree with the tree projections.")
    print(f"{len(namespace_methods)} namespace and immutable prototype rules agree with the tree projections.")
    print(f"{len(namespaces)} namespace operations agree with the tree projections.")
    print(f"{len(enumerations)} module export enumerations agree with the tree projections.")
    print(f"{len(arithmetic)} BigInt and digit methods agree with independent expression trees.")
    print(f"{len(radix)} BigInt formatting rules checked, including one unparsed representation step.")
    print(f"{len(typed_views)} buffer and TypedArray operations agree with the tree projections.")
    print(f"{len(views)} DataView operations agree with the tree projections.")
    print(f"{len(buffers)} buffer operations agree with projections by storage kind.")
    print(f"{len(elements)} element operations agree, including two table lookups checked as prose.")
    print(f"{len(rounding)} rounding rules agree with integer, saturation or IEEE projections.")
    print(f"{len(numbers)} Number conversions agree with independent word reads.")
    print(f"{len(widths)} BigInt conversions agree with independent word reads.")
    print(f"{len(receivers)} primitive receiver operations agree with independent slot checks.")
    print(f"{len(predicates)} Number predicates agree with independent symbolic evaluation.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="ESMeta logs/extract directory")
    parser.add_argument("--strict-signatures", action="store_true", help="reject reviewed result type discrepancies")
    parser.add_argument("--plan", metavar="NAME", action="append", default=[],
                        help="trace a named operation or list direct dependencies of a selected syntax operation")
    parser.add_argument("--replay", action="store_true", help="also replay the proofs in both Rust kernels")
    try:
        args = parser.parse_args()
        compare(args.directory, args.plan, strict=args.strict_signatures, replay=args.replay)
    except (KeyError, TypeError, ValueError, OSError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
