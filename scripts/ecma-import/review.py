#!/usr/bin/env python3
"""Check a proposed spec.html against the released functions without changing the pin."""
import argparse
from dataclasses import replace
from difflib import unified_diff
import hashlib
from pathlib import Path
import re
import subprocess
import sys

from probe_results import check_bundle

import draft
import module_schema
import fixed_width
import width_notes
from structured import require
import bitwise_model
import loose
import numeric_grammar
import unicode_model
import index_model
import index_format
import element_model
import buffer_model
import view_editions
import typed_create
import typed_create_emit
import typed_index
import descriptor_model
import descriptor_editions
import define_emit
import define_model
import write_model
import write_emit
from source import WRITE_ENTRY, LOOKUP_ENTRY
import display_model
import display_emit
from source import BATCH_ENTRY, KEY_HEADERS
import key_order_emit
import key_order_model
import function_emit
import function_model
import declarative
import block_model
import arguments_methods
import arguments_model
import generator_model
import resource_declaration
import statement_model
import statement_schema
import generator_start
import string_iteration
import generator_schema
import iterator_model
import iterator_schema
import arguments_schema
import builtin_model
import builtin_schema
import closure_model
import promotion_model
from source import PROMOTE
import closure_schema
from source import BLOCK_INIT, NEW_DECLARATIVE
import syntax_families
import instantiation_grammar
import bound_grammar
import constant_grammar
import digit_model
import sv_model
import identifier_checks
import reserved_model
import lexical_model
import bound_draft
import strict_model
import asi_model
import early_model
import conflict_model
import module_error_model
import strict_schema
import enumeration_emit
import enumeration_model
import entries_emit
import entries_model
import proxy_emit
import proxy_model
import proxy_get_model
import proxy_get_emit
import list_model
import list_emit
from source import LIST_FROM_ARRAY, PROXY_KEYS, PROXY_GET
from source import FUNCTION_LABELS, SET_NAME
from source import ENUMERABLE_OPS, PUBLIC_KEYS
import array_emit
import array_model
from source import ARRAY_METHODS
import batch_emit
import batch_model
import typed_key
import typed_key_emit
import reflect_model
import reflect_emit
from source import DESCRIPTOR_RULES, DEFINE_RULES
from source import REFLECT_METHODS
import typed_index_emit
from source import INDEX_KEYS, TYPED_ELEMENT_OPS
from source import TYPED_CONSTRUCTION, TYPED_VALIDATE
import typed_emit
import typed_views
from source import TYPED_BYTES, TYPED_SIZE, TYPED_VIEWS
import view_emit
import view_model
import raw_model
from element_table import XREF
from source import BUFFER_HEADERS, GROWABLE, ELEMENT_HEADERS, RAW_HEADERS, RAW_READ, RAW_WRITE
import radix_draft
from source import FORMAT_METHOD
import memory_model
import race_model
import shared_allocation
import safe_notes
from assignment import assignment
from conversions import expand_coercible, expand_table
from source import NUMBER_WIDTH_HEADERS, ARRAY_AT, INDEX_BUILTINS, STRING_BUILTINS, ARGUMENT, VALUE_RESULT
from source import (BITWISE_LOOP, DIGIT_HEADERS, CORRECTIONS, DATE, HEADERS, PRODUCTIONS, INITIALIZE, REVISION, TARGET, TYPEOF, UPSERT, Correction, clauses, correct,
                    numbered, pinned_snapshot, read_algorithms)
from translate import VALUES, WEB_HOST, WEB_LABEL, emit, generate, verify
from type_queries import TYPE_LABEL


INSERTION = "step-to-boolean-web-compat-insertion-point"
ANNEX = "sec-IsHTMLDDA-internal-slot-to-boolean"
NOTE = (f'1. [id="{INSERTION}"] NOTE: This step is replaced in section '
        f'<emu-xref href="#{ANNEX}"></emu-xref>.')
TYPE_INSERTION = "step-typeof-web-compat-insertion-point"
TYPE_ANNEX = "sec-IsHTMLDDA-internal-slot-typeof"
TYPE_NOTE = NOTE.replace(INSERTION, TYPE_INSERTION).replace(ANNEX, TYPE_ANNEX)
LOOSE_INSERTION = "step-abstract-equality-comparison-web-compat-insertion-point"
LOOSE_ANNEX = "sec-IsHTMLDDA-internal-slot-aec"
LOOSE_NOTE = NOTE.replace(INSERTION, LOOSE_INSERTION).replace(ANNEX, LOOSE_ANNEX)
WEB_RULES = {
    "IsLooselyEqual": (LOOSE_INSERTION, LOOSE_ANNEX, LOOSE_NOTE, loose.LABEL, "IsLooselyEqual", "IsLooselyEqual"),
    "ToBoolean": (INSERTION, ANNEX, NOTE, WEB_LABEL, "ToBoolean", "ToBoolean"),
    "typeof": (TYPE_INSERTION, TYPE_ANNEX, TYPE_NOTE, TYPE_LABEL, "the `typeof` Operator",
               f'<emu-xref href="#{TYPEOF}">the evaluation semantics for `typeof`</emu-xref>'),
}
# Only the unmodified 2025 edition. A changed candidate needs its own
# review. Never treat an internal slot and a method as interchangeable.
ADDED = UPSERT | {GROWABLE: "IsGrowableSharedArrayBuffer", iterator_schema.CLOSE_ALL: "IteratorCloseAll"}
ES2025 = "525626fffc5737ad2eab8898f36e2a29189ada2d31316cc5beffeea1b4122321"
CALL_METHOD = Correction(
    TYPEOF, "UnaryExpression : `typeof` UnaryExpression",
    '1. If _val_ has a [[Call]] internal slot, return *"function"*.',
    '1. If _val_ has a [[Call]] internal method, return *"function"*.',
    "TC39 editorial correction to typeof, https://github.com/tc39/ecma262/commit/3881d95ddf96b719cd9ad9d7d606cb21f17d3f00",
)
# Only the pinned 2025 text gets these edits. In particular the obligation
# for the indirect normal call must still be proved by element_calls.hthr.
BYTE_EDITS = (
    Correction(RAW_READ, "",
               "1. Otherwise, return the Number value that corresponds to _intValue_.",
               "1. Return the Number value that corresponds to _intValue_.",
               "The immediately preceding BigInt branch returns.", (9,)),
    Correction(RAW_WRITE, "",
               "  1. Let _conversionOperation_ be the abstract operation named in the "
               f"Conversion Operation column in {XREF} for Element Type _type_.",
               "  1. Let _conversionOperation_ be the abstract operation named in the "
               f"“Conversion Operation” column of {XREF} for Element Type _type_.",
               "Same column and table reference in both editions.", (4, 2)),
    Correction(RAW_WRITE, "",
               "  1. Let _intValue_ be ℝ(_conversionOperation_(_value_)).",
               "  1. Let _intValue_ be ℝ(! _conversionOperation_(_value_)).",
               "Assert normal completion on the matching numeric kind, proved for all nine conversions.", (4, 3)),
)
WEB_SCOPE = ("The ECMAScript language syntax and semantics defined in this annex are required when the "
             "ECMAScript host is a web browser. The content of this annex is normative but optional if "
             "the ECMAScript host is not a web browser.")
EARLY_ERRORS = "sec-assignment-operators-static-semantics-early-errors"
OLD_TARGETS = "<h1>Static Semantics: AssignmentTargetType ( ): ~simple~ or ~invalid~</h1>"
OLD_SIMPLE = ("If |LeftHandSideExpression| is neither an |ObjectLiteral| nor an |ArrayLiteral|, it is a Syntax "
              "Error if the AssignmentTargetType of |LeftHandSideExpression| is not ~simple~.")


def simple_only(rule, text):
    """2025 has no web-compat target. Check the early error for this
    exact production before comparing only the common execution paths."""
    if rule.name != "=" or any("~web-compat~" in step for step in rule.steps):
        return False
    clauses = re.findall(rf'<emu-clause id="{EARLY_ERRORS}">(.*?)</emu-clause>', text, re.S)
    if len(clauses) != 1 or text.count(OLD_TARGETS) != 1 or "~web-compat~" in text:
        raise ValueError("missing evidence for the earlier simple assignment domain")
    grammar = f"<emu-grammar>{rule.production}</emu-grammar>"
    section = clauses[0]
    head, sep, following = section.partition(grammar)
    if not sep or "<emu-grammar" in head or section.count(grammar) != 1:
        raise ValueError("expected the early errors for simple assignment")
    first = " ".join(following.split("<emu-grammar", 1)[0].split())
    if len(re.findall(r"<li>\s*" + re.escape(OLD_SIMPLE) + r"\s*</li>", first)) != 1:
        raise ValueError("expected a Syntax Error for a non-simple target")
    return True


def web_replacement(rule, text):
    """The 2025 edition puts the optional web step in Annex B. Check the
    link in both directions and read its actual body under our host guard."""
    insertion, annex, note, label, title, subject = WEB_RULES[rule.name]
    target = f'replaces-step="{insertion}"'
    if note not in rule.steps and target not in text:
        return rule
    if rule.steps.count(note) != 1 or text.count(target) != 1:
        raise ValueError(f"expected exactly one {rule.name} insertion point and replacement")
    web = re.search(r'^<emu-annex id="sec-additional-ecmascript-features-for-web-browsers" '
                    r'namespace="annexB" normative>.*?^</emu-annex>$', text, re.M | re.S)
    if not web or f"<p>{WEB_SCOPE}</p>" not in web[0] or text.count(f'<emu-annex id="{annex}"') != 1:
        raise ValueError("missing normative web annex")
    pair = rule.name == "IsLooselyEqual"
    verb = "steps replace" if pair else "step replaces"
    pattern = r"1\. Perform the following steps:\s*(1\. [^\n]+)\s*(1\. [^\n]+)" if pair else r"(1\. [^\n]+)"
    match = re.search(rf'<emu-annex id="{annex}">\s*<h1>Changes to {re.escape(title)}</h1>\s*'
                      rf'<p>The following {verb} step <emu-xref href="#{insertion}"></emu-xref> '
                      rf'of {re.escape(subject)}:</p>\s*<emu-alg {target}>\s*{pattern}\s*</emu-alg>\s*</emu-annex>',
                      web[0])
    if not match:
        raise ValueError(f"unrecognized {rule.name} replacement in Annex B")
    i = rule.steps.index(note)
    expanded = (f"1. {label} If {WEB_HOST}, then", *("  " + step for step in match.groups()))
    return replace(rule, steps=rule.steps[:i] + expanded + rule.steps[i + 1:])


def compare_definition(parts, rule, definition, earlier):
    # The emitter chooses the name from our table. Rename only the
    # definition, keeping the dependencies fixed for this comparison.
    head = re.match(r"fn ([\w:]+)(<[\w, ]+>)?(?=\(| → )", definition)
    if not head:
        raise ValueError(f"{rule.label}: no definition to compare")
    name, params = head[1], head[2] or ""
    alias = "candidate_" + name.replace("::", "_")
    if name.startswith("UTF16::"):
        alias = "UTF16::" + alias
    parts.append(f"// {rule.label}\n" + definition.replace("fn " + name, "fn " + alias, 1))
    # The older ?? tests the opposite condition and swaps the branches.
    # Split on the actual read, then on nullishness. This still has to
    # prove every result and final state equal for arbitrary operands.
    if earlier:
        parts.append(f"""// Only these two shapes pass the earlier target check.
theorem {alias}_simple_agrees<S>(
    ops: PropertyOps<S>, left: LeftHand<S, Target<S, PropertyName<S>>>, right: RightHand<S>,
):
    {alias}(ops, Single(left, false), right) = {name}(ops, Single(left, false), right)
{{
    Refl()
}}

theorem {alias}_pattern_agrees<S>(
    ops: PropertyOps<S>, assign: Value → Eval<S, Unit>, right: RightHand<S>,
):
    {alias}(ops, Pattern(assign), right) = {name}(ops, Pattern(assign), right)
{{
    Refl()
}}""")
    elif rule.clause == module_schema.PARSE and name == "Module::re_export":
        if rule.module_edition == "earlier":
            parts.append(f"theorem {alias}_earlier: {alias} = Module::prior_export {{ Refl() }}")
        else:
            parts.append(f"""theorem {alias}_agrees(e: Module::LocalExport, i: Module::ImportEntry):
    {alias}(e, i) = {name}(e, i)
{{
    rw({alias}, {name});
    match i.import_name {{
        _ => Refl(),
    }}
}}""")
    elif rule.clause == module_schema.PARSE and name == "Module::new_record" and rule.module_edition == "earlier":
        parts.append(f"""theorem {alias}_earlier<B, R, H>(
    realm: R, host: H, body: B, requests: List<Module::Request>, imports: List<Module::ImportEntry>,
    exports: Module::Exports, tla: Bool,
): {alias}(realm, host, body, requests, imports, exports, tla) =
    ({name}(realm, host, body, requests, imports, exports, tla) with {{ dfs_index = Some(EmptyField) }})
{{ Refl() }}""")
    elif rule.clause == module_schema.RESOLVE and name == "Module::same_binding_name":
        parts.append(f"""theorem {alias}_agrees(a, b: Module::BindingName): {alias}(a, b) = {name}(a, b) {{
    match (a, b) {{
        _ => Refl(),
    }}
}}""")
    elif rule.name == "Number.isFinite":
        # The single finite-Number test in the draft replaces two early exits.
        parts.append(f"""theorem {alias}_agrees(value: Value): {alias}(value) = {name}(value) {{
    match value {{
        Number(n) => match n {{ FFin(_) => Refl(), Inf(_, _) => Refl(), NaN(_) => Refl() }},
        _ => Refl(),
    }}
}}""")
    elif rule.name == "??" and any(" is either " in line for line in rule.steps):
        parts.append(f"""theorem {alias}_agrees<S>(left, right: Operand<S>, s: S):
    {alias}(left, right).run(s) = {name}(left, right).run(s)
{{
    rw({alias}, {name}, Operand::bind_read, Operand::bind_read, Eval::bind, Eval::bind);
    match left.read().run(s).fst {{
        Err(_) => Refl(),
        Ok(v) => match Value.eq_bit(v, Undefined) || Value.eq_bit(v, Null) {{
            _ => Refl(),
        }},
    }}
}}""")
    else:
        parts.append(f"theorem {alias}_agrees{params}: {alias}{params} = {name}{params} {{ Refl() }}")


def pending(rules):
    # Only the edition comparison recognizes an upstreamed correction.
    # A third spelling, a moved step or a missing clause still fails in correct().
    by_key = {rule.key: dict(numbered(rule)) for rule in rules}
    return tuple(fix for fix in CORRECTIONS
                 if by_key.get((fix.clause, fix.production), {}).get(fix.path) != fix.after)


def agreement(candidate, corrections=None, *, show_links=False, restrictions=None, changes=None, full=False):
    """One obligation per definition, restricted to common inputs. Calls in both bodies refer to the released operations."""
    digest = hashlib.sha256(candidate).hexdigest()
    imports = "\n".join(f"import {f.model.OUTPUT.stem};" for f in syntax_families.FAMILIES)
    parts = [f"""// Candidate spec.html SHA-256 {digest} against tc39/ecma262@{REVISION}.
// Derived from ECMA-262. © Ecma International. See examples/javascript/LICENSE-ECMA.
import algorithms;
import ordinary;
import private_elements;
import instances;
import extensibility;
import property_access;
import bindings;
import binding_access;
import declarative;
import module_bindings;
import module_requests;
import module_resolution;
import module_partitions;
import module_names;
import module_object;
import module_access;
import block_instantiation;
import function_creation;
import builtin_creation;
import arguments_creation;
import arguments_methods;
import iterators;
import generators;
import generator_methods;
import generator_body;
import statements;
import statement_blocks;
import declaration_steps;
import string_iterator;
import promotion;
import super_access;
import conversions;
import numbers;
import number_predicates;
import unbox;
import bigint_conversions;
import bigint_width;
import number_width;
import math_round;
import typed_array;
import raw_bytes;
import array_buffer;
import view_versions;
import view_setters;
import typed_dispatch;
import typed_creation;
import typed_elements;
import typed_methods;
import typed_own;
import descriptor_kind;
import define_property;
import public_define;
import public_lookup;
import define_properties;
import all_descriptors;
import property_keys;
import array_operations;
import key_arrays;
import enumeration;
import function_initial;
{imports}
import directives;
import array_like;
import proxy_keys;
import proxy_lookup;
import reflect;
import bigint_text;
import bigint_arithmetic;
import bigint_partial;
import bigint_shifts;
import bigint_bitwise;
import constructors;
import creation;
import realms;
import order;
import keyed;
import visits;
import well_formed;
import string_access;
import lengths;
import loose;
import references;"""]
    text = candidate.decode("utf-8")
    numeric_grammar.compare_candidate(text, full=full)
    index_format.compare_candidate(text, full=full)
    if race_model.review(text, full=full):
        parts.append("// Race predicates match the published rules.\nimport race_writes;")
    if shared_allocation.review(text, full=full):
        parts.append(f"// Shared allocation matches. Published diagnostic: {shared_allocation.PUBLISHED}. "
                     "The caller proof is for unmerged #4023.\nimport allocation_laws;")
    if status := memory_model.review(text, full=full):
        parts.append(f"// Memory rules match for plain accesses by one agent with empty host order ({status}).\n"
                     "import read_latest;\nimport two_observed;\nimport memory_determined;\nimport memory_restrict;")
    edition = safe_notes.compare_candidate(text, full=full)
    if edition:
        old = safe_notes.read(safe_notes.snapshot(safe_notes.RELEASE))
        new = safe_notes.read(safe_notes.snapshot(safe_notes.DRAFT))
        verify({safe_notes.OUTPUT: safe_notes.generate(old, new)})
        parts.append(f"// The three safe integer notes match the {edition}.\nimport note_laws;")
    headers = HEADERS
    if digest == draft.SPEC_SHA256:
        headers = {**headers, module_schema.PARSE: module_schema.DRAFT_PARSE_HEADER}
        note = ("Compare ParseModule on sequences of Unicode code points. The draft also takes a String "
                "and uses one marker for all namespace imports.")
        if restrictions is not None:
            restrictions.append(note)
        parts.append("// " + note)
    if digest == ES2025:
        parts.append("import string_trace;\nimport generator_fields::{Generator::inspect};")
        text = expand_coercible(expand_table(text))
        # The projection to the two lists is the same on shared inputs.
        headers = {k: v for k, v in HEADERS.items() if k not in ADDED}
        headers = descriptor_model.earlier_headers(headers)
        headers[module_schema.SYNTHETIC_NAMES] = module_schema.OLD_NAMES
        note = ("Synthetic GetExportedNames in ES2025 takes no arguments. Its answer agrees on that call. "
                "The newer optional visit list is returned unchanged.")
        if restrictions is not None:
            restrictions.append(note)
        parts.append("// " + note)
        headers[module_schema.SYNTHETIC] = module_schema.OLD_SYNTHETIC
        note = ("Synthetic ResolveExport in ES2025 takes only the name. Compare its answer on that input "
                "and thread the untouched visit list through the adapter.")
        if restrictions is not None:
            restrictions.append(note)
        parts.append("// " + note)
        headers[builtin_schema.CREATE] = headers[builtin_schema.CREATE].replace("optional _async_: a Boolean, ", "")
        headers["sec-requireobjectcoercible"] = "RequireObjectCoercible ( " + ARGUMENT + VALUE_RESULT
        headers[INITIALIZE] = headers[INITIALIZE].replace(" or a built-in function object", "")
        parts.extend(f"// No earlier body for {name}." for name in ADDED.values())
        note = "For InitializeInstanceElements, the earlier constructor must be an ECMAScript function object."
        if restrictions is not None:
            restrictions.append(note)
        parts.append("// " + note)
    inline = bitwise_model.inlined(text)
    if inline:
        headers = {k: v for k, v in headers.items() if k not in DIGIT_HEADERS}
        pinned = bitwise_model.SNAPSHOT.read_text(encoding="utf-8")
        verify({bitwise_model.OUTPUT: bitwise_model.generate(pinned, draft.REVISION)})
        parts.append("// Compare both dispatches using DraftBits::agreement.\nimport draft_bitwise_laws;")
    view_editions.verify()
    descriptor_editions.verify()
    headers = view_editions.headers(text, headers)
    headers = list_model.headers(text, headers)
    mapped = arguments_schema.MAPPED
    heading = clauses(text, [mapped])[mapped].partition("</h1>")[0]
    function_only = "an ECMAScript function object," in " ".join(heading.split())
    if function_only:
        headers = {**headers, mapped: headers[mapped].replace("an Object,", "an ECMAScript function object,")}
    productions = PRODUCTIONS
    clause = bound_grammar.CLAUSE
    constant = constant_grammar.CLAUSE
    sections = clauses(text, {clause: None, constant: None})
    extended = bound_draft.extension(sections[clause])
    if extended != bound_draft.extension(sections[constant], constant_grammar.OP):
        raise ValueError("inconsistent using declaration extension")
    if extended:
        # Consume the separately checked group without counting it as a
        # released algorithm. Every other source block is still required.
        productions = {**PRODUCTIONS, **{op: {**PRODUCTIONS[op], bound_draft.USING: None}
                                         for op in (clause, constant)}}
        # Five release cases now span two syntax-directed operations.
        del productions[statement_schema.LEXICAL]
    aligned = instantiation_grammar.align(text)
    rules = read_algorithms(aligned, headers=headers, productions=productions, earlier=digest == ES2025,
                            draft_namespace=digest == draft.SPEC_SHA256)
    view_plans = {r.clause: view_model.read(r, earlier=digest == ES2025).plan
                  for r in rules if r.clause in view_editions.HEADERS}
    view_editions.callers(view_plans)
    split = any(r.clause == TYPED_VALIDATE and "ValidateTypedArrayBounds(" in "\n".join(r.steps) for r in rules)
    bounds = typed_create.draft_bounds(text) if split else None
    if corrections is None:
        corrections = pending(rules)
    if digest == ES2025:
        corrections = (*corrections, CALL_METHOD, *BYTE_EDITS)
    needs_validation = any(r.clause == DATE and "ValidateStringOption" in "\n".join(r.steps) for r in rules)
    helper = None
    if needs_validation:
        # This candidate adds an operation. Read it from the candidate, too.
        # Check the independent draft pin before instantiating the upgrade theorem.
        verify({draft.OUTPUT: draft.generate(draft.SNAPSHOT.read_text(encoding="utf-8"))})
        parts.append("import draft_laws;")
        rules.extend(read_algorithms(text, headers=draft.HELPER, productions={}))
    needs_absolute = any(r.clause == draft.AT and "ToAbsoluteIndex" in "\n".join(r.steps) for r in rules)
    uses_array_helper = any(r.clause == ARRAY_AT and "ToAbsoluteIndex" in "\n".join(r.steps) for r in rules)
    if uses_array_helper and not needs_absolute:
        raise ValueError("review the new Array use of ToAbsoluteIndex independently of String")
    if needs_absolute:
        verify({draft.INDEX_OUTPUT: draft.indices(draft.INDEX_SNAPSHOT.read_text(encoding="utf-8"))})
        parts.append("import draft_size_laws;" if uses_array_helper else "import draft_index_laws;")
        rules.extend(read_algorithms(text, headers=draft.INDEX_HELPER, productions={}))
    fixed = {rule.clause for rule in rules if rule.clause in fixed_width.CALLERS
             and "ToFixedSizeInteger" in "\n".join(rule.steps)}
    if fixed:
        pinned = fixed_width.SNAPSHOT.read_text(encoding="utf-8")
        verify({fixed_width.OUTPUT: fixed_width.generate(pinned, draft.REVISION)})
        parts.append("import draft_number_laws;")
        rules.extend(read_algorithms(text, headers=fixed_width.HELPER, productions={}))
    if fixed & NUMBER_WIDTH_HEADERS.keys():
        require(set(NUMBER_WIDTH_HEADERS) <= fixed, "review partial migration of Number conversions")
        section = clauses(text, fixed_width.HELPER)[fixed_width.FIXED]
        domain = width_notes.domain(section)
        if full:
            print(f"ToFixedSizeInteger note quantifier: {domain}. The operation accepts IntegerOrInfinity.")
            if domain == "Value":
                print("Checking the domain correction in TC39 #4058 and the separate claim with explicit conversion.")
        proposal = width_notes.PROPOSAL.read_text(encoding="utf-8")
        verify({width_notes.DRAFT: width_notes.proposed(pinned, proposal, draft.REVISION)})
        parts.append("import draft_width_note;")
    else:
        verify({width_notes.RELEASE: width_notes.released(text)})
        parts.append("import number_width_notes;")
    snap = any(rule.clause == FORMAT_METHOD and "SnapToInteger" in "\n".join(rule.steps) for rule in rules)
    if snap:
        pinned = radix_draft.SNAPSHOT.read_text(encoding="utf-8")
        verify({radix_draft.OUTPUT: radix_draft.generate(pinned, draft.REVISION)})
        parts.append("import draft_radix_laws;")
        rules.extend(read_algorithms(text, headers=radix_draft.HELPER, productions={}))
    rules = correct(rules, corrections)
    if any(r.production == statement_schema.NONEMPTY and len(r.steps) == 8 for r in rules):
        parts.append("import resource_exit;")
    strict, = (r for r in rules if r.clause == strict_schema.IS_STRICT)
    parts.append("import early_rules;\nimport semicolon_rules;\nimport digit_values;\nimport string_values;\nimport identifier_checks;\nimport identifier_restrictions;\nimport lexical_rules;\nimport scope_errors;\nimport module_errors;")
    if extended:
        parts.append("import declaration_versions;")
        parts.append(bound_draft.PROOF)
        parts.append(resource_declaration.comparison(text))
        if restrictions is not None:
            restrictions.extend(resource_declaration.LIMITS)
    parts.append(digit_model.comparison(rules))
    parts.append(sv_model.comparison(rules))
    parts.append(identifier_checks.comparison(rules))
    parts.append(reserved_model.comparison(rules))
    parts.append(lexical_model.comparison(rules))
    parts.append(early_model.comparison(strict))
    parts.append(conflict_model.comparison(strict))
    parts.append(module_error_model.comparison(strict))
    parts.append(asi_model.comparison(strict))
    parts.append(strict_model.comparison(strict))
    if not strict_model.OUTPUT.read_text(encoding="utf-8").endswith("\n" + strict_model.dispatch(rules) + "\n"):
        raise ValueError("changed strictness body dispatch")
    # The lemmas compare branches on arbitrary child results. They
    # compose only if both folds pass the same results in the same order.
    for family in syntax_families.FAMILIES:
        schema, model = family.grammar, family.model
        dispatch = model.dispatch([r for r in rules if r.clause in schema.METHOD])
        if not model.OUTPUT.read_text(encoding="utf-8").endswith("\n" + dispatch + "\n"):
            raise ValueError(f"different {'/'.join(schema.OPS)} dispatch or child arguments")
    if snap:
        snap_helper = rules.pop()
    if fixed:
        width_helper = rules.pop()
    if needs_absolute:
        absolute = rules.pop()
    if needs_validation:
        helper = rules.pop()
    parts.append(element_model.compare_table(next(r.elements for r in rules if r.clause in ELEMENT_HEADERS)))
    for rule in rules:
        for fix in corrections:
            if rule.key == (fix.clause, fix.production) or (rule.clause == DATE and fix.clause == draft.VALIDATE):
                parts.append(f"// Correction: {fix.reason}\n// - {fix.before}\n// + {fix.after}")
        if rule.clause == module_schema.PARSE and digest == ES2025:
            note = ("ES2025 ParseModule keeps imported namespaces local and sets DFSIndex to ~empty~. "
                    "Both changes are checked against that edition.")
            if changes is not None:
                changes.append(note)
            parts.append("// " + note)
        if digest == ES2025 and rule.clause in DIGIT_HEADERS:
            # Every preceding true arm returns, so the remaining path
            # reaches each following test only when the earlier tests fail.
            first, *rest, last = rule.steps
            if not all(s.startswith("1. Else if ") for s in rest) or not last.startswith("1. Else, return "):
                raise ValueError(f"{rule.name}: expected the earlier digit dispatch")
            rule = replace(rule, steps=(first, *(s.replace("1. Else if ", "1. If ", 1) for s in rest),
                                        last.replace("1. Else, return ", "1. Return ", 1)))
        if digest == ES2025 and rule.name in ("Number.isFinite", "Number.isNaN"):
            # The preceding arm returns, so only the false path gets here.
            first, second, last = rule.steps
            if not re.fullmatch(r"1\. Otherwise, return \*(?:true|false)\*\.", last):
                raise ValueError(f"{rule.name}: expected the earlier default return")
            rule = replace(rule, steps=(first, second, last.replace("Otherwise, return", "Return")))
        if digest == ES2025 and rule.name == "RequireObjectCoercible":
            parts.append(unicode_model.previous_coercion(rule))
            if restrictions is not None:
                restrictions.append("RequireObjectCoercible agrees after passing the original argument to the continuation.")
            continue
        if rule.clause == FORMAT_METHOD and snap:
            parts.append(radix_draft.comparison(snap_helper, rule))
            continue
        if rule.clause in fixed:
            continue
        if uses_array_helper and rule.clause in draft.SIZES:
            # Check this chain as a unit after defining the new index helper.
            continue
        if rule.clause == draft.AT and needs_absolute:
            parts.append(draft.compare_index(absolute, rule))
            continue
        if digest == ES2025 and rule.clause in INDEX_BUILTINS:
            parts.append(index_model.previous_method(rule))
            definition = index_model.access(rule, previous=True).emit()
            for piece in re.split(r"\n\n(?=fn )", definition):
                compare_definition(parts, rule, piece, False)
            continue
        if digest == ES2025 and rule.clause in STRING_BUILTINS:
            # Verify the older, value-returning prefix, then compare the rest
            # of the method at the same argument using coercible_2025_agrees.
            value = unicode_model.Reader(rule).bind("? RequireObjectCoercible(*this* value)")
            parts.append(unicode_model.previous_method(rule))
            rule = replace(rule, steps=(f"1. Let {value} be the *this* value.",
                                        f"1. Perform ? RequireObjectCoercible({value}).", *rule.steps[1:]))
        if rule.name in WEB_RULES:
            resolved = web_replacement(rule, text)
            if show_links and resolved != rule:
                insertion, annex, note, *_ = WEB_RULES[rule.name]
                print(f"#{annex} replaces #{insertion} under the optional web rule")
                print(resolved.steps[rule.steps.index(note) + 1])
            rule = resolved
        if rule.clause == PROMOTE:
            parts.append(promotion_model.compare(rule))
            continue
        if rule.clause == generator_schema.START and digest == ES2025:
            parts.append(generator_start.compare(rule, earlier=True))
            continue
        if rule.clause == generator_schema.STRING and digest == ES2025:
            parts.append(string_iteration.compare(rule, earlier=True))
            if restrictions is not None:
                restrictions.append("String iteration agrees on coercion and capture, then per offset at the same "
                                    "activation and heap. On strings, all observed results agree through completion.")
            continue
        if rule.production == statement_schema.NONEMPTY and len(rule.steps) == 8:
            parts.append(statement_model.compare_resources(rule))
            if restrictions is not None:
                restrictions.append("Nonempty blocks agree on shared declarations when the body leaves its "
                                    "disposable resource stack empty at exit.")
            continue
        if rule.clause in statement_schema.HEADERS:
            parts.append(statement_model.compare(rule, earlier=digest == ES2025))
            continue
        if rule.clause in generator_schema.HEADERS:
            parts.append(generator_model.compare(rule, text))
            continue
        if rule.clause in iterator_schema.HEADERS:
            parts.append(iterator_model.compare(rule))
            continue
        if rule.clause in arguments_schema.INTERNAL:
            parts.append(arguments_methods.compare(rule, earlier=digest == ES2025))
            continue
        if rule.clause in arguments_schema.HEADERS:
            parts.append(arguments_model.compare(rule))
            if rule.clause == mapped and function_only and restrictions is not None:
                restrictions.append("CreateMappedArgumentsObject agrees for an ECMAScript function object as callee.")
            continue
        if rule.clause in builtin_schema.HEADERS:
            parts.append(builtin_model.compare(rule, earlier=digest == ES2025))
            if digest == ES2025 and restrictions is not None:
                if rule.clause == builtin_schema.CREATE:
                    restrictions.append("CreateBuiltinFunction agrees after dropping the new Async slot.")
                elif rule.clause == builtin_schema.GET:
                    restrictions.append("MakeArgGetter agrees for an initialized declarative binding.")
                elif rule.clause == builtin_schema.SET:
                    restrictions.append("MakeArgSetter agrees after wrapping the earlier success in NormalCompletion.")
            continue
        if rule.clause in closure_schema.HEADERS:
            parts.append(closure_model.compare(rule, earlier=digest == ES2025))
            if rule.layout and rule.layout.optional_home:
                parts.append("// HomeObject includes undefined in the candidate. Both creation bodies store undefined.")
            continue
        if rule.clause == BLOCK_INIT:
            renamed = aligned != text
            parts.append(block_model.compare(rule, text, old=digest == ES2025, draft=renamed))
            if renamed and restrictions is not None:
                restrictions.append("BlockDeclarationInstantiation agrees on the shared declarations for the same "
                                    "function creation action under its new name InstantiateFunctionDeclaration.")
            continue
        if rule.clause == NEW_DECLARATIVE and len(rule.steps) == 4:
            parts.append(declarative.compare_stack(rule))
            if restrictions is not None:
                restrictions.append("NewDeclarativeEnvironment agrees on the common record and additionally "
                                    "initializes [[DisposableResourceStack]] to an empty List.")
            continue
        if rule.clause == DATE and helper:
            parts.append(draft.comparison(helper, rule))
            continue
        if rule.clause in REFLECT_METHODS:
            parts.append(reflect_emit.compare(rule, reflect_model.read(rule)))
            continue
        if rule.clause == LIST_FROM_ARRAY:
            parts.append(list_emit.compare(rule, list_model.read(rule).plan))
            continue
        if rule.clause == PROXY_GET:
            parts.append(proxy_get_emit.compare(rule, proxy_get_model.read(rule)))
            continue
        if rule.clause == PROXY_KEYS:
            parts.append(proxy_emit.compare(rule, proxy_model.read(rule)))
            continue
        if rule.clause in FUNCTION_LABELS:
            plan = function_model.read(rule, earlier=digest == ES2025, candidate=True).plan
            if rule.clause == SET_NAME and plan.draft:
                note = ("SetFunctionName agrees for a matching choice per call and an overwriting or absent "
                        "InitialName slot. The draft default uses the prefix.")
                if restrictions is not None:
                    restrictions.append(note)
                parts.append("// " + note)
            parts.append(function_emit.compare(rule, plan))
            continue
        if rule.clause in ENUMERABLE_OPS:
            parts.append(enumeration_emit.compare(rule, enumeration_model.read(rule).plan))
            continue
        if rule.clause in PUBLIC_KEYS:
            parts.append(entries_emit.compare(rule, entries_model.read(rule).plan))
            continue
        if rule.clause in ARRAY_METHODS:
            parts.append(array_emit.compare(rule, array_model.read(rule, earlier=digest == ES2025).plan))
            continue
        if rule.clause in KEY_HEADERS:
            parts.append(key_order_emit.compare(rule, key_order_model.read(rule)))
            continue
        if rule.clause in BATCH_ENTRY:
            parts.append(batch_emit.compare(rule, batch_model.read(rule).plan))
            continue
        if rule.clause in LOOKUP_ENTRY:
            parts.append(display_emit.compare(rule, display_model.read(rule).plan))
            continue
        if rule.clause in WRITE_ENTRY:
            parts.append(write_emit.compare(rule, write_model.read(rule).plan))
            continue
        if rule.clause in DEFINE_RULES:
            parts.append(define_emit.compare(rule, define_model.read(rule, earlier=digest == ES2025).plan))
            continue
        if rule.clause in DESCRIPTOR_RULES:
            plan = descriptor_model.read(rule, earlier=digest == ES2025)
            if isinstance(plan, descriptor_model.Predicate) and plan.absent and restrictions is not None:
                restrictions.append(f"{rule.name} agrees on present descriptors. The earlier signature accepts undefined.")
            parts.append(descriptor_model.compare(rule, plan))
            continue
        if rule.clause in INDEX_KEYS:
            parts.append(typed_key_emit.compare(rule, typed_key.read(rule, earlier=digest == ES2025).plan))
            continue
        if rule.clause in TYPED_ELEMENT_OPS:
            parts.append(typed_index_emit.compare(rule, typed_index.read(rule, earlier=digest == ES2025).plan))
            continue
        if rule.clause in TYPED_CONSTRUCTION:
            parts.append(typed_create_emit.compare(rule, typed_create.read(rule, bounds).plan))
            continue
        if rule.clause in TYPED_VIEWS:
            plan = typed_views.read(rule, earlier=digest == ES2025).plan
            if digest == ES2025 and rule.clause in (TYPED_BYTES, TYPED_SIZE):
                note = ("TypedArrayByteLength agrees for coherent slots and an in-bounds witness."
                        if rule.clause == TYPED_BYTES else
                        "The TypedArray byteLength getter agrees on coherent views, including out of bounds.")
                if restrictions is not None:
                    restrictions.append(note)
                parts.append("// " + note)
            parts.append(typed_emit.compare(rule, plan))
            continue
        if rule.clause in view_editions.HEADERS:
            plan = view_plans[rule.clause]
            if rule.clause == view_editions.VIEW_WRITE and plan.unused:
                note = ("SetViewValue agrees after mapping the draft's ~unused~ to undefined. "
                        "The eleven public setters agree directly.")
                parts.append("// " + note)
                if restrictions is not None:
                    restrictions.append(note)
            target = ""
            if rule.clause in view_editions.GETTERS and plan.error == "Zero":
                note = f"{rule.label} returns +0 out of bounds instead of throwing TypeError (merged #3972)."
                if changes is not None:
                    changes.append(note)
                parts.append("// Changed: " + note)
                target = "draft_"
            parts.append(view_emit.compare(rule, plan, target))
            continue
        if rule.clause in BUFFER_HEADERS:
            parts.append(buffer_model.comparison(rule, earlier=digest == ES2025))
            continue
        if rule.clause in RAW_HEADERS:
            parts.append(raw_model.comparison(rule))
            continue
        if rule.clause in ELEMENT_HEADERS:
            parts.append(element_model.comparison(rule))
            continue
        earlier = simple_only(rule, text)
        if earlier:
            if restrictions is not None:
                restrictions.append("For =, only simple targets and patterns pass the earlier syntax check.")
            definition = assignment(rule, VALUES, simple_only=True).emit()
        elif rule.clause == BITWISE_LOOP and inline:
            definition = bitwise_model.loop(rule, draft=True)
        elif rule.clause in INDEX_BUILTINS and any("Set " in s for s in rule.steps):
            # The draft overwrites the argument only after reading it.
            definition = index_model.access(rule, draft=True).emit()
        else:
            definition, _ = emit(rule)
        # A loop or a total subdomain can have a separately generated
        # helper. Check its agreement even if the outer call is unchanged.
        if rule.name == unicode_model.REPAIR:
            definition += "\n\n" + unicode_model.clean()
        for piece in re.split(r"\n\n(?=fn )", definition):
            compare_definition(parts, rule, piece, earlier)
    if fixed:
        parts.append(fixed_width.comparison(width_helper, [r for r in rules if r.clause in fixed]))
    if uses_array_helper:
        sizes = {r.clause: r for r in rules if r.clause in draft.SIZES}
        parts.append(draft.compare_sizes([sizes[clause] for clause in draft.SIZES]))
    return "\n\n".join(parts) + "\n"


def review(candidate, diff, *, replay=False):
    released = pinned_snapshot()
    rules = read_algorithms(released)
    verify(generate(rules, CORRECTIONS))
    before = clauses(released)
    # Only the exact ES2025 pin predates these additions. A
    # missing clause in another candidate is still an extraction error.
    absent = ADDED if hashlib.sha256(candidate).hexdigest() == ES2025 else {}
    for clause, name in absent.items():
        print(f"Added since the candidate edition: {name} (#{clause}).")
        del before[clause]
    text = candidate.decode("utf-8")
    inlined = DIGIT_HEADERS if bitwise_model.inlined(text) else {}
    for clause, name in inlined.items():
        print(f"Replaced by single-bit operations in BigIntBitwiseOp: {name} (#{clause}).")
        del before[clause]
    # Compare the original clauses, including their actual names. Align
    # the reviewed aliases only when generating the agreement proofs.
    aliases = instantiation_grammar.aliases(text)
    keys = {k: aliases.get(k, k) for k in before}
    sections = clauses(text, dict.fromkeys(keys.values()))
    after = {k: sections[v] for k, v in keys.items()}
    changed = [k for k in before if before[k] != after[k]]
    print(f"{len(changed)} of {len(before)} selected clauses changed, including prose.")
    for clause in changed:
        if diff:
            for line in unified_diff(before[clause].splitlines(), after[clause].splitlines(),
                                     "release/" + clause, "candidate/" + keys[clause], lineterm=""):
                print(line)
        else:
            print(f"  {clause}" + (f" → {keys[clause]}" if clause in aliases else ""))

    restrictions = []
    changes = []
    text = agreement(candidate, show_links=diff, restrictions=restrictions, changes=changes, full=True)
    print("Numeric grammar, whitespace, MV and StringNumericValue agree at the pinned Unicode tables.")
    for line in text.splitlines():
        if line.startswith(("// Correction: ", "// The three safe integer notes ", "// Race predicates ", "// Shared allocation ",
                            "// Memory rules ", "// HomeObject includes ", "// BoundNames checked ")):
            print(line[3:])
    path = TARGET / "ecma/review.hthr"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8")
    print(f"Checking {path} against the pinned model.", flush=True)
    check_bundle(path, replay)
    for restriction in restrictions:
        print(restriction)
    for change in changes:
        print(f"Changed: {change}")
    count = len(rules) - len(changes) - len(restrictions) - len(absent) - len(inlined)
    scope = f" Restricted comparisons passed for {len(restrictions)} more." if restrictions else ""
    if changes:
        edition = "ES2025" if absent else "the draft"
        scope += (f" 1 changed body matches {edition}." if len(changes) == 1
                  else f" {len(changes)} changed bodies match {edition}.")
    print(f"{count} translated bodies agree.{scope} Review the surrounding text separately.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidate", type=Path, help="local candidate spec.html")
    parser.add_argument("--diff", action="store_true", help="show full differences in the selected clauses")
    parser.add_argument("--replay", action="store_true", help="also replay the proofs in both Rust kernels")
    try:
        args = parser.parse_args()
        review(args.candidate.read_bytes(), args.diff, replay=args.replay)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
