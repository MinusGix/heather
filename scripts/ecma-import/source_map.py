"""A reviewable index of the ecmarkup that produced each Heather definition."""
from dataclasses import asdict
import json

import element_table
import module_schema
import element_model
import syntax_families
import digit_schema
import digit_model
import sv_schema
import sv_model
import identifier_characters
import identifier_checks
import reserved_schema
import reserved_model
import lexical_schema
import lexical_model
import strict_schema
import strict_model
import asi_schema
import asi_model
import conflict_schema
import conflict_model
import module_error_schema
import module_error_model
import syntax_forms
import module_forms
import early_schema
import iterator_schema
import statement_model
import statement_schema
import generator_model
import generator_schema
import iterator_model
from call_sites import local_marker
import early_model
from check_calls import check_rule, check_site
from source import MODULE_REQUESTS, TYPED_ARRAY, table as source_table
from contracts import catalog
from source import RECEIVERS, REVISION, SNAPSHOT, clauses, correct, locate_edits, numbered


def coordinates(file, code, generated):
    text = generated[file]
    if not code or text.count(code) != 1:
        raise ValueError(f"{file.name}: no unique generated block")
    i = text.index(code)
    first = text.count("\n", 0, i) + 1
    if (i and text[i - 1] != "\n") or not text.startswith("\n", i + len(code)):
        raise ValueError(f"{file.name}: block must occupy whole lines")
    return {"file": file.name, "start": first, "end": first + len(code.splitlines())}


def arguments(site):
    outer = ([site["receiver"]] if "receiver" in site else []) + site["arguments"]
    return [a for arg in outer for a in (arg, *arg.get("items", ()))]


def saved_uses(rule):
    if rule.clause in generator_schema.HEADERS:
        plan = generator_model.read(rule)
    elif rule.clause in statement_schema.HEADERS:
        plan = statement_model.read(rule)
    elif rule.clause in iterator_schema.HEADERS:
        plan = iterator_model.read(rule)
    else:
        return {}
    paths = [path for path, _ in numbered(rule)]
    result = {}
    for i, link in plan.unwrap.items():
        match = local_marker(rule.steps[i - 1])
        item = {"marker": match["marker"], "name": link.name, "text": match[0][:-1],
                "parameter": 0 in link.origins, "origins": [paths[j - 1] for j in link.origins if j]}
        if link.normal_from:
            item["normal_from"] = [paths[j - 1] for j in link.normal_from]
        result[i - 1] = item
    return result


def explain_saved(item):
    origins = ["the incoming parameter"] if item["parameter"] else []
    origins.extend("step " + address(path) for path in item["origins"])
    detail = f"read {item['name']} from " + " or ".join(origins)
    if "normal_from" in item:
        test, exit_step = map(address, item["normal_from"])
        detail += f" (step {test} tests for a throw, {exit_step} returns it)"
    return detail


def stats(rules):
    steps = [s for rule in rules for s in rule["steps"]]
    tests = [s["test"] for s in steps if "test" in s]
    calls = [site for s in steps for site in s["calls"]]
    narrowed = [a for site in calls for a in arguments(site) if a["refine"]]
    return {
        "rules": len(rules), "steps": len(steps), "tests": len(tests),
        "assertions": sum(t["kind"] == "assertion" for t in tests),
        "calls": len(calls), "propagate": sum(s["marker"] == "?" for s in calls),
        "normal": sum(s["marker"] == "!" for s in calls), "refinements": len(narrowed),
        "captured": sum(1 for s in calls if s.get("captured")),
        "saved": sum("unwrap" in s for s in steps),
        "suppressed": sum("no_user_code" in site for site in calls),
        "from_assertions": sum("assertions" in a for a in narrowed),
    }


def word_tests(rules):
    return json.loads(json.dumps(asdict(rules)))


def character_tests(rules):
    return [{**asdict(r), "extras": list(r.extras)} for r in rules]


def digit_formulas(info):
    return {key: list(v) for key, v in asdict(info).items()}


def lexical_calls(owner, snapshot, locations, interfaces):
    refs = {}
    for key, row in locations.items():
        text, site = lexical_schema.reference(snapshot, row["test"])
        data = check_site(owner, site, {}, interfaces)
        result = "Boolean" if key == "initializer" else "List<String>"
        if data["result"] != result or data["receiver"]["refine"] or interfaces[site.name].inputs:
            raise ValueError(f"wrong lexical early error contract for {site.name}")
        refs[key] = {**data, "text": text}
    return refs


def scope_tests(groups):
    return {g.site.name: [asdict(t) for t in g.tests] for g in groups}


def error_references(source, locations, expressions):
    """Locate calls outside the algorithm step inventory. Each occurrence
    in the source must match a reference in its own parsed condition."""
    from call_sites import calls

    lines = source.splitlines()
    for key, row in locations.items():
        for lo, hi, label in row["items"]:
            if not label:
                continue
            expected = expressions[key, label]
            seen = []
            for line in range(lo, hi + 1):
                text = lines[line - 1]
                for site in calls(text):
                    fragment = text[site.start:site.end]
                    seen.append(fragment)
                    yield site, {"group": key, "test": label, "line": line, "text": fragment,
                                 "columns": [1 + site.start, 1 + site.end]}
            if expected != seen:
                raise ValueError(f"wrong calls for {key}.{label}: {seen}")


def string_references(text, locations, origins):
    """Use the normal call reader on each named operand. Only the string
    schema parses the surrounding arithmetic and its grouping parentheses."""
    from call_sites import SYNTAX, calls

    lines = text.splitlines()

    def operands(group, line, upstream, count):
        row = lines[line - 1]
        matches = list(SYNTAX.finditer(row))
        if len(matches) != count:
            raise ValueError(f"wrong number of {group} operands")
        for match in matches:
            site, = calls(match[0])
            yield site, {"group": group, "line": line, "upstream": upstream, "text": match[0],
                         "columns": [1 + pos for pos in match.span()]}

    for key in ("DoubleJoin", "SingleJoin", "legacy", "HexEscapeSequence", "Hex4Digits", "braced"):
        yield from operands(key, locations["values"][key], origins["values"][key], 2 if key.endswith("Join") else 1)
    for i, (line, upstream) in enumerate(zip(locations["weights"], origins["weights"], strict=True)):
        yield from operands(f"octal[{i}]", line, upstream, (2, 2, 3)[i])
    lo, hi = locations["error"]
    row = {"EscapeSequence": {"items": [(lo, hi, "strict")]}}
    for site, ref in error_references(text, row, {("EscapeSequence", "strict"): ["IsStrict(this production)"]}):
        yield site, {**ref, "upstream": ref["line"] + origins["error"][0] - lo}


def string_calls(owner, snapshot, locations, origins, interfaces):
    result = {"IsStrict": "Boolean", "SV": "String", "MV": "MathematicalValue"}
    refs = []
    for site, ref in string_references(snapshot, locations, origins):
        decl = interfaces[site.interface]
        data = check_site(owner, site, {"this production": "EscapeSequence"}, interfaces)
        inputs = ("Node",) if site.name == "IsStrict" else ()
        if (data["result"] != result[site.name] or decl.inputs != inputs or decl.required != len(inputs)
                or any(a["refine"] for a in arguments(data))):
            raise ValueError(f"wrong value rule contract for {site.interface}")
        refs.append({**data, **ref})
    return refs


def scope_references(source, locations, groups):
    expressions = {}
    for group in groups:
        for test in group.tests:
            expected = [r.phrase().removeprefix("the ") for r in (test.left, test.right) if r]
            if test.exception in ("strict", "sloppy"):
                expected.append("IsStrict(this production)")
            expressions[group.site.name, test.name] = expected
    return error_references(source, locations, expressions)


def module_tests(tests):
    return {t.name: {"positive": t.positive, "words": list(t.words)} for t in tests}


def module_references(source, locations, tests):
    labels = {key: group for group, (_, _, keys) in module_error_schema.GROUPS.items() for key in keys if key}
    return error_references(source, locations, {(labels[t.name], t.name): list(t.calls) for t in tests})


def module_calls(owner, snapshot, locations, interfaces, offsets):
    refs = []
    for site, ref in module_references(snapshot, locations, owner.module_errors):
        row = locations[ref["group"]]
        context = {"_n_": "IdentifierName"} if ref["test"] == "reserved_reference" else {}
        data = check_site(owner, site, context, interfaces)
        decl = interfaces[site.name]
        inputs = ("String",) if site.name == "IsStringWellFormedUnicode" else ()
        result = {"IsStringWellFormedUnicode": "Boolean", "SV": "String", "StringValue": "String",
                  "WithClauseToAttributes": "List<ImportAttribute>", "ReferencedBindings": "List<Node>"}
        if (data["result"] != result.get(site.name, "List<String>") or decl.inputs != inputs
                or decl.required != len(inputs) or any(a["refine"] for a in arguments(data))):
            raise ValueError(f"wrong module early error contract for {site.name}")
        refs.append({**data, **ref, "upstream": ref["line"] + offsets[row["clause"]]})
    return refs


def scope_calls(owner, snapshot, locations, interfaces, offsets):
    refs = []
    for site, ref in scope_references(snapshot, locations, owner.conflicts):
        row = locations[ref["group"]]
        context = {"this production": row["production"].split()[0]}
        data = check_site(owner, site, context, interfaces)
        result = "Boolean" if site.name == "IsStrict" else "List<String>"
        if (data["result"] != result or any(a["refine"] for a in arguments(data))
                or len(interfaces[site.name].inputs) != len(site.args)):
            raise ValueError(f"wrong scope early error contract for {site.name}")
        refs.append({**data, **ref, "upstream": ref["line"] + offsets[row["clause"]]})
    return refs


def parameter_errors(rules):
    return {site.pattern: [asdict(rule) for rule in entries] for site, entries in rules}


def insertion_rules(info):
    # Keep the index identical after JSON round trips.
    return {**asdict(info), "terms": list(info.terms), "offending": list(info.offending)}


def spelling(family, alt):
    if family.key == "entries":
        form = module_forms.at(alt)
        return module_forms.fields(form), module_forms.blocks(form)
    if form := syntax_forms.at(family, alt):
        return syntax_forms.fields(form), [(syntax_forms.OUTPUT, form.emit())]
    return None, ()


def grammar_rows(family, updated, snapshot, upstream, generated):
    schema, model = family.grammar, family.model
    functions = model.functions([a for a in updated if a.clause in schema.METHOD])
    _, here = schema.source(snapshot)
    table = {"origins": upstream, "rows": []}
    for alt, sites in family.routes():
        name, position = alt.node, alt.index + 1
        form, blocks = spelling(family, alt)
        source = {}
        if form:
            locs = [coordinates(path, code, generated) for path, code in blocks]
            source = {"spelling": {**form, "generated": locs}}
        # A spelling-only production has no semantic dispatcher.
        dispatch = [] if form and not sites and name not in functions else [coordinates(model.OUTPUT, functions[name], generated)]
        table["rows"].append({
            **source,
            **({"lhs": alt.lhs} if hasattr(alt, "lhs") else {}),
            "node": name, "index": alt.index, "sub": alt.sub, "rhs": alt.rhs, "methods": sites,
            "line": here[name][position], "upstream": upstream[name][position],
            "generated": dispatch,
        })
    return table


def request_positions(body, table):
    lines = [line.strip() for line in body.splitlines()]
    for name, ty in module_schema.TABLES[table][1]:
        field = f"[[{name}]]"
        if lines.count(field) != 1:
            raise ValueError(f"{table}: expected one {field}")
        line = lines.index(field)
        if lines[line + 1:line + 4] != ["</td>", "<td>", ty]:
            raise ValueError(f"{table}: expected type {ty} for {field}")
        yield field, ty, line


def request_records(snapshot, updated, tables, generated):
    records, = {a.request_records for a in updated if a.clause in module_schema.REQUESTS}
    result = []
    for record in records:
        body = source_table(snapshot, record.table)
        line = 1 + snapshot.count("\n", 0, snapshot.index(body))
        loc = coordinates(MODULE_REQUESTS, record.block(), generated)
        fields = []
        rows = zip(request_positions(body, record.table), record.fields, strict=True)
        for i, ((source, ty, offset), (member, target)) in enumerate(rows):
            fields.append({"name": source, "type": ty, "line": line + offset, "upstream": tables[record.table] + offset,
                           "member": member, "target": target, "generated": loc["start"] + 2 + i})
        result.append({"table": record.table, "name": record.name, "fields": fields, "generated": loc})
    return result


def build(snapshot, declarations, algorithms, corrections, generated, snippets):
    """Keep the step path and line of the original even when a fix changes a column."""
    lines = snapshot.splitlines()
    interface_index = json.loads(declarations)
    origins = interface_index["origins"]
    sections = clauses(snapshot)
    if origins.keys() != sections.keys():
        raise ValueError("missing or extra clause origins")
    offsets = {key: origins[key] - (1 + snapshot.count("\n", 0, snapshot.index(body)))
               for key, body in sections.items()}
    edits = locate_edits(algorithms, corrections)
    updated = correct(algorithms, corrections)
    interfaces = catalog(declarations, algorithms)
    rules = []
    for original, rule in zip(algorithms, updated, strict=True):
        locations = [coordinates(file, code, generated) for file, code in snippets(rule, original)]
        checked = check_rule(rule, interfaces)
        saved = saved_uses(rule)
        asserts = {p for p, (test, _) in checked.items() if test and test[0] == "assertion"}
        steps = []
        for i, (path, effective) in enumerate(numbered(rule)):
            n = original.line(i)
            raw = original.steps[i]
            line = lines[n - 1]
            if not line.endswith(raw):
                raise ValueError(f"{rule.label} step {path}: wrong source location")
            # Columns are one-based Unicode code points. The column at
            # the end of a span is the first one outside it.
            start = 1 + len(line) - len(raw)
            step = {"path": path, "line": n, "upstream": n + offsets[rule.clause],
                    "columns": (start, start + len(raw)), "text": raw, "calls": []}
            if fix := edits.get((rule.key, i)):
                step.update(corrected=effective, reason=fix.reason)
            if item := saved.get(i):
                column = start + local_marker(effective).start()
                step["unwrap"] = dict(item, columns=(column, column + len(item["text"])))
            test, sites = checked[path]
            if test:
                kind, text = test
                column = start + effective.index(text)
                step["test"] = {"kind": kind, "expected": "Boolean", "text": text,
                                "columns": (column, column + len(text))}
            for site, data in sites:
                for arg in arguments(data):
                    if used := asserts.intersection(arg.get("evidence", ())):
                        arg["assertions"] = sorted(used)
                step["calls"].append(dict(data, text=effective[site.start:site.end],
                                          columns=(start + site.start, start + site.end)))
            steps.append(step)
        entry = {"name": rule.name, "clause": rule.clause, "production": rule.production,
                 "header": rule.header, "generated": locations, "steps": steps}
        if rule.clause in RECEIVERS:
            entry.update(implements=rule.header.partition(" (")[0], receiver=RECEIVERS[rule.clause])
        if original.conversion:
            table = original.conversion
            rows = []
            for ordinal, row in enumerate(table.rows, 1):
                data = {"path": (table.steps_before, ordinal), "text": row.name, "line": row.type_line,
                        "upstream": row.type_line + offsets[rule.clause]}
                if ordinal != table.row:
                    data["result"] = {"text": row.result, "line": row.result_line,
                                      "upstream": row.result_line + offsets[rule.clause]}
                    if fix := edits.get((rule.key, row.name)):
                        data["result"].update(corrected=fix.after, reason=fix.reason)
                rows.append(data)
            entry["table"] = rows
        rules.append(entry)
    body = source_table(snapshot, element_table.TABLE)
    start = 1 + snapshot.count("\n", 0, snapshot.index(body))
    origin = interface_index["tables"][element_table.TABLE]
    rows = element_table.read(body)
    elements = {"generated": [coordinates(TYPED_ARRAY, element_model.table(rows), generated)], "rows": [
        dict(asdict(row), line=start + first - 1, upstream=origin + first - 1, count=last - first + 1)
        for row, (first, last) in zip(rows, element_table.spans(body), strict=True)
    ]}
    grammars = {f.key: grammar_rows(f, updated, snapshot, interface_index[f.table], generated)
                for f in syntax_families.FAMILIES}
    decision, lines = lexical_schema.source(snapshot)
    if decision != lexical_model.shared(updated):
        raise ValueError("changed lexical early errors")
    owner, = (a for a in updated if a.lexical is not None)
    lexical = {"origins": interface_index["lexical_errors"], "local": lines, "predicates": asdict(decision),
               "calls": lexical_calls(owner, snapshot, lines, interfaces),
               "definitions": {n: coordinates(lexical_model.OUTPUT, block, generated)
                               for n, block in lexical_model.definitions(decision).items()}}
    _, lines, tests = reserved_schema.source(snapshot)
    if tests != reserved_model.shared(updated):
        raise ValueError("changed identifier restrictions")
    restrictions = {"origins": interface_index["identifier_restrictions"], "local": lines,
                    "predicates": word_tests(tests),
                    "definitions": {n: coordinates(reserved_model.OUTPUT, block, generated)
                                    for n, block in reserved_model.definitions(tests).items()}}
    _, positions, checks = identifier_characters.source(snapshot)
    if checks != identifier_checks.shared(updated):
        raise ValueError("changed identifier character rules")
    characters = {"origins": interface_index["identifier_characters"], "local": positions,
                  "predicates": character_tests(checks),
                  "definitions": {n: coordinates(identifier_checks.OUTPUT, block, generated)
                                  for n, block in identifier_checks.definitions(checks).items()}}
    _, locations, sv = sv_schema.source(snapshot)
    if sv != sv_model.shared(updated):
        raise ValueError("changed string literal values")
    owner = next(r for r in updated if r.strings)
    upstream = interface_index["string_values"]
    strings = {"origins": upstream, "local": locations, "formulas": word_tests(sv),
               "calls": string_calls(owner, snapshot, locations, upstream, interfaces),
               "definitions": {n: coordinates(path, block, generated) for path, n, block in sv_model.blocks(sv)}}
    _, digit_lines, info = digit_schema.source(snapshot)
    if info != digit_model.shared(updated):
        raise ValueError("changed mathematical values in identifier projections")
    digits = {"origins": interface_index["digits"], "local": digit_lines, "formulas": digit_formulas(info),
              "definitions": {n: coordinates(digit_model.OUTPUT, block, generated)
                              for n, block in digit_model.definitions(info).items()}}
    tests, local = conflict_schema.source(snapshot)
    owner, = (r for r in updated if r.conflicts)
    if owner.conflicts != tests:
        raise ValueError("changed scope early errors")
    scope = {"origins": interface_index["scope_errors"], "local": local, "predicates": scope_tests(tests),
             "calls": scope_calls(owner, snapshot, local, interfaces, offsets),
             "definitions": {n: coordinates(conflict_model.OUTPUT, block, generated)
                             for n, block in conflict_model.definitions(tests).items()}}
    tests, local = module_error_schema.source(snapshot)
    if owner.module_errors != tests:
        raise ValueError("changed module early errors")
    modules = {"origins": interface_index["module_errors"], "local": local, "predicates": module_tests(tests),
               "calls": module_calls(owner, snapshot, local, interfaces, offsets),
               "definitions": {n: coordinates(module_error_model.OUTPUT, block, generated)
                               for n, block in module_error_model.definitions(tests).items()}}
    entries, local = early_schema.source(snapshot)
    early = {"origins": interface_index["early_errors"], "local": local, "predicates": parameter_errors(entries),
             "generated": [coordinates(early_model.OUTPUT, early_model.decisions(entries), generated)]}
    _, local, decision = asi_schema.source(snapshot)
    semicolons = {"origins": interface_index["semicolons"], "local": local,
                  "predicates": insertion_rules(decision),
                  "generated": [coordinates(asi_model.OUTPUT, asi_model.decisions(decision), generated)]}
    _, here, mode = strict_schema.source(snapshot)
    upstream = interface_index["strictness"]
    strictness = {"origins": upstream, "local": here, "predicates": asdict(mode), "rows": [],
                  "generated": [coordinates(strict_model.OUTPUT, strict_model.dispatch(updated), generated)]}
    for node, i, site in strict_schema.routes():
        strictness["rows"].append({
            "node": node, "index": i, "line": here[node][1 + i], "upstream": upstream[node][1 + i], **site,
        })
    return {"revision": REVISION, "source": SNAPSHOT.name, "stats": stats(rules), "elements": elements,
            "module_requests": request_records(snapshot, updated, interface_index["tables"], generated),
            **grammars, "digits": digits, "string_values": strings, "identifier_characters": characters,
            "identifier_restrictions": restrictions, "lexical_errors": lexical, "scope_errors": scope,
            "module_errors": modules, "strictness": strictness, "semicolons": semicolons, "early_errors": early,
            "interfaces": {k: asdict(v) for k, v in sorted(interfaces.items())}, "rules": rules}


def verify_upstream(index, source):
    """Check source links against the complete unedited release, not the excerpt."""
    lines = source.splitlines()
    for family in syntax_families.FAMILIES:
        key, schema = family.key, family.grammar
        if key not in index:
            continue
        grammar = index[key]
        _, upstream = schema.source(source)
        if grammar["origins"] != upstream:
            raise ValueError("wrong upstream grammar locations")
        for row, (alt, methods) in zip(grammar["rows"], family.routes(), strict=True):
            if (row["upstream"] != upstream[alt.node][1 + alt.index] or row["node"] != alt.node
                    or row["index"] != alt.index or row["sub"] != alt.sub or row["rhs"] != alt.rhs
                    or row["methods"] != methods or row.get("lhs") != getattr(alt, "lhs", None)):
                raise ValueError(f"wrong upstream {key} alternative: {alt}")
            form, _ = spelling(family, alt)
            if form and {k: v for k, v in row.get("spelling", {}).items() if k != "generated"} != form:
                raise ValueError(f"wrong upstream {key} spelling: {alt}")
    if "lexical_errors" in index:
        checks, origins = lexical_schema.source(source)
        info = index["lexical_errors"]
        if info["origins"] != origins or info["predicates"] != asdict(checks):
            raise ValueError("wrong lexical early error locations or predicates")
        if info["calls"].keys() != origins.keys():
            raise ValueError("wrong number of lexical early error calls")
        for key, row in origins.items():
            call = info["calls"][key]
            text, site = lexical_schema.reference(source, row["test"])
            if call["text"] != text or call["name"] != site.name or call["receiver"]["text"] != site.base:
                raise ValueError("wrong lexical early error call or receiver")
    if "identifier_restrictions" in index:
        _, origins, rules = reserved_schema.source(source)
        info = index["identifier_restrictions"]
        if info["origins"] != origins or info["predicates"] != word_tests(rules):
            raise ValueError("wrong identifier restriction locations or predicates")
    if "identifier_characters" in index:
        _, origins, checks = identifier_characters.source(source)
        chars = index["identifier_characters"]
        if chars["origins"] != origins or chars["predicates"] != character_tests(checks):
            raise ValueError("wrong identifier character locations or predicates")
    if "string_values" in index:
        _, origins, rules = sv_schema.source(source)
        info = index["string_values"]
        if info["origins"] != origins or info["formulas"] != word_tests(rules):
            raise ValueError("wrong StringLiteral origins or value rules")
        sites = string_references(source, origins, origins)
        for (site, ref), call in zip(sites, info["calls"], strict=True):
            if (any(call[k] != v for k, v in ref.items() if k != "line") or call["name"] != site.interface
                    or call.get("receiver", {}).get("text", "") != site.base
                    or [a["text"] for a in call["arguments"]] != list(site.args)):
                raise ValueError("wrong upstream StringLiteral value call")
    if "digits" in index:
        _, upstream, info = digit_schema.source(source)
        if (index["digits"]["origins"] != upstream or index["digits"]["formulas"] != digit_formulas(info)):
            raise ValueError("wrong digit or escape value origins")
    for key, schema, predicates, references in (
        ("scope", conflict_schema, scope_tests, scope_references),
        ("module", module_error_schema, module_tests, module_references),
    ):
        if key + "_errors" not in index:
            continue
        tests, origins = schema.source(source)
        info = index[key + "_errors"]
        if info["origins"] != origins or info["predicates"] != predicates(tests):
            raise ValueError(f"wrong {key} early error locations or predicates")
        expected = references(source, origins, tests)
        for (site, ref), call in zip(expected, info["calls"], strict=True):
            ref["upstream"] = ref.pop("line")
            if (any(call[k] != v for k, v in ref.items()) or call["name"] != site.name
                    or call.get("receiver", {}).get("text", "") != site.base
                    or [a["text"] for a in call["arguments"]] != list(site.args)):
                raise ValueError(f"wrong upstream {key} early error call")
    if "early_errors" in index:
        rules, upstream = early_schema.source(source)
        if (index["early_errors"]["origins"] != upstream
                or index["early_errors"]["predicates"] != parameter_errors(rules)):
            raise ValueError("wrong upstream parameter early errors")
    if "semicolons" in index:
        _, upstream, info = asi_schema.source(source)
        if index["semicolons"]["predicates"] != insertion_rules(info):
            raise ValueError("changed upstream insertion rules")
        if index["semicolons"]["origins"] != upstream:
            raise ValueError("wrong upstream semicolon rule locations")
    if "strictness" in index:
        strictness = index["strictness"]
        _, upstream, mode = strict_schema.source(source)
        if strictness["origins"] != upstream or strictness["predicates"] != asdict(mode):
            raise ValueError("wrong upstream strictness grammar or definitions")
        for row, (node, i, site) in zip(strictness["rows"], strict_schema.routes(), strict=True):
            expected = {"node": node, "index": i, "upstream": upstream[node][1 + i], **site}
            if {k: v for k, v in row.items() if k != "line"} != expected:
                raise ValueError(f"wrong upstream strictness target for {node}")
    if "module_requests" in index:
        for table, record in zip(module_schema.TABLES, index["module_requests"], strict=True):
            if record["table"] != table:
                raise ValueError(f"wrong module request table: {table}")
            body = source_table(source, table)
            start = 1 + source.count("\n", 0, source.index(body))
            for row, (field, ty, offset) in zip(record["fields"], request_positions(body, table), strict=True):
                if (row["name"], row["type"], row["upstream"]) != (field, ty, start + offset):
                    raise ValueError(f"wrong upstream {field} in {table}")
    if "elements" in index:
        body = source_table(source, element_table.TABLE)
        start = 1 + source.count("\n", 0, source.index(body))
        for row, element, (first, last) in zip(index["elements"]["rows"], element_table.read(body),
                                               element_table.spans(body), strict=True):
            if (row["upstream"] != start + first - 1 or row["count"] != last - first + 1
                    or not asdict(element).items() <= row.items()):
                raise ValueError(f"wrong upstream TypedArray row: {row['name']}")
    for rule in index["rules"]:
        for row in rule.get("table", ()):
            for field in [row, *([row["result"]] if "result" in row else [])]:
                n = field["upstream"]
                if not 1 <= n <= len(lines) or lines[n - 1].strip() != field["text"]:
                    raise ValueError(f"{rule['name']} row {address(row['path'])}: wrong upstream line {n}")
        for step in rule["steps"]:
            n = step["upstream"]
            if not 1 <= n <= len(lines) or not lines[n - 1].endswith(step["text"]):
                raise ValueError(f"{rule['name']} step {address(step['path'])}: wrong upstream line {n}")


def address(path):
    return ".".join(map(str, path))


def uses(index, name):
    decl = index["interfaces"].get(name)
    if not decl:
        raise ValueError(f"unknown interface {name}")
    args = [arg if i < decl["required"] else f"[{arg}]" for i, arg in enumerate(decl["inputs"])]
    prefix = decl["receiver"] + "." if decl["receiver"] else ""
    kind = "completion of " if decl["completion"] and decl["result"] != "Completion" else ""
    result = [f"{prefix}{name}({', '.join(args)}) → {kind}{decl['result']}  #{decl['clause']}"]
    for rule in index["rules"]:
        for step in rule["steps"]:
            for call in step["calls"]:
                target = call.get("targets", {}).get(name)
                if call["name"] != name and not target:
                    continue
                where = f"{index['source']}:{step['line']}:{call['columns'][0]}"
                marker = call["marker"] + " " if call["marker"] else ""
                result.append(f"  {rule['name']} step {address(step['path'])}  {where}  {marker}{call['text']}")
                if "reason" in step:
                    result.append(f"    correction: {step['reason']}")
                if call.get("captured"):
                    result.append("    saved by Completion")
                    for other in rule["steps"]:
                        if "unwrap" in other and step["path"] in other["unwrap"]["origins"]:
                            item = other["unwrap"]
                            result.append(f"    {item['text']} at step {address(other['path'])}")
                if target:
                    result.append(f"    conversion column for ~{target}~")
                for arg in arguments(call):
                    if "refined" in arg:
                        evidence = ", ".join(map(address, arg["evidence"]))
                        if "assertions" in arg:
                            evidence += " (assertions " + ", ".join(map(address, arg["assertions"])) + ")"
                        result.append(f"    {arg['text']}  {arg['inferred']} → {arg['refined']} by {evidence}")
                if "normal" in call:
                    evidence = ", ".join(map(address, call["normal_from"]))
                    detail = f" by {evidence}" if evidence else ""
                    result.append(f"    !  {call['normal']}{detail}")
                if "declared_result" in call:
                    result.append(f"    declared {call['declared_result']}, checked {call['result']}  "
                                  f"{call['result_evidence']}")
                if "no_user_code" in call:
                    evidence = call.get("brand") or ", ".join(map(address, call["primitive_from"]))
                    result.append(f"    no user code  {call['no_user_code']} by {evidence}")
    for family in syntax_families.FAMILIES:
        key = family.key
        for row in index.get(key, {}).get("rows", ()):
            site = row["methods"].get(name)
            if site and "delegate" in site:
                result.append(f"  {site['target']}  {index['source']}:{row['line']}  "
                              f"implicit {name} of |{site['delegate']}|")
    for call in index.get("string_values", {}).get("calls", ()):
        if name == call["name"]:
            where = f"{index['source']}:{call['line']}:{call['columns'][0]}"
            result.append(f"  StringValues.{call['group']}  {where}  {call['text']}")
    for key, call in index.get("lexical_errors", {}).get("calls", {}).items():
        if name == call["name"]:
            first = index["lexical_errors"]["local"][key]["test"][0]
            result.append(f"  LexicalEarlyErrors.{key}  {index['source']}:{first}  {call['text']}")
    for key, prefix in (("scope_errors", "Scope"), ("module_errors", "Module")):
        for call in index.get(key, {}).get("calls", ()):
            if name == call["name"]:
                where = f"{index['source']}:{call['line']}:{call['columns'][0]}"
                result.append(f"  {prefix}EarlyErrors.{call['group']}.{call['test']}  {where}  {call['text']}")
    for row in index.get("strictness", {}).get("rows", ()):
        if row["method"] == name and "delegate" in row:
            result.append(f"  {row['target']}  {index['source']}:{row['line']}  "
                          f"implicit {name} of |{row['delegate']}|")
    if len(result) == 1:
        result.append("  No calls in the selected rules.")
    if name == "SV" and "string_values" in index:
        body = index["string_values"]["definitions"]["sv"]
        result.append(f"  Implementation for StringLiteral: {body['file']}:{body['start']}")
    for rule in index["rules"]:
        if rule.get("implements") == name:
            body = rule["generated"][0]
            result.append(f"  Implementation for {rule['receiver']}: {rule['name']}  {body['file']}:{body['start']}")
    return "\n".join(result)
