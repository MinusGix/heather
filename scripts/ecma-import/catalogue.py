"""Render a navigable release index from the checked source map."""
from collections import Counter, defaultdict

from source import DIRECTORY, ROOT
from source_map import address, arguments

PATH = DIRECTORY / "README.md"
GUIDE = ROOT / "docs/library/javascript-design.md"
HEADING = "| Leading word after a step annotation | Selected | Full file | What still needs work |"
FORMS = ("Let", "If", "Return", "Set", "Append", "Remove", "Store", "Perform", "Assert", "Else", "Suspend", "For and Repeat")


def inventory_table(page, selected, full=None):
    """Update just the count columns. An offline excerpt cannot give full-file counts."""
    if page.count(HEADING) != 1:
        raise ValueError("expected one source inventory table in the design guide")
    start, body = page.split(HEADING)
    rows, end, rest = body.partition("\n\n")
    lines = rows.splitlines()
    if not end or lines[:2] != ["", "|---|---:|---:|---|"]:
        raise ValueError("unexpected inventory table header")
    result = lines[:2]
    for expected, row in zip(FORMS, lines[2:], strict=True):
        parts = row.split(" | ", 3)
        if len(parts) != 4 or parts[0] != f"| {expected}" or not parts[3].endswith(" |"):
            raise ValueError(f"expected an inventory row for {expected}")
        for i, counts in ((1, selected), (2, full)):
            if not parts[i].replace(",", "").isdecimal():
                raise ValueError(f"expected a count for {expected}")
            if counts is not None:
                parts[i] = format(sum(counts[tag] for tag in expected.split(" and ")), ",")
        result.append(" | ".join(parts))
    return start + HEADING + "\n".join(result) + end + rest


def source_link(index, first, last):
    return f"https://github.com/tc39/ecma262/blob/{index['revision']}/spec.html#L{first}-L{last}"


def literal(name):
    # GFM treats even the pipe in a code span as a table separator.
    return "`" + name.replace("|", r"\|") + "`"


def definitions(rule):
    for loc in rule["generated"]:
        first, last = loc["start"], loc["end"] - 1
        yield f"[{loc['file']} L{first}]({loc['file']}#L{first}-L{last})"


def row(index, rule):
    steps = rule["steps"]
    last = steps[-1]["upstream"]
    for case in rule.get("table", ()):
        last = max(last, case.get("result", case)["upstream"])
    link = source_link(index, steps[0]["upstream"], last)
    source = f"[{literal(rule['name'])}]({link})"
    code = " · ".join(definitions(rule))
    calls = [c for s in steps for c in s["calls"]]
    checks = sum(a["refine"] for c in calls for a in arguments(c))
    return f"| {source} | {code} | {len(steps)} | {len(calls)} | {checks} |"


def restriction_rows(index):
    group = index["identifier_restrictions"]
    positions = group["origins"]

    def output(*names):
        return ", ".join(definitions({"generated": [group["definitions"][n] for n in names]}))

    yield "## Identifier restrictions"
    yield ""
    count = len(group["predicates"]["reserved"])
    yield f"The [{count} reserved words]({source_link(index, *positions['grammar'])}) generate {output('reserved')}."
    yield ""
    yield "| Syntactic production | Grammar guards and alternatives |"
    yield "|---|---|"
    for node, lines in positions["roles"].items():
        names = ("syntax",) if node == "Identifier" else ("yield_guard", "await_guard")
        yield f"| [{node}]({source_link(index, lines[0], lines[-1])}) | {output(*names)} |"
    yield ""
    yield "| Early error | Condition |"
    yield "|---|---|"
    checks = {"binding": ("restricted", "name_error"), "strict": ("strict_words", "identifier_error"),
              "module": ("identifier_error",), "reserved": ("identifier_error",),
              "yield_name": ("name_error",), "await_name": ("name_error",)}
    for key, lines in positions["errors"].items():
        label = key.replace("_", " ")
        yield f"| [{label}]({source_link(index, *lines)}) | {output(*checks.get(key, ('early',)))} |"
    yield ""


def character_rows(index):
    chars = index["identifier_characters"]
    yield "## Identifier characters"
    yield ""
    yield "Use the [Unicode 17.0.0 tables](identifier_unicode.hthr) for both literal characters and escapes."
    origin = index["identifiers"]["origins"]
    link = lambda key: source_link(index, origin[key][0], origin[key][-1])
    marks, = definitions({"generated": [chars["definitions"]["punctuation"]]})
    sep = index["digits"]["origins"]["grammar"]["NumericLiteralSeparator"]
    yield (f"The [backslash]({link('IdentifierStart')}), [escape delimiters]({link('UnicodeEscapeSequence')}) "
           f"and [separator]({source_link(index, sep[0], sep[-1])}) are read in {marks}.")
    yield ""
    yield "| Source | Character test | Escape error |"
    yield "|---|---|---|"
    for test in chars["predicates"]:
        node = test["node"]
        locations = chars["origins"][node]
        prop, grammar = locations["property"], locations["class"]
        cls = source_link(index, grammar[0], grammar[-1])
        ucd = source_link(index, prop[0], prop[-1])
        error = source_link(index, locations["production"], locations["error"])
        base = node.removeprefix("Identifier").lower()
        generated = [chars["definitions"][base + suffix] for suffix in ("_char", "_grammar", "_error")]
        char, literal, escaped = definitions({"generated": generated})
        yield (f"| [{node}Char]({cls}) and [{test['prop']}]({ucd}) | {char}, {literal} | "
               f"[L{locations['error']}]({error}) and {escaped} |")
    yield ""


def digit_rows(index):
    data = index["digits"]
    lines = data["origins"]

    def row(label, locations, *names):
        lo, hi = min(locations), max(locations)
        link = source_link(index, lo, hi)
        code = definitions({"generated": [data["definitions"][n] for n in names]})
        return f"| [{label}]({link}) | {', '.join(code)} |"

    yield "## Mathematical values of digits"
    yield ""
    yield "The four positional rules check both ordinary and separated digits."
    yield "These definitions come from list items outside the numbered algorithm blocks."
    yield ""
    yield "| Source | Definition |"
    yield "|---|---|"
    yield row("Digit values", lines["digits"], "digit")
    yield row("Hexadecimal alphabet", lines["grammar"]["HexDigit"], "symbol", "recognize")
    for kind, positions in lines["steps"].items():
        grammar = lines["grammar"]
        yield row(kind + " grammar", grammar[kind + "Digit"] + grammar[kind + "Digits"], "allowed", "accepts")
        yield row(kind + " positions", positions, "base", "value")
    yield row("HexEscapeSequence", [lines["HexEscapeSequence"]], "byte")
    yield row("Hex4Digits", [lines["Hex4Digits"]], "quad")
    yield ""


def string_rows(index):
    data = index["string_values"]
    lines = data["origins"]

    def row(label, span, *names):
        url = source_link(index, min(span), max(span))
        output = definitions({"generated": [data["definitions"][n] for n in names]})
        return f"| [{label}]({url}) | {', '.join(output)} |"

    yield "## String literal values"
    yield ""
    yield "These list items, table entries and early errors are outside the numbered algorithms."
    yield "The octal zero rule is in the numeric literal clause. Template coverage here is limited to the zero escape."
    yield ""
    yield "| Source | Definition |"
    yield "|---|---|"
    yield row("StringLiteral", lines["grammar"]["StringLiteral"], "delimiter", "sv")
    yield row("SingleEscapeCharacter", lines["grammar"]["SingleEscapeCharacter"], "simple_char", "scan_simple")
    yield row("OctalDigit", index["digits"]["origins"]["grammar"]["OctalDigit"], "glyph", "scan_octit")
    yield row("Strict mode", lines["error"], "early", "rejected")
    for name, line in lines["values"].items():
        refs = {"simple": ("simple", "part"), "template": ("zero",), "zero": ("zero", "part"),
                "legacy": ("octal", "part")}
        target = "value" if name.endswith(("Join", "Empty")) else "part"
        yield row("SV " + name, [line], *refs.get(name, (target,)))
    for char, span in lines["escapes"].items():
        yield row("Escape for " + literal(char if char != "\\" else "\\\\"), span, "simple_char", "simple")
    yield row("Legacy zero", [lines["zero"]], "octal")
    for label, line in zip(("two low", "two high", "three"), lines["weights"], strict=True):
        yield row("Octal positions, " + label, [line], "octal")
    for digit, line in lines["digits"].items():
        yield row("Octal head " + digit, [line], "low" if digit[1] < "4" else "high", "glyph", "octit")
    yield ""


def lexical_rows(index):
    data = index["lexical_errors"]
    yield "## Lexical declaration early errors"
    yield ""
    check, = definitions({"generated": [data["definitions"]["check"]]})
    yield f"{check} checks the entire binding list, including each optional initializer."
    yield ""
    yield "| Production | Condition | Generated predicate |"
    yield "|---|---|---|"
    tests = {"forbidden": ("LexicalDeclaration", "Bound name"),
             "duplicate": ("LexicalDeclaration", "Duplicate name"),
             "initializer": ("LexicalBinding", "Initializer and containing declaration")}
    for key, (production, label) in tests.items():
        origin = data["origins"][key]
        lhs = source_link(index, *origin["production"])
        test = source_link(index, *origin["test"])
        fns = (key, "binding") if key == "initializer" else (key,)
        code = ", ".join(definitions({"generated": [data["definitions"][n] for n in fns]}))
        yield f"| [{production}]({lhs}) | [{label}]({test}) | {code} |"
    yield ""


def scope_rows(index):
    data = index["scope_errors"]
    yield "## Declaration conflicts"
    yield ""
    yield "Each source link identifies one condition. The last column counts conditions"
    yield "in the same list outside this selection. Parameter checks above can overlap"
    yield "these lists. Block, switch and catch each take a host option."
    yield ""
    yield "| Production | Selected conditions | Heather check | Other conditions |"
    yield "|---|---|---|---:|"
    labels = {"duplicate": "duplicate names", "forbidden": "forbidden binding",
              "lexical": "lexical overlap", "variable": "var overlap"}
    for site, row in data["origins"].items():
        url = source_link(index, *row["lines"])
        name = row["production"].split(" :")[0]
        if name.endswith("Declaration"):
            name = name.removesuffix("Declaration") + " declaration or expression"
        if name in ("MethodDefinition", "AsyncArrowFunction"):
            name += " (" + site.replace("_", " ") + ")"
        checked = [f"[{labels[test]}]({source_link(index, lo, hi)})" for lo, hi, test in row["items"] if test]
        code, = definitions({"generated": [data["definitions"][site]]})
        yield f"| [{name}]({url}) | {', '.join(checked)} | {code} | {len(row['items']) - len(checked)} |"


def module_rows(index):
    data = index["module_errors"]
    yield "## Module names and attribute keys"
    yield ""
    yield "These checks share the module syntax and the declaration checks above."
    yield "Six control-flow, context and private-name conditions on ModuleBody remain outside this selection."
    yield ""
    yield "| Production | Condition | Heather check |"
    yield "|---|---|---|"
    for name, row in data["origins"].items():
        url = source_link(index, *row["lines"])
        for lo, hi, key in row["items"]:
            if key:
                code, = definitions({"generated": [data["definitions"][key]]})
                yield f"| [{name}]({url}) | [{key.replace('_', ' ')}]({source_link(index, lo, hi)}) | {code} |"


def early_rows(index):
    data = index["early_errors"]
    yield "## Parameter early errors"
    yield ""
    yield f"{next(definitions(data))} checks uniqueness and local use strict directives."
    yield "Each condition links to its own list item. The last column counts the other"
    yield "conditions at that production, including checks on names and nested expressions."
    yield ""
    yield "| Production | Checked conditions | Other conditions |"
    yield "|---|---|---:|"
    tests = {"complex": "non-simple list", "strict": "strict formals", "directive": "local directive",
             "duplicates": "duplicate bindings"}
    for site, row in data["origins"].items():
        url = source_link(index, *row["lines"])
        name = row["production"].split(" :")[0]
        if name.endswith("Declaration"):
            name = name.removesuffix("Declaration") + " declaration or expression"
        if name == "MethodDefinition" or name == "AsyncArrowFunction":
            name += " (" + site.split("(")[0] + ")"
        checked = [f"[{tests[test]}]({source_link(index, lo, hi)})" for lo, hi, test in row["items"] if test]
        yield f"| [{name}]({url}) | {', '.join(checked) or '—'} | {len(row['items']) - len(checked)} |"


def strictness_rows(index):
    data = index["strictness"]
    origins = data["origins"]
    yield "## Directives and strict mode"
    yield ""
    links = [f"[{label}]({source_link(index, *origins[section])})" for label, section in (
        ("directive prologue", "directive-prologue"), ("token spellings", "use-strict-directive"),
        ("strict mode code", "strict-mode"),
    )]
    rules = {rule["name"]: rule for rule in index["rules"]}
    mode, _ = definitions(rules["IsStrict"])
    yield f"The {mode} predicates come from the {links[0]}, {links[1]} and {links[2]} definitions."
    asi = index["semicolons"]
    links = [f"[{label}]({source_link(index, *asi['origins'][key])})" for label, key in (
        ("line terminator table", "terminators"), ("comment rules", "comments"), ("insertion rules", "insertion"),
        ("expression statement", "ExpressionStatement"),
    )]
    yield f"The {links[0]}, {links[1]} and {links[2]} govern the terminator of an {links[3]}."
    yield f"See {next(definitions(asi))} for the decision at a parser-supplied boundary."
    yield f"Both arrow forms use the generated dispatch in {next(definitions(data))}."
    yield "An arrow in the last column marks delegation to the sole child."
    yield ""
    yield "| Grammar target | Definition |"
    yield "|---|---|"
    for row in data["rows"]:
        location = source_link(index, origins[row["node"]][0], row["upstream"])
        if "delegate" in row:
            result = "→ " + literal(row["delegate"])
        else:
            rule = rules[row["rule"]]
            first, last = rule["steps"][0]["upstream"], rule["steps"][-1]["upstream"]
            result = f"[L{first}]({source_link(index, first, last)}) · " + next(definitions(rule))
        yield f"| [{literal(row['target'])}]({location}) | {result} |"


def grammar_rows(index, key, title, ops):
    parameters = index[key]
    chain = index["parameters"]["origins"]["chain"]
    default = index["parameters"]["origins"]["delegation"]
    yield "## " + title
    yield ""
    yield ("For a [chain production](" + source_link(index, chain, chain) + "), an arrow marks "
           "[implicit delegation](" + source_link(index, default, default) + ") to the sole child.")
    yield "A linked line is an explicit definition. A dash marks an operation outside this selection."
    yield "Dispatch links to the generated function on parsed nodes."
    if all("spelling" in row for row in parameters["rows"]):
        yield "Spelling links to a constructor for the source tokens and projected tree."
        if key == "entries":
            yield "A second link proves agreement with the corresponding binding or scope projection."
    yield ""
    if key == "scopes":
        top = tuple(op for op in ops if op.startswith("TopLevel"))
        yield from grammar_table(index, parameters, tuple(op for op in ops if op not in top))
        yield ""
        yield "### Top-level queries"
        yield ""
        yield "The top-level variable queries on a Statement are used only under the labelled-statement guard."
        yield ""
        yield from grammar_table(index, parameters, top)
    else:
        yield from grammar_table(index, parameters, ops)


def grammar_table(index, parameters, ops):
    source = all("spelling" in row for row in parameters["rows"])
    yield "| Grammar alternative | " + " | ".join(ops) + " | Dispatch |" + (" Spelling |" if source else "")
    yield "|" + "---|" * (len(ops) + 2 + int(source))
    rules = {rule["name"]: rule for rule in index["rules"]}
    nodes = {r["node"] for r in parameters["rows"] if r["methods"].keys() & set(ops)}
    for row in parameters["rows"]:
        node = row["node"]
        if node not in nodes and not (source and not row["generated"]):
            continue
        start = parameters["origins"][node][0]
        line = row["upstream"]
        # Avoid Markdown delimiters for the punctuation tokens.
        production = literal(row.get("lhs", node + " :") + " " + row["rhs"].replace("`", ""))
        cells = [f"[{production}]({source_link(index, start, line)})"]
        for op in ops:
            site = row["methods"].get(op)
            if not site:
                cells.append("—")
            elif "delegate" in site:
                cells.append("→ " + literal(site["delegate"]))
            else:
                rule = rules[site["rule"]]
                n = rule["steps"][0]["upstream"]
                cells.append(f"[L{n}]({source_link(index, n, rule['steps'][-1]['upstream'])})")
        cells.extend(definitions(row) if row["generated"] else ["—"])
        if source:
            cells.append(" · ".join(definitions(row["spelling"])))
        yield "| " + " | ".join(cells) + " |"


def boundary(index):
    """Which operation names lack a single body in this selection?"""
    rules = index["rules"]
    operations = {r["name"] for r in rules if not r["production"] and "receiver" not in r}
    names = Counter(c["name"] for r in rules for s in r["steps"] for c in s["calls"] if c["kind"] != "closure")
    for name in sorted(names.keys() - operations):
        sig = index["interfaces"][name]
        yield f"| {literal(name)} | {sig['kind']} | {names[name]} |"


def element_rows(index):
    for data in index["elements"]["rows"]:
        first = data["upstream"]
        link = source_link(index, first, first + data["count"] - 1)
        fn = literal(data["operation"]) if data["operation"] else "—"
        yield f"| [{literal(data['name'])}]({link}) | {literal(data['tag'])} | {data['size']} | {fn} |"


def syntax_rows(index):
    from syntax_families import FAMILIES

    for family in FAMILIES:
        yield from grammar_rows(index, family.key, family.title, family.grammar.OPS)
        if family.key == "parameters":
            yield ""
        if family.key == "constants":
            yield from lexical_rows(index)


def render(index):
    stats = index["stats"]
    groups = defaultdict(list)
    changes = []
    for rule in index["rules"]:
        groups[rule["generated"][0]["file"]].append(rule)
        for step in rule["steps"]:
            if "corrected" in step:
                link = source_link(index, step["upstream"], step["upstream"])
                title = f"{literal(rule['name'])} step {address(step['path'])}"
                changes.append(f"- [{title}]({link}) — {step['reason']}")

    lines = [
        "# JavaScript in Heather",
        "",
        "<!-- Generated by scripts/ecma-import/translate.py from the checked source map. -->",
        "",
        f"This [ECMA-262 selection](spec.html) has **{stats['rules']} algorithms** and "
        f"**{stats['steps']} steps**.",
        f"The importer checks {stats['calls']} call sites and records {stats['refinements']} input refinements.",
        "See the [design and feature list](../../docs/library/javascript-design.md) for the scope and assumptions.",
        "",
        "Try a rule from the checkout root after building Heather.",
        "",
        "```sh",
        "scripts/ecma-import/translate.py --show Map.prototype.forEach",
        "scripts/ecma-import/translate.py --uses Call",
        "target/release/heather check examples/javascript/visit_repeat.hthr",
        "```",
        "",
        "The [iterator proofs](../../docs/library/javascript-iterators.md) follow a saved call",
        "through a throw and show whose error survives when several iterators close.",
        "The [iteration example](../../docs/library/javascript-iteration.md) explains how a singleton Set",
        "can keep a loop running forever. [Comparison laws](../../docs/library/javascript-order.md)",
        "give a different starting point for proofs over all primitive values.",
        "",
        "## Corrections to the pinned text",
        "",
        *(changes or ["No corrections."]),
        "",
        "## TypedArray constructors",
        "",
        "Each name links to its row. The [generated lookups](" + index["elements"]["generated"][0]["file"] + ")",
        "use the Element Type and Element Size columns. Floating types have no integer conversion.",
        "",
        "| Constructor | Element type | Bytes | Conversion |",
        "|---|---|---:|---|",
        *element_rows(index),
        "",
        *syntax_rows(index),
        "",
        *strictness_rows(index),
        "",
        *character_rows(index),
        *restriction_rows(index),
        *digit_rows(index),
        *string_rows(index),
        *early_rows(index),
        "",
        *scope_rows(index),
        "",
        *module_rows(index),
        "",
        "## Finding a rule",
        "",
        "The first column opens the exact lines at the pinned TC39 revision.",
        "The second links to each generated block, including shared definitions.",
        "The last column counts inputs whose declared type needed narrowing, including",
        "callback arguments inside list literals. These counts measure source coverage.",
        "They do not certify the interpretation of the source or count conformance tests.",
    ]
    for file, rules in sorted(groups.items()):
        lines.extend(["", f"### {file}", "",
                      "| Rule | Generated code | Steps | Calls | Narrowed inputs |",
                      "|---|---|---:|---:|---:|"])
        lines.extend(row(index, r) for r in rules)
    lines.extend([
        "",
        "## Calls without a single selected operation body",
        "",
        "Each name below has a [checked signature](contracts.json). A method can have several",
        "implementations, and syntax operations depend on a production. A name can also",
        "denote a hand-written operation, a rule from another specification, or a parameter",
        "of the model. The table records a boundary of the release selection. For example,",
        "the caller supplies general Number formatting. [Decimal index keys](../../docs/library/javascript-arrays.md)",
        "have a checked specialization of `Number::toString`. [BigInt formatting](../../docs/library/javascript-radix.md)",
        "covers every radix with an explicit String length bound. The HTML host hook has a",
        "[separate model](../../docs/library/javascript-web.md).",
        "",
        "| Callee | Kind | Sites |",
        "|---|---|---:|",
        *boundary(index),
        "",
        "Regenerate this index and the translated code with `scripts/ecma-import/translate.py --write`.",
        "Use `--check` to detect drift and `--source-map` for evidence at individual steps.",
        "",
    ])
    return "\n".join(lines)
