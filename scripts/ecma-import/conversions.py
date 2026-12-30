"""Translate conversions while preserving the value used as the receiver."""
import re

from references import Reader, one_return
from source import DATE, PARAMETER, clauses, parse

WRAPPERS = {"Boolean": "Boolean", "Number": "Number", "String": "Str", "Symbol": "Symbol", "BigInt": "BigInt"}
ERROR = "throw a *TypeError* exception."


def conversion_table(text, clause, table_id):
    section = clauses(text, {clause: None})[clause]
    link = f'<emu-xref href="#{table_id}"></emu-xref>'
    tables = re.findall(rf'<emu-table id="{table_id}"[^>]*>(.*?)</emu-table>', section, re.S)
    if section.count(link) != 1 or section.count("<emu-table ") != 1 or len(tables) != 1 or "<emu-alg" in section:
        raise ValueError(f"expected one {clause} table and reference")
    table = " ".join(tables[0].split())
    head = "<table> <thead> <tr> <th> Argument Type </th> <th> Result </th> </tr> </thead> "
    if not table.startswith(head) or not table.endswith(" </table>"):
        raise ValueError("expected a table from argument types to results")
    body = table[len(head):-len(" </table>")]
    rows = {}
    if not body.startswith("<tr> ") or not body.endswith(" </tr>"):
        raise ValueError("expected conversion rows")
    for line in body[len("<tr> "):-len(" </tr>")].split(" </tr> <tr> "):
        cells = re.fullmatch(r"<td> (\w+) </td> <td> (.+) </td>", line)
        if not cells or cells[1] in rows:
            raise ValueError("expected unique conversion table rows")
        rows[cells[1]] = cells[2]
    if (rows.keys() != WRAPPERS.keys() | {"Null", "Undefined", "Object"}
            or rows["Undefined"] != rows["Null"] or rows["Null"] != "Throw a *TypeError* exception."):
        raise ValueError("expected complete conversion table with nullish errors")
    return section, rows


def expand_rows(text, section, steps):
    numbered = "\n".join("        1. " + step for step in steps)
    start = section.index("<emu-table ")
    end = section.index("</emu-table>", start) + len("</emu-table>")
    expanded = section[:start] + "<emu-alg>\n" + numbered + "\n      </emu-alg>" + section[end:]
    return text.replace(section, expanded)


def expand_table(text):
    """The 2025 ToObject table has a row for every input. Read the
    actual cells and reduce them to the same disjoint tests. Only the
    reviewed table in the edition comparison uses this normalization.
    """
    section, rows = conversion_table(text, "sec-toobject", "table-toobject-conversions")
    steps = ["If _argument_ is either *undefined* or *null*, " + ERROR]
    for ty in WRAPPERS:
        if not rows[ty].startswith("Return "):
            raise ValueError(f"expected {ty} allocation")
        steps.append(f"If _argument_ is a {ty}, return " + rows[ty].removeprefix("Return "))
    steps += ["Assert: _argument_ is an Object.", rows["Object"]]
    return expand_rows(text, section, steps)


def expand_coercible(text):
    """The 2025 operation returns the argument. Keep that result in the comparison."""
    section, rows = conversion_table(text, "sec-requireobjectcoercible", "table-requireobjectcoercible-results")
    if any(rows[t] != "Return _argument_." for t in (*WRAPPERS, "Object")):
        raise ValueError("expected each coercible value unchanged")
    return expand_rows(text, section, ["If _argument_ is either *undefined* or *null*, " + ERROR, rows["Object"]])


def to_object(rule):
    nullish, *cases, assertion, result = parse(rule.bind_parameters())
    if (nullish.text != "_argument_ is either *undefined* or *null*" or len(nullish.branch) != 1
            or nullish.branch[0].text != "Throw a *TypeError* exception" or nullish.branch[0].branch):
        raise ValueError("expected ToObject to reject null and undefined")
    arms = {}
    for step in cases:
        ty = step.text.removeprefix("_argument_ is a ")
        if step.text == ty or ty not in WRAPPERS or ty in arms:
            raise ValueError(f"step {step.number}: duplicate or unexpected wrapper type")
        desc = (f"a new {ty} object whose [[{ty}Data]] internal slot is set to _argument_. See "
                f'<emu-xref href="#sec-{ty.lower()}-objects"></emu-xref> for a description of {ty} objects')
        if one_return(step.branch) != desc:
            raise ValueError(f"step {step.number}: expected a {ty} wrapper with [[{ty}Data]]")
        arms[ty] = f"        {WRAPPERS[ty]}(x) => ops.wrapper(Wrap{ty}(x)),"
    if (arms.keys() != WRAPPERS.keys() or assertion.text != "Assert: _argument_ is an Object"
            or assertion.branch or one_return([result]) != "_argument_"):
        raise ValueError("unjustified Object assertion")
    matches = "\n".join(arms.values())
    return f"""fn PropertyOps::to_object<S>(ops: PropertyOps<S>, base: Value) → Eval<S, ℕ> {{
    match base {{
        Undefined => ops.error(TypeError),
        Null => ops.error(TypeError),
{matches}
        Object(id) => Eval::pure(id),
    }}
}}"""


def get_v(reader):
    base, key = reader.names["_V_"], reader.names["_P_"]
    obj = reader.bind(f"? ToObject({base})")
    reader.method(obj, "[[Get]]", [key, base], 0)
    return """fn PropertyOps::get_v<S>(ops: PropertyOps<S>, base: Value, key: PropertyKey) → Eval<S, Value> {
    let obj <- ops.to_object(base);
    ops.get(obj, key, base)
}"""


def checked_call(reader, method):
    """GetMethod and Call share the guard. Its positive branch supplies
    evidence of callability to the internal operation.
    """
    if method:
        head = "get_method<S>(vm: Calls<S>, base: Value, key: PropertyKey) → Eval<S, Option<ℕ>>"
        f = reader.bind(f"? GetV({reader.names['_V_']}, {reader.names['_P_']})")
        reader.expect(f"If {f} is either *undefined* or *null*, return *undefined*.")
        before = """let f <- vm.ops.get_v(base, key);
    if f == Undefined || f == Null {
        return Eval::pure(None);
    }"""
    else:
        head = "call<S>(vm: Calls<S>, f, receiver: Value, arguments: Option<List<Value>>) → Eval<S, Value>"
        args, f = reader.names["_argumentsList_"], reader.names["_F_"]
        reader.expect(f"If {args} is not present, set {args} to a new empty List.")
        before = """let args := match arguments {
        None => [],
        Some(items) => items,
    };"""
    reader.expect(f"If IsCallable({f}) is *false*, " + ERROR)
    if method:
        reader.expect(f"Return {f}.")
        action = "Eval::pure(Some(id))"
    else:
        reader.method(f, "[[Call]]", [reader.names["_V_"], args], 0)
        action = "vm.invoke(id, valid, receiver, args)"
    return f"""fn Calls::{head} {{
    {before}
    if valid: f.is_callable(vm.has_call) {{
        match f {{
            Object(id) => {action},
            _ => impossible_ft(valid),
        }}
    }} else {{
        vm.ops.error(TypeError)
    }}
}}"""


# These readers follow bindings in the rule. Literal method lists, hint
# strings and the default hint are data, not part of the assumed control flow.
HINTS = {"~string~": "StringHint", "~number~": "NumberHint"}
STRING = r'\*"([A-Za-z0-9_$]*)"\*'


def string_literal(text):
    found = re.fullmatch(STRING, text)
    if not found:
        raise ValueError(f"unsupported string literal {text}")
    return f'JSString::ascii("{found[1]}")'


def ordinary_to_primitive(reader):
    obj, hint = reader.names["_O_"], reader.names["_hint_"]
    which, = reader.match(f"If {hint} is (~string~|~number~), then")
    names, first = reader.match(r"Let (" + PARAMETER.pattern + r") be « (.+) »\.", 1)
    if names in reader.bound:
        raise ValueError(f"duplicate method list {names}")
    reader.bound.add(names)
    reader.expect("Else,")
    second, = reader.match(f"Let {names} be « (.+) »" + r"\.", 1)
    lists = {which: first, next(h for h in HINTS if h != which): second}

    def methods(kind):
        return "[" + ", ".join(map(string_literal, lists[kind].split(", "))) + "]"

    name, = reader.match("For each element (" + PARAMETER.pattern + ") of " + names + ", do")
    if name in reader.bound:
        raise ValueError(f"duplicate loop binding {name}")
    reader.bound.add(name)
    method = reader.bind(f"? Get({obj}, {name})", 1)
    reader.expect(f"If IsCallable({method}) is *true*, then", 1)
    result = reader.bind(f"? Call({method}, {obj})", 2)
    reader.expect(f"If {result} is not an Object, return {result}.", 2)
    reader.expect("Throw a *TypeError* exception.")
    return f"""fn Calls::try_methods<S>(vm: Calls<S>, obj: ℕ, names: List<JSString>) → Eval<S, Primitive> {{
    match names {{
        [] => vm.ops.error(TypeError),
        [name, .._] with (next) => {{
            let f <- vm.ops.get_object(obj, StringKey(name));
            if ! f.is_callable(vm.has_call) {{
                return next;
            }}
            let result <- vm.call(f, Object(obj), None);
            match result.split() {{
                Inl(p) => Eval::pure(p),
                Inr(_) => next,
            }}
        }},
    }}
}}

fn Calls::ordinary_to_primitive<S>(vm: Calls<S>, obj: ℕ, hint: Hint) → Eval<S, Primitive> {{
    let names := match hint {{
        StringHint => {methods("~string~")},
        NumberHint => {methods("~number~")},
    }};
    vm.try_methods(obj, names)
}}"""


def to_primitive(reader):
    value, preferred = reader.names["_input_"], reader.names["_preferredType_"]
    reader.expect(f"If {value} is an Object, then")
    method = reader.bind(f"? GetMethod({value}, %Symbol.toPrimitive%)", 1)
    reader.expect(f"If {method} is not *undefined*, then", 1)
    reader.expect(f"If {preferred} is not present, then", 2)
    hint, missing = reader.match(r"Let (" + PARAMETER.pattern + r") be (.+)\.", 3)
    if hint in reader.bound:
        raise ValueError(f"duplicate hint binding {hint}")
    reader.bound.add(hint)
    test, = reader.match(f"Else if {preferred} is (~string~|~number~), then", 2)
    first, = reader.match(f"Let {hint} be " + r"(.+)\.", 3)
    reader.expect("Else,", 2)
    other = next(h for h in HINTS if h != test)
    reader.expect(f"Assert: {preferred} is {other}.", 3)
    second, = reader.match(f"Let {hint} be " + r"(.+)\.", 3)
    present = {test: string_literal(first), other: string_literal(second)}
    result = reader.bind(f"? Call({method}, {value}, « {hint} »)", 2)
    reader.expect(f"If {result} is not an Object, return {result}.", 2)
    reader.expect("Throw a *TypeError* exception.", 2)
    # In 2025 a local of the same spelling is bound only when the
    # optional parameter is absent. Both forms yield a required hint.
    default, = reader.match(f"If {preferred} is not present, (?:set {preferred} to|let {preferred} be) "
                            r"(~string~|~number~)\.", 1)
    reader.expect(f"Return ? OrdinaryToPrimitive({value}, {preferred}).", 1)
    reader.expect(f"Return {value}.")
    return f"""fn Hint::argument(preferred: Option<Hint>) → Value {{
    match preferred {{
        None => Str({string_literal(missing)}),
        Some(StringHint) => Str({present["~string~"]}),
        Some(NumberHint) => Str({present["~number~"]}),
    }}
}}

fn Calls::to_primitive<S>(vm: Calls<S>, symbol: ℕ, input: Value, preferred: Option<Hint>) → Eval<S, Primitive> {{
    match input.split() {{
        Inl(p) => Eval::pure(p),
        Inr(obj) => {{
            let method <- vm.get_method(input, SymbolKey(symbol));
            match method {{
                Some(id) => {{
                    let hint := Hint::argument(preferred);
                    let result <- vm.call(Object(id), input, Some([hint]));
                    match result.split() {{
                        Inl(p) => Eval::pure(p),
                        Inr(_) => vm.ops.error(TypeError),
                    }}
                }},
                None => {{
                    let hint := match preferred {{
                        None => {HINTS[default]},
                        Some(h) => h,
                    }};
                    vm.ordinary_to_primitive(obj, hint)
                }},
            }}
        }},
    }}
}}"""


def to_string(reader):
    value = reader.names["_argument_"]
    reader.expect(f"If {value} is a String, return {value}.")
    reader.expect(f"If {value} is a Symbol, " + ERROR)
    literals = {"undefined": "PUndef", "null": "PNull", "true": "PBool(true)", "false": "PBool(false)"}
    arms = {}
    for _ in literals:
        test, output = reader.match(f"If {value} is " + r"\*(\w+)\*, return (.+)\.")
        if test not in literals or test in arms:
            raise ValueError("incomplete or repeated ToString literal case")
        arms[test] = f"        {literals[test]} => {string_literal(output)},"
    for ty in ("Number", "BigInt"):
        reader.expect(f"If {value} is a {ty}, return {ty}::toString({value}, 10).")
    reader.expect(f"Assert: {value} is an Object.")
    hint, = reader.match(r"Let (" + PARAMETER.pattern + r") be \? ToPrimitive\(" + value + r", ~string~\)\.")
    if hint in reader.bound:
        raise ValueError(f"duplicate primitive binding {hint}")
    reader.expect(f"Assert: {hint} is not an Object.")
    reader.expect(f"Return ? ToString({hint}).")
    # The recursive call is now on a primitive. Specialize it to
    # symbol rejection and the pure string conversion above.
    branches = "\n".join(arms.values())
    return f"""fn Stringable::to_string(input: Stringable, digits: DecimalFormat) → JSString {{
    match input {{
        PString(s) => s,
{branches}
        PNumber(n) => digits.number(n),
        PBigInt(n) => digits.bigint(n),
    }}
}}

fn Calls::to_string<S>(vm: Calls<S>, symbol: ℕ, digits: DecimalFormat, input: Value) → Eval<S, JSString> {{
    let convert := λ (p: Primitive) => match p {{
        SymbolId(_) => vm.ops.error(TypeError),
        Plain(x) => Eval::pure(x.to_string(digits)),
    }};
    match input.split() {{
        Inl(p) => convert(p),
        Inr(_) => vm.to_primitive(symbol, input, Some(StringHint)).bind(convert),
    }}
}}"""


def to_property_key(reader):
    value = reader.names["_argument_"]
    key = reader.bind(f"? ToPrimitive({value}, ~string~)")
    reader.expect(f"If {key} is a Symbol, then")
    reader.expect(f"Return {key}.", 1)
    reader.expect(f"Return ! ToString({key}).")
    # The Plain branch excludes both objects and symbols by construction.
    return """fn Calls::to_property_key<S>(vm: Calls<S>, symbol: ℕ, digits: DecimalFormat, input: Value) → Eval<S, PropertyKey> {
    let key <- vm.to_primitive(symbol, input, Some(StringHint));
    match key {
        SymbolId(id) => Eval::pure(SymbolKey(id)),
        Plain(x) => Eval::pure(StringKey(x.to_string(digits))),
    }
}"""


def date_receiver(reader):
    obj = reader.bind("the *this* value")
    reader.expect(f"If {obj} is not an Object, {ERROR}")
    return obj, reader.names["_hint_"]


def date_to_primitive(reader):
    obj, hint = date_receiver(reader)
    a, b = reader.match(f"If {hint} is either (.+) or (.+), then")
    first, left = reader.match(r"Let (" + PARAMETER.pattern + r") be (~string~|~number~)\.", 1)
    if first in reader.bound:
        raise ValueError(f"duplicate hint binding {first}")
    c, = reader.match(f"Else if {hint} is (.+), then")
    right, = reader.match(f"Let {first} be " + r"(~string~|~number~)\.", 1)
    reader.expect("Else,")
    reader.expect("Throw a *TypeError* exception.", 1)
    reader.expect(f"Return ? OrdinaryToPrimitive({obj}, {first}).")
    # Keep the ASCII certificates outside the branches. Otherwise each
    # default proof can capture assumptions about previous comparisons.
    return f"""fn Calls::date_to_primitive<S>(vm: Calls<S>, receiver, hint: Value) → Eval<S, Primitive> {{
    let text := Str({string_literal(a)});
    let fallback := Str({string_literal(b)});
    let numeric := Str({string_literal(c)});
    match receiver {{
        Object(obj) => {{
            if hint == text || hint == fallback {{
                vm.ordinary_to_primitive(obj, {HINTS[left]})
            }} else if hint == numeric {{
                vm.ordinary_to_primitive(obj, {HINTS[right]})
            }} else {{
                vm.ops.error(TypeError)
            }}
        }},
        _ => vm.ops.error(TypeError),
    }}
}}"""


def conversion(rule):
    if rule.name == "ToObject":
        return to_object(rule)
    reader = Reader(rule)
    if rule.name == "GetV":
        code = get_v(reader)
    elif rule.name in ("GetMethod", "Call"):
        code = checked_call(reader, rule.name == "GetMethod")
    elif rule.name == "OrdinaryToPrimitive":
        code = ordinary_to_primitive(reader)
    elif rule.name == "ToPrimitive":
        code = to_primitive(reader)
    elif rule.name == "ToString":
        code = to_string(reader)
    elif rule.name == "ToPropertyKey":
        code = to_property_key(reader)
    elif rule.clause == DATE:
        code = date_to_primitive(reader)
    else:
        raise ValueError(f"unsupported conversion {rule.name}")
    reader.finish()
    return code
