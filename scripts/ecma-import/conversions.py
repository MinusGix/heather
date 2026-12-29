"""Translate conversions while preserving the value used as the receiver."""
import re

from references import Reader, one_return
from source import clauses, parse

WRAPPERS = {"Boolean": "Boolean", "Number": "Number", "String": "Str", "Symbol": "Symbol", "BigInt": "BigInt"}
ERROR = "throw a *TypeError* exception."


def expand_table(text):
    """The 2025 ToObject table has a row for every input. Read the
    actual cells and reduce them to the same disjoint tests. Only the
    reviewed table in the edition comparison uses this normalization.
    """
    section = clauses(text)["sec-toobject"]
    link = '<emu-xref href="#table-toobject-conversions"></emu-xref>'
    tables = re.findall(r'<emu-table id="table-toobject-conversions"[^>]*>(.*?)</emu-table>', section, re.S)
    if section.count(link) != 1 or section.count("<emu-table ") != 1 or len(tables) != 1 or "<emu-alg" in section:
        raise ValueError("expected one ToObject table and reference")
    table = " ".join(tables[0].split())
    head = "<table> <thead> <tr> <th> Argument Type </th> <th> Result </th> </tr> </thead> "
    if not table.startswith(head) or not table.endswith(" </table>"):
        raise ValueError("expected a table from argument types to results")
    body = table[len(head):-len(" </table>")]
    rows = {}
    if not body.startswith("<tr> ") or not body.endswith(" </tr>"):
        raise ValueError("expected ToObject rows")
    for line in body[len("<tr> "):-len(" </tr>")].split(" </tr> <tr> "):
        cells = re.fullmatch(r"<td> (\w+) </td> <td> (.+) </td>", line)
        if not cells or cells[1] in rows:
            raise ValueError("expected unique ToObject table rows")
        rows[cells[1]] = cells[2]
    if (rows.keys() != WRAPPERS.keys() | {"Null", "Undefined", "Object"}
            or rows["Undefined"] != rows["Null"] or rows["Null"] != "Throw a *TypeError* exception."):
        raise ValueError("expected complete conversion table with nullish errors")
    steps = ["If _argument_ is either *undefined* or *null*, " + ERROR]
    for ty in WRAPPERS:
        if not rows[ty].startswith("Return "):
            raise ValueError(f"expected {ty} allocation")
        steps.append(f"If _argument_ is a {ty}, return " + rows[ty].removeprefix("Return "))
    steps += ["Assert: _argument_ is an Object.", rows["Object"]]
    numbered = "\n".join("        1. " + step for step in steps)
    start = section.index("<emu-table ")
    end = section.index("</emu-table>", start) + len("</emu-table>")
    expanded = section[:start] + "<emu-alg>\n" + numbered + "\n      </emu-alg>" + section[end:]
    return text.replace(section, expanded)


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


def conversion(rule):
    if rule.name == "ToObject":
        return to_object(rule)
    reader = Reader(rule)
    if rule.name == "GetV":
        code = get_v(reader)
    elif rule.name in ("GetMethod", "Call"):
        code = checked_call(reader, rule.name == "GetMethod")
    else:
        raise ValueError(f"unsupported conversion {rule.name}")
    reader.finish()
    return code
