"""Compile exact table lookups and pure if/return rules over element types."""
import re

from element_table import TAGS, XREF
from references import Reader
from source import ELEMENT_LOOKUPS, ELEMENT_PREDICATES, NO_TEAR
from structured import require

PREDICATES = {
    "IsUnclampedIntegerElementType": "unclamped_integer",
    "IsUnsignedElementType": "unsigned",
    "IsBigIntElementType": "bigint",
}
QUERIES = {"IsUnclampedIntegerElementType": "UnclampedTest", "IsBigIntElementType": "BigIntTest"}
ORDERS = {"init": "OrderInit", "unordered": "OrderUnordered", "seq-cst": "SeqCst"}


def element(tag):
    return "E" + TAGS[tag]


def table(rows):
    require(rows and {r.tag for r in rows} == TAGS.keys(), "missing TypedArray table")
    names, types = [], []
    for r in rows:
        ty = element(r.tag)
        op = f"Some(Use{r.operation.removeprefix('To')})" if r.operation else "None"
        names.append(f"        {r.name} => ElementRow::mk({ty}, {r.size}, {op}),")
        types.append(f"        {ty} => {r.name},")
    return """// ECMA-262 #table-the-typedarray-constructors
fn TypedArrayName::row(n: TypedArrayName) → ElementRow {
    match n {
""" + "\n".join(names) + """
    }
}

fn ArrayElement::name(t: ArrayElement) → TypedArrayName {
    match t {
""" + "\n".join(types) + """
    }
}

fn ArrayElement::row(t: ArrayElement) → ElementRow { t.name().row() }"""


def members(r):
    phrase, = r.match(rf"If {r.names['_type_']} is (.+), return \*true\*\.")
    tags = re.findall(r"~([a-z0-9]+)~", phrase)
    require(len(set(tags)) == len(tags) >= 2 and set(tags) <= TAGS.keys(), "unknown or duplicate element")
    items = [f"~{t}~" for t in tags]
    choices = ("either " + " or ".join(items) if len(tags) == 2
               else "one of " + ", ".join(items[:-1]) + ", or " + items[-1])
    require(phrase == choices, "expected an exact list of element types")
    r.expect("Return *false*.")
    return tags


def predicate(name, tags):
    op = PREDICATES[name]
    items = ", ".join(map(element, tags))
    cases = "\n".join(f"        {element(t)} => true," for t in tags)
    # One output keeps the search, the other dispatches on a constructor.
    return f"""fn ArrayElement::{op}_rule → ChoiceRule::Rule<List<ArrayElement>, Bool> {{
    Branch(Ask([{items}]), Give(true), Give(false))
}}

fn ArrayElement::{op}_spec(t: ArrayElement) → Bool {{
    ChoiceRule::run({op}_rule, among(t))
}}

fn ArrayElement::is_{op}(t: ArrayElement) → Bool {{
    match t {{
{cases}
        _ => false,
    }}
}}

theorem ArrayElement::{op}_agrees(t: ArrayElement): t.is_{op}() = t.{op}_spec() {{
    match t {{
        _ => Refl(),
    }}
}}"""


def guards(r):
    arg, order = r.names["_type_"], r.names["_order_"]
    head = rf"If ([A-Za-z]+)\({arg}\) is \*true\*"
    first, = r.match(head + r", return \*true\*\.")
    second, condition = r.match(head + rf" and {order} is (.+), return \*true\*\.")
    if m := re.fullmatch(r"neither ~([-a-z]+)~ nor ~([-a-z]+)~", condition):
        x, y = m.groups()
    elif m := re.fullmatch(r"~([-a-z]+)~", condition):
        x, y = m[1], None
    else:
        raise ValueError("expected one memory order or the exclusion of two")
    r.expect("Return *false*.")
    require(first in QUERIES and second in QUERIES, "expected an integer classification")
    require(x in ORDERS and (y is None or y in ORDERS and x != y), "unexpected memory order")
    return first, second, x, y


def no_tear(first, second, left, right):
    x = ORDERS[left]
    if right is None:
        syntax, compiled = f"Ask(OrderTest({x}))", f"o == {x}"
    else:
        y = ORDERS[right]
        syntax = f"Opposite(Alternative(Ask(OrderTest({x})), Ask(OrderTest({y}))))"
        compiled = f"! (o == {x} || o == {y})"
    return f"""fn ArrayElement::access_rule → ChoiceRule::Rule<AccessTest, Bool> {{
    let allowed: ChoiceRule::Test<AccessTest> :=
        {syntax};
    Branch(
        Ask({QUERIES[first]}),
        Give(true),
        Branch(Together(Ask({QUERIES[second]}), allowed), Give(true), Give(false)),
    )
}}

fn ArrayElement::access_spec(t: ArrayElement, o: MemoryOrder) → Bool {{
    ChoiceRule::run(access_rule, query(t.unclamped_integer_spec(), t.bigint_spec(), o))
}}

fn ArrayElement::no_tear(t: ArrayElement, o: MemoryOrder) → Bool {{
    if t.is_{PREDICATES[first]}() {{
        true
    }} else {{
        t.is_{PREDICATES[second]}() && {compiled}
    }}
}}

theorem ArrayElement::access_agrees(t: ArrayElement, o: MemoryOrder): t.no_tear(o) = t.access_spec(o) {{
    rw(no_tear, access_spec, unclamped_integer_agrees, bigint_agrees);
    by ground(ChoiceRule::run, ChoiceRule::check, access_rule, query)
}}"""


def operation(rule):
    r = Reader(rule)
    if rule.clause in ELEMENT_LOOKUPS:
        label, field, result = (("Type", "element", "ArrayElement") if rule.name == "TypedArrayElementType"
                                else ("Size", "size", "ℕ"))
        r.expect(f"Return the Element {label} value specified in {XREF} for {r.names['_O_']}.[[TypedArrayName]].")
        code = f"fn TypedArrayName::element_{label.lower()}(n: TypedArrayName) → {result} {{ n.row().{field} }}"
    elif rule.clause in ELEMENT_PREDICATES:
        code = predicate(rule.name, members(r))
    else:
        require(rule.clause == NO_TEAR, "unknown element operation")
        code = no_tear(*guards(r))
    r.finish()
    return code


def renamed(text):
    """Keep calls to other algorithms fixed. Rename every local helper and its uses."""
    local = set(re.findall(r"^(?:fn|theorem) (?:TypedArrayName|ArrayElement)::(\w+)", text, re.M))
    return re.sub(r"\b\w+\b", lambda m: "candidate_" + m[0] if m[0] in local else m[0], text)


def compare_table(rows):
    return renamed(table(rows)) + """

theorem compare_names(n: TypedArrayName): n.candidate_row() = n.row() {
    match n { _ => Refl() }
}

theorem compare_elements(t: ArrayElement): t.candidate_name() = t.name() {
    match t { _ => Refl() }
}"""


def comparison(rule):
    candidate = renamed(operation(rule))
    if rule.clause in ELEMENT_LOOKUPS:
        # Resolve through the candidate table, even when only a row changed.
        candidate = candidate.replace("n.row()", "n.candidate_row()")
        field = "element_type" if rule.name == "TypedArrayElementType" else "element_size"
        theorem = f"""theorem compare_{field}(n: TypedArrayName): n.candidate_{field}() = n.{field}() {{
    match n {{ _ => Refl() }}
}}"""
    elif rule.clause in ELEMENT_PREDICATES:
        fn = "is_" + PREDICATES[rule.name]
        theorem = f"""theorem compare_{fn}(t: ArrayElement): t.candidate_{fn}() = t.{fn}() {{
    match t {{ _ => Refl() }}
}}"""
    else:
        theorem = """theorem compare_no_tear(t: ArrayElement, o: MemoryOrder): t.candidate_no_tear(o) = t.no_tear(o) {
    match o { _ => Refl() }
}"""
    return f"// {rule.label}\n{candidate}\n\n{theorem}"
