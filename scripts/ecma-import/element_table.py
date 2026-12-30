"""Read all four operational columns and check the prose in the last one."""
from dataclasses import dataclass
import re

TABLE = "table-the-typedarray-constructors"
XREF = f'<emu-xref href="#{TABLE}"></emu-xref>'

# This is also the vocabulary of the independent Heather interpretation.
TAGS = {s.lower(): s for s in (
    "Int8", "Uint8", "Uint8Clamped", "Int16", "Uint16", "Int32", "Uint32",
    "BigInt64", "BigUint64", "Float16", "Float32", "Float64",
)}


@dataclass(frozen=True)
class Row:
    name: str
    tag: str
    size: int
    operation: str


def row(name, element, size, operation, description):
    ctor = re.fullmatch(r"([A-Za-z0-9]+)Array<br> <dfn>%\1Array%</dfn>", name)
    tag = re.fullmatch(r"~([a-z0-9]+)~", element)
    if not (ctor and tag and TAGS.get(tag[1]) == ctor[1]):
        raise ValueError(f"unexpected TypedArray constructor or element type: {name} {element}")
    kind = ctor[1]
    width = int(re.search("[0-9]+", kind)[0])
    if kind.startswith("Float"):
        expected, detail = "", "IEEE floating point"
    elif kind == "Uint8Clamped":
        expected, detail = "ToUint8Clamp", "unsigned integer (clamped conversion)"
    else:
        expected = "To" + kind
        detail = "unsigned integer" if "Uint" in kind else "two's complement signed integer"
    if (size, operation, description) != (str(width // 8), expected, f"{width}-bit {detail}"):
        raise ValueError(f"{kind}Array: review element size, conversion operation and description together")
    return Row(kind + "Array", tag[1], int(size), operation)


def read(source):
    """Reject new columns, hidden rows, duplicate entries and ambiguous intrinsics."""
    body = " ".join(source.split())
    prefix = (f'<emu-table id="{TABLE}" caption="The TypedArray Constructors" oldids="table-49"> '
              "<table> <thead> <tr> <th> Constructor Name and Intrinsic </th> <th> Element Type </th> "
              "<th> Element Size </th> <th> Conversion Operation </th> <th> Description </th> </tr> </thead> ")
    if not body.startswith(prefix):
        raise ValueError("unexpected TypedArray table header")
    cells = re.compile(r"<tr> " + r"<td> ((?:(?!</?t[dr]>).)*?)</td> " * 5 + r"</tr> ")
    start = len(prefix)
    result = {}
    while m := cells.match(body, start):
        entry = row(*(value.rstrip() for value in m.groups()))
        if entry.tag in result:
            raise ValueError(f"duplicate TypedArray element type: {entry.tag}")
        result[entry.tag] = entry
        start = m.end()
    if body[start:] != "</table> </emu-table>" or result.keys() != TAGS.keys():
        raise ValueError("unexpected rows in the TypedArray table")
    return tuple(result.values())


def spans(source):
    """One-based inclusive ranges in the excerpt and release use the same offsets."""
    for row in re.finditer(r"<tr>\s*<td>.*?</tr>", source, re.S):
        yield 1 + source.count("\n", 0, row.start()), 1 + source.count("\n", 0, row.end())
