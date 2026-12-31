"""Recover the Windows error switches from one libuv preprocessing run.

Numerals and names here propose the table to the checker. The parser in
dispatch/read.hthr consumes the three original, unmodified byte intervals.
"""

import re

from k1 import require
from read import sha256, source_text

MAIN = "uv_translate_sys_error"
WRITE = "uv_translate_write_sys_error"


def spans(expansion):
    enum = re.compile(rb"typedef enum\s*\{[^{}]*?\bUV_EACCES\s*=[^{}]*?\}\s*uv_errno_t\s*;")
    markers = {"constants": enum}
    for key, name in (("main", MAIN), ("caller", WRITE)):
        markers[key] = re.compile(rb"^int " + name.encode() + rb"\(int sys_errno\) \{.*?^\}", re.S | re.M)
    selected = {}
    for key, pattern in markers.items():
        hits = [m.span() for m in pattern.finditer(expansion)]
        require(len(hits) == 1, f"expected a unique {key}")
        selected[key] = hits[0]
    require(selected["constants"][1] < selected["main"][0] < selected["caller"][0], "unexpected order")
    return selected


def number(raw):
    spelling = raw.strip()
    if spelling.endswith((b"L", b"l")):
        spelling = spelling[:-1]
    return sum(int(s) for s in spelling.strip(b"()").split(b"+"))


def clauses(data, values):
    plain = re.sub(rb"\n# [^\n]+\n", b" ", data)
    entries = []
    for m in re.finditer(rb"((?:\bcase\s+[^:]+:\s*)+)return\s+(\w+)\s*;", plain):
        result = values[m[2]]
        for value in re.findall(rb"\bcase\s+([^:]+):", m[1]):
            entries.append((number(value), result))
    require(entries and len(dict(entries)) == len(entries), "expected distinct case labels")
    return entries


def constants(data):
    enum = re.findall(rb"(\w+)\s*=\s*\(-(\d+)\)(?: - (\d+))?", data)
    return [(name, -int(n) - int(offset or 0)) for name, n, offset in enum]


def select(expansion):
    locations = spans(expansion)
    texts = {k: expansion[slice(*v)] for k, v in locations.items()}
    values = dict(constants(texts["constants"]))
    default, = re.findall(rb"default\s*:\s*return\s+(\w+)\s*;", texts["main"])
    return dict(spans=locations, sha256={k: sha256(v) for k, v in texts.items()},
                entries=clauses(texts["main"], values), overrides=clauses(texts["caller"], values),
                default=values[default])


def entries_term(entries):
    return "[\n        " + ", ".join(f"({k}, {v % 2 ** 32})" for k, v in entries) + "\n    ]"


def plan(label, row):
    return f"""namespace C::Source::Dispatch::{label} {{
    fn main → Table {{
        Table::mk(b"{MAIN}", {entries_term(row["entries"])}, {row["default"] % 2 ** 32})
    }}

    fn caller → Override {{
        Override::mk(b"{WRITE}", {entries_term(row["overrides"])}, b"{MAIN}")
    }}

    fn program → Program {{ Program::mk(main, caller) }}
}}"""


def fields(segments, table, chunk):
    """Retain every byte, and end each group at the last complete statement."""
    main = segments["main"]
    ends = [m.end() for m in re.finditer(rb"\breturn\s+\w+;", main)]
    first = main.index(b"{", main.index(b"switch")) + 1
    ends = [i for i in ends if first < i < main.index(b"default")]
    require(len(ends) == len(table), "number of returns and cases differs")
    items, begin = [], first
    for i in range(0, len(ends), chunk):
        values = table[i:i + chunk]
        end = ends[i + len(values) - 1]
        items.append((main[begin:end], values))
        begin = end
    start, finish = main[:first], main[begin:]
    require(start + b"".join(b for b, _ in items) + finish == main, "missing switch bytes")
    return start, items, finish


def source(label, table, expansion, row, chunk=10):
    parts = {k: expansion[slice(*v)] for k, v in row["spans"].items()}
    require({k: sha256(v) for k, v in parts.items()} == row["sha256"], "changed source intervals")
    begin, pieces, end = fields(parts, row["entries"], chunk)
    enum = constants(parts["constants"])
    vals = ",\n        ".join(f'(b"{key.decode()}", {n % 2**32})' for key, n in enum)
    texts = "\n\n".join(source_text(k, v) for k, v in [("constants", parts["constants"]),
                                                        ("caller", parts["caller"]), ("opening", begin), ("end", end)])
    chunks = []
    for i, (data, pairs) in enumerate(pieces):
        chunks.append(f"""{source_text("part" + str(i), data)}

    fn items{i} → Entries {{ {entries_term(pairs)} }}

    theorem piece{i}: group(scope, Expanded::part{i}) = Some(items{i}) {{ Refl() }}""")
    names, values, joint = [], "[]", "Refl()"
    for i in reversed(range(len(pieces))):
        tail = "[" + ", ".join(names) + "]"
        joint = f"combine(scope, Expanded::part{i}, {tail}, items{i}, {values}, piece{i},\n            {joint})"
        names.insert(0, f"Expanded::part{i}")
        values = f"(items{i} ++ {values})"
    blocks = "\n\n".join(chunks)
    return f"""namespace C::Source::Dispatch::{label} {{
{texts}

    fn scope → Flag::Constants {{ [
        {vals}
    ] }}

    theorem enumeration: read_enum(Expanded::constants) = Some(scope) {{ Refl() }}

{blocks}

    fn body → Switch {{
        Switch::mk(Expanded::opening, [{", ".join(names)}], Expanded::end)
    }}

    fn file → SourceFile {{ SourceFile::mk(Expanded::constants, body, Expanded::caller) }}

    theorem all: groups(scope, body.groups) = Some({table}::main.items) {{
        {joint}
    }}

    theorem main: main_switch(scope, body) = Some({table}::main) {{
        rw(main_switch, all);
        Refl()
    }}

    theorem caller: whole_text(override_switch(scope), Expanded::caller) = Some({table}::caller) {{ Refl() }}

    theorem parsed: read(file) = Some({table}::program) {{
        rw(read, file, enumeration, Option::bind_ret_l, main, Option::bind_ret_l, caller);
        Refl()
    }}
}}"""
