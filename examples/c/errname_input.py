"""Propose a literal switch and its exact C intervals for independent reading."""

import re

from k1 import require
from read import sha256, source_text
from strings_input import NAME as COPY, typedefs

NAME = "uv_err_name_r"
FORMAT = "Unknown system error %d"
ARM = re.compile(rb'\bcase\s+UV_(\w+):\s*uv__strscpy\(buf,\s*"(\w+)",\s*buflen\);\s*break;')


def intervals(data):
    def one(pat):
        hits = [list(m.span()) for m in re.finditer(pat, data, re.M)]
        require(len(hits) == 1, f"expected one match for {pat!r}, got {len(hits)}")
        return hits[0]

    sizes, results = typedefs(data)
    enum = one(rb"^typedef enum\s*\{[^{}]*?\bUV_EACCES\s*=[^{}]*?\}\s*uv_errno_t\s*;")
    proto = one(rb"^ssize_t uv__strscpy\([^;{}]*\);")
    body = one(rb"^char[*] uv_err_name_r\([^;{}]*\) \{(?:[^{}]|\{[^{}]*\})*\}")
    require(sizes and results and all(hi <= proto[0] for lo, hi in [*sizes, *results, enum])
            and proto[1] <= body[0], "missing or misplaced declarations")
    return dict(sizes=sizes, results=results, constants=enum, proto=proto, body=body)


def constants(text):
    # Remove plain preprocessor markers only for the proposal. Pass the
    # original bytes, with markers, to the checked enum reader.
    compact = re.sub(rb"\s+", b"", re.sub(rb"\n# [^\n]*", b" ", text))
    values = []
    for item in compact.split(b"{")[1].split(b"}")[0].split(b","):
        hit = re.fullmatch(rb"(\w+)=\(-(?:(\d+)|\((\d+)\))\)(?:-(\d+))?", item)
        require(hit, f"unrecognized enumerator {item!r}")
        values.append([hit[1].decode(), -int(hit[2] or hit[3]) - int(hit[4] or 0)])
    require(values and len(dict(values)) == len(values), "duplicate enumerator name")
    return values


def inspect(data):
    spans = intervals(data)
    values = constants(data[slice(*spans["constants"])])
    env = dict(values)
    body = data[slice(*spans["body"])]
    arms = []
    for m in ARM.finditer(body):
        token = m[1].decode()
        require(m[1] == m[2] and "UV_" + token in env, "unexpected case or literal")
        arms.append([env["UV_" + token], token])
    require(len(arms) == len(set(k for k, _ in arms)) == len(set(t for _, t in arms)) > 0,
            "expected distinct cases and names")
    require(len(values) == len(arms) + 1 and "UV_ERRNO_MAX" in env, "unaccounted enumerator")
    require(all(k < 0 and len(t) < 32 for k, t in arms), "unexpected error range or size")
    return dict(ranges=spans, values=values, cases=arms, body_sha256=sha256(body), input_sha256=sha256(data))


def batches(body, rows, width):
    offset = body.index(b"{", body.index(b"switch")) + 1
    opening = body[:offset]
    ends = [m.end() for m in ARM.finditer(body)]
    require(len(ends) == len(rows) and width > 0, "changed switch shape")
    chunks = []
    for i in range(0, len(rows), width):
        group = rows[i:i + width]
        end = ends[i + len(group) - 1]
        chunks.append((body[offset:end], group))
        offset = end
    last = body[offset:]
    require(opening + b"".join(b for b, _ in chunks) + last == body, "incomplete source")
    return opening, chunks, last


def enumeration(data, values, add, sections, width):
    first = start = data.index(b"{") + 1
    ends = [m.end() for m in re.finditer(rb"\n# [^\n]*|,", data) if m[0] == b","]
    require(len(ends) == len(values) - 1, "unexpected enum punctuation")
    pieces = []
    add("first", data[:start])
    for i in range(0, len(ends), width):
        stop = ends[min(len(ends), i + width) - 1]
        pieces.append((data[start:stop], values[:-1][i:i + width]))
        start = stop
    add("last", data[start:])
    require(data[:first] + b"".join(p for p, _ in pieces) + data[start:] == data,
            "incomplete declaration")
    for i, (chunk, items) in enumerate(pieces):
        add(f"enum{i}", chunk)
        table = ", ".join(f'(b"{token}", {v % 2**32})' for token, v in items)
        sections.append(f"""    fn values{i} → Flag::Constants {{ [{table}] }}

    theorem group{i}: Dispatch::Enumeration::part(Expanded::enum{i}) = Some(values{i}) {{ Refl() }}""")
    seen, prefix, proof = [], "[]", "Refl()"
    for i in reversed(range(len(pieces))):
        suffix = "[" + ", ".join(seen) + "]"
        proof = f"Dispatch::Enumeration::combine(Expanded::enum{i}, {suffix}, values{i}, {prefix}, group{i},\n    {proof})"
        seen.insert(0, f"Expanded::enum{i}")
        prefix = f"(values{i} ++ {prefix})"
    key, value = values[-1]
    sections.append(f"""    fn decl → Dispatch::Enumeration {{
        Dispatch::Enumeration::mk(Expanded::first, [{", ".join(seen)}], Expanded::last)
    }}

    fn prefix → Flag::Constants {{ {prefix} }}

    fn scope → Flag::Constants {{ prefix ++ [(b"{key}", {value % 2**32})] }}

    theorem prefix_ok: Dispatch::Enumeration::parts(decl.groups) = Some(prefix) {{
        {proof}
    }}

    theorem enumeration: decl.read() = Some(scope) {{
        rw(Dispatch::Enumeration::read, prefix_ok);
        Refl()
    }}""")


def source(data, row, windows, *, width=8, change=None):
    require(inspect(data) == {k: row[k] for k in ("ranges", "values", "cases", "body_sha256", "input_sha256")},
            "changed input to the name switch")
    spans = row["ranges"]
    sections = []

    def add(key, text):
        if change and change[0] == key:
            _, old, new = change
            require(old in text, f"control {key} has no {old!r}")
            text = text.replace(old, new, 1)
        sections.append(source_text(key, text))
        return "Expanded::" + key

    def group(key):
        return "[" + ", ".join(add(key + str(i), data[slice(*p)]) for i, p in enumerate(spans[key])) + "]"

    sizes, results = group("sizes"), group("results")
    enumeration(data[slice(*spans["constants"])], row["values"], add, sections, width)
    add("proto", data[slice(*spans["proto"])])
    first, chunks, last = batches(data[slice(*spans["body"])], row["cases"], width)
    add("opening", first)
    add("end", last)
    sections.append(f"""    fn names → Names {{ Names::mk(b"{NAME}", b"{COPY}", b"err", b"buf", b"buflen") }}

    theorem prototype_ok: whole_text(prototype(scope), Expanded::proto) = Some(b"{COPY}") {{ Refl() }}

    theorem header_ok: whole_text(opening(scope, b"{COPY}"), Expanded::opening) = Some(names) {{ Refl() }}""")
    for i, (chunk, group_rows) in enumerate(chunks):
        add(f"part{i}", chunk)
        cases = ", ".join(f'({k % 2**32}, b"{name}")' for k, name in group_rows)
        sections.append(f"""    fn items{i} → Cases {{ [{cases}] }}

    theorem piece{i}: part(scope, names, Expanded::part{i}) = Some(items{i}) {{ Refl() }}""")
    chunks_seen, items, proof = [], "[]", "Refl()"
    for i in reversed(range(len(chunks))):
        suffix = "[" + ", ".join(chunks_seen) + "]"
        proof = f"combine(scope, names, Expanded::part{i}, {suffix}, items{i}, {items}, piece{i},\n    {proof})"
        chunks_seen.insert(0, f"Expanded::part{i}")
        items = f"(items{i} ++ {items})"
    model = "llp64" if windows else "lp64"
    sections.append(f"""    fn body → Dispatch::Switch {{
        Dispatch::Switch::mk(Expanded::opening, [{", ".join(chunks_seen)}], Expanded::end)
    }}

    fn input → Input {{
        Input::mk(DataModel::{model}, {sizes}, {results}, decl, Expanded::proto, body)
    }}

    fn table → Cases {{ {items} }}

    fn program → Program {{ Program::mk(b"{NAME}", b"{COPY}", table, b"{FORMAT}") }}

    theorem switches: parts(scope, names, body.groups) = Some(table) {{
        {proof}
    }}

    theorem types: input.types() = true {{ Refl() }}

    theorem closing_ok: closing(names).whole(body.last) = Ok(b"{FORMAT}") {{ Refl() }}

    theorem parsed: input.read() = Some(program) {{
        rw(Input::read, types, Option::guard_true, Option::bind_ret_l, input,
            enumeration, Option::bind_ret_l, prototype_ok, Option::bind_ret_l,
            header_ok, Option::bind_ret_l, switches, closing_ok);
        Refl()
    }}""")
    return "\n\n".join(sections)
