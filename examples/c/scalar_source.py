"""Select an expanded integer function and let Heather parse its actual text."""

from pathlib import Path
import re

from accessors import ID
from compile_commands import Unsupported, profile
from file_scope import preceding
from leaves import offsets
from read import render, sha256, source_text

INT = rb"(?:(?:signed|unsigned)(?:\s+int)?|int(?:\s+(?:signed|unsigned))?)"
TYPE = rb"(?:" + INT + b"|" + ID + rb")"
PARAM = TYPE + rb"\s+" + ID
PARAMS = rb"(?:void|" + PARAM + rb"(?:\s*,\s*" + PARAM + rb")?)"
FUNCTION = re.compile(rb"(?P<result>" + TYPE + rb")\s+(?P<name>" + ID + rb")\s*\(\s*"
                      rb"(?P<params>" + PARAMS + rb")\s*\)\s*"
                      rb"\{[^;{}]*?\breturn\b[^;{}]*;[^;{}]*\}")
ALIAS = re.compile(rb"typedef\s+(?P<base>" + TYPE + rb")\s+(?P<name>" + ID + rb")\s*;")


def overflow(args):
    if any(a in ("-ftrapv", "-fno-wrapv", "-fstrict-overflow") for a in args):
        raise Unsupported("use one overflow policy per compilation")
    return "wrap" if any(a in ("-fwrapv", "-fno-strict-overflow") for a in args) else "strict"


def integer_profile(macros):
    sizes = (line.split() for line in macros.splitlines()
             if line.startswith((b"#define __INT_MAX__ ", b"#define __SIZEOF_INT__ ")))
    values = {key: int(n, 0) for _, key, n in sizes}
    if values != {b"__INT_MAX__": 2 ** 31 - 1, b"__SIZEOF_INT__": 4}:
        raise Unsupported("expected 32-bit int")
    return profile(macros)


def intervals(data, span, name):
    if not span:
        raise Unsupported("no unique scalar definition")
    start, end = span
    body = data[start:end]
    m = FUNCTION.fullmatch(body)
    if not m or m["name"] != name.encode():
        raise Unsupported("expected one scalar return statement")
    # Only offer the scalar reader if every type can be spelled with a
    # built-in int type or a visible candidate typedef. In particular,
    # 'double' and 'long' also match ID. Keep the C diagnostic for them.
    types = [m["result"]]
    if m["params"] != b"void":
        types.extend(p.rsplit(None, 1)[0].strip() for p in m["params"].split(b","))
    needed = {ty for ty in types if not re.fullmatch(INT, ty)}
    decls = preceding(data, start, ALIAS, needed)
    known = set()
    for d in decls:
        if not re.fullmatch(INT, d["base"]) and d["base"] not in known:
            raise Unsupported(f"expected an earlier int typedef for {d['base'].decode()}")
        known.add(d["name"])
    if needed - known:
        missing = min(needed - known).decode()
        raise Unsupported(f"expected int, unsigned int or a typedef of either, found {missing}")
    spans = {f"alias{i}": d.span() for i, d in enumerate(decls)}
    spans["body"] = span
    return spans


def candidates(receipt, data, *, listing=False):
    """A lexical location hint only. A .i may have no line directives."""
    if receipt["preprocess"] is None:
        pattern = re.compile(rb"^[ \t]*(" + FUNCTION.pattern + rb")", re.M)
        spans = [(m["name"].decode(), m.span(1)) for m in pattern.finditer(data)]
    else:
        unit = dict(source=receipt["source"], build=receipt.get("build", {"directory": str(Path.cwd())}))
        spans = [(name, s) for (name, _), places in offsets(unit, data, (FUNCTION,)).items() for s in places]
    rows = []
    for name, span in spans:
        row = dict(function=name, definition=span)
        if listing:
            try:
                intervals(data, span, name)
            except Unsupported as exc:
                row["outside"] = str(exc)
        if "outside" not in row:
            row["mode"] = "scalar"
        rows.append(row)
    return rows


def location(rows, name):
    places = [row["definition"] for row in rows if row["function"] == name]
    if len(places) != 1:
        raise Unsupported(f"expected one return expression for {name}, found {len(places)}")
    return places[0]


def module(data, name, span, policy, prove_for=None):
    """Use the definition produced by Heather itself in all later proofs."""
    spans = intervals(data, span, name)
    detail = dict(mode="scalar", function=name, definition=span, spans=spans, overflow=policy)
    uses = "import examples::c::scalar::read;\nimport std::core::option;\nimport std::data::list::list;"
    texts = []
    aliases = []
    fields = {}
    for key, pos in spans.items():
        label = name if key == "body" else f"{name}::{key}"
        if key != "body":
            aliases.append("Expanded::" + label)
        fields[key] = data[slice(*pos)]
        texts.append(source_text(label, fields[key]))
    detail["definition_sha256"] = sha256(fields["body"])
    detail["interval_sha256"] = {k: sha256(v) for k, v in fields.items()}
    value = f"Selection::{name}.get(Triv)"
    if prove_for:
        # A closed syntax tree keeps bv_decide from unfolding the parser
        # during symbolic evaluation. Parsed still checks the exact tree.
        from scalar_ast import witness
        value = witness(name, fields, *prove_for, record=detail)
        detail["ast"] = value
    texts.append(f"""    fn Selection::{name} → Option<Source::Scalar::Definition> {{
        Source::Scalar::read([{", ".join(aliases)}], Expanded::{name})
    }}

    fn Imported::{name} → Source::Scalar::Definition {{ {value} }}

    theorem Parsed::{name}: Selection::{name} = Some(Imported::{name}) {{ Refl() }}

    theorem Symbol::{name}: Imported::{name}.id = b"{name}" {{ Refl() }}

    fn Value::{name}(x, y: u32) → Source::Scalar::Value {{
        Imported::{name}.evaluate(Source::Scalar::Overflow::{policy}, x, y)
    }}""")
    if prove_for:
        uses += "\nimport std::tactic::bv_decide;"
        statement = f"C::Defined::{name}"
        detail["contract"] = dict(name="defined", statement=statement, rule="examples/c/scalar/word.hthr")
        texts.append(f"    theorem Defined::{name}(x, y: u32): Value::{name}(x, y).defined = true {{ by bv_decide }}")
    return render("// Selected from the expanded input by examples/c/read.py.", uses, texts), detail
