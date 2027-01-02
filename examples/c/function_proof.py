"""Build small-kernel proofs of the loader's existing source equations."""

import re

from compile_commands import Unsupported
from contracts import Fold, INFER_FOLD, INFER_PATHS, ORDERS, verification
from definitions import EXTREMUM, IMPORTS, PREFIX, TYPING, Function, component, typed_body
from expressions import STANDARD, names
from read import source_match, source_text
from spelling import propose, quote
from typedefs import KINDS, lines

SOURCE_IMPORTS = IMPORTS + TYPING + "import examples::c::tactic::headers;\n"


def widths(header):
    """Propose unsigned widths from the actual declaration fragments, including GCC's."""
    bits = {"uchar": 8, "ushort": 16, "uint": 32, "ulong": 64 if header["model"] == "lp64" else 32, "ullong": 64}
    seen = {}
    records = []
    for d in header["declarations"]:
        name = d["name"]
        words = re.findall(r"\w+", d["text"])
        if words[:1] == ["__extension__"]:
            words = words[1:]
        if len(words) < 3 or words[0] != "typedef" or words[-1] != name or name in seen:
            raise Unsupported(f"expected a single new unsigned typedef for {name}")
        base = words[1:-1]
        if len(base) == 1 and base[0] in seen:
            ty = seen[base[0]]
        else:
            specifiers = sorted(w for w in base if w != "int")
            ty = next((key for key in KINDS if sorted(w for w in key.split() if w != "int") == specifiers), None)
        if not ty or ty != d.get("type", ty):
            raise Unsupported(f"cannot propose the base type of {name}")
        seen[name] = ty
        records.append({**d, "type": ty})
    extra = [(name.encode(), bits[KINDS[ty]]) for name, ty in seen.items() if name.encode() not in STANDARD]
    return records, extra


def section(space, parts):
    return f"\nnamespace {space} {{\n" + "\n\n".join(parts) + "\n}\n"


def checked_header(records, model, label, name):
    """Link a tokenization and one use of the actual declaration parser per line."""
    table = f"{PREFIX}::{label}Types"
    m = f"DataModel::{model}"
    ddl = [f"""    fn names0 → Typedef::Aliases {{ [] }}
    fn lines0 → List<Text> {{ [] }}
    theorem read0: Typedef::resolve({m}, lines0) = Some(names0) {{ Refl() }}"""]
    for i, d in enumerate(records):
        text, key = d["text"].encode(), d["name"].encode()
        k = "Typedef::Kind::" + KINDS[d["type"]]
        parts = propose(text)
        lex = parts.declarations("source", plain=True, text=f"text{i}", suffix=str(i))
        words = [word for word, _ in parts.parts]
        extension = words[0] == b"__extension__"
        base = words[2 if extension else 1:-2]
        rule = "c_type_words" if b"unsigned" in base else "c_type_alias"
        ddl.append(f"""    fn text{i} → Text {{ {quote(text)} }}

{lex}

    fn names{i+1} → Typedef::Aliases {{ [({quote(key)}, {k}), ..names{i}] }}
    fn lines{i+1} → List<Text> {{ lines{i} ++ [text{i}] }}
    theorem line{i}: Typedef::extend({m}, names{i}, text{i}) = Some(names{i+1}) {{
        by c_alias_line({str(extension).lower()}, {names(base)}, {quote(key)}, {k}, scanned{i},
            by {rule}, c_name({quote(key)}))
    }}
    theorem read{i+1}: Typedef::resolve({m}, lines{i+1}) = Some(names{i+1}) {{
        Typedef::add(read{i}, line{i})
    }}""")
    n = len(records)
    header = (f'    fn Header::{name} → Source::Typedef::Header({m},\n'
              f'        {lines(records)})\n    {{\n        Source::Typedef::Header::mk({table}::names{n}, {table}::read{n})\n    }}')
    return section(table, ddl), header


def certify(item, data, label, space, clang_body, order):
    name = item["function"]
    header = item["type_source"]
    records, extra = widths(header)
    try:
        reader = Function(data, extra)
        d = reader.definition()
    except (RuntimeError, ValueError) as error:
        raise Unsupported(f"no statement certificate for {name}: {error}") from error
    if d.name != name.encode():
        raise Unsupported(f"wrong name in the selected bytes for {name}")
    if clang_body is None:
        item["result_bits"] = d.width

    local = item.get("inline", False) if item.get("storage") == "static" else None
    ports = ", ".join(f'{space}::Imported::{k}.prototype(b"{k}")' for k in item["imports"])
    env = f"Header::{name}.types()"
    input_text = f"{space}::Expanded::{name}"
    tables, header = checked_header(records, header["model"], label, name)
    declarations = [header, source_text(name, data)]
    if clang_body:
        declarations.append(clang_body)
    graph = f"{space}::Imported::{name}" if clang_body else None
    proof = typed_body(d, input_text, imports=f"[{ports}]", graph=graph, order=order)
    code = tables + section(space, declarations)
    code += component(reader, d, label, input_text, f"{space}::{env}", tail=proof)

    proof_name = f"{PREFIX}::{label}"
    results = []
    if not clang_body:
        results.append(f"    fn Imported::{name} → Function {{ {proof_name}::graph }}")
    rule = "external" if local is None else "internal_read"
    hint = "" if local is None else f"{str(local).lower()}, "
    apply = (f"Source::Syntax::{rule}({env}, [{ports}], {hint}b\"{name}\", Expanded::{name}, "
             f"Imported::{name}, {proof_name}::loaded, Refl())")
    results.append(source_match(name, item["imports"], header=env, local=local, proof=apply))
    code += section(space, results)
    return code, d, proof_name


def module(detail, expanded, target, contract, bodies=None):
    imports, code = parts(detail, expanded, target, contract, bodies)
    return "// Checked against the quoted typedefs and definitions.\n" + imports + code


def parts(detail, expanded, target, contract, bodies, *, revision=None):
    """Check each dependency before using its prototype in the caller."""
    gcc = bodies is None
    space = "C::Candidate" if contract or gcc else "C"
    prefix = ""
    if revision is not None:
        prefix = f"Revision{revision}"
        space = f"C::{prefix}"
    includes = SOURCE_IMPORTS
    order = contract if contract in ORDERS else None
    name = detail["function"]
    details = {**detail["dependencies"], name: detail}
    keys = list(details if gcc else bodies)
    if not keys or keys[-1] != name or set(keys) != details.keys():
        raise Unsupported("expected the closed call graph ending in the selected function")
    code, roots = "", []
    for i, key in enumerate(keys):
        item = details[key]
        data = expanded[slice(*item["definition"])]
        part, d, label = certify(item, data, f"{prefix}Checked{i}", space, None if gcc else bodies[key],
                                 order if key == name else None)
        code += part
        roots.append(f"{space}::Parsed::{key}")
    if order:
        includes += EXTREMUM
        statement = f"Select::Extremum({label}::subject, {d.width}, Select::Order::{order})"
        detail["contract"] = {"name": order, "statement": statement,
                              "rule": "examples/c/select/answer.hthr", "theorem": f"{space}::verified"}
        code += section(space, [f"    theorem verified: {statement} {{ {label}::correct }}"])
    elif contract == INFER_PATHS:
        import path_proof
        includes += "import examples::c::tactic::timed;\n"
        code += section(space, path_proof.verification(detail, d, space, label))
    elif isinstance(contract, Fold) or contract in (INFER_FOLD, "fnv1a"):
        from fold_proof import verification as fold_verification
        use, results = fold_verification(contract, detail, d, space)
        includes += use + "\n"
        code += section(space, results)
    elif contract:
        use, results = verification(contract, target, detail, data, parsed=True)
        includes += use + "\n"
        code += section(space, results)
    if contract:
        roots.append(detail["contract"]["theorem"])
    detail["obligations"] = roots
    return includes, code
