"""Load a main-file definition from GCC's catalogue and its actual expansion.

Only selection happens here. Heather reads the declarations from an empty
scope and computes the program. There is no Clang tree on this route.
"""

import re

from compile_commands import Unsupported
from contracts import ORDERS, proof_mode
from file_scope import preceding
from gcc_info import catalogue
from leaves import definition, offsets
from read import render, sha256, source_read, source_text
from typedefs import lines


IDENTIFIER = rb"[A-Za-z_][A-Za-z_0-9]*"
ALIAS = re.compile(rb"(?m)(?P<decl>(?:__extension__[ \t]+)?typedef[ \t]+(?P<base>(?:" + IDENTIFIER +
                   rb"[ \t]+)+)(?P<name>" + IDENTIFIER + rb")[ \t]*;)[ \t]*\r?$")
BODY_TOKENS = re.compile(rb'(?m)^#.*|[{}"\'\\]')


def declarations(expanded, start, body):
    """Collect simple aliases by spelling. Don't guess a missing width."""
    names = re.findall(IDENTIFIER, re.sub(rb"(?m)^#.*", b"", body))
    return [{"name": m["name"].decode(), "text": m["decl"].decode(), "span": list(m.span("decl")),
             "sha256": sha256(m["decl"])} for m in preceding(expanded, start, ALIAS, names)]


def extent(data, pos):
    """The proposed declarator ends at the opening brace. No string or character literals."""
    depth = 1
    for match in BODY_TOKENS.finditer(data, pos):
        token = match[0]
        if token.startswith(b"#"):
            continue
        if token not in (b"{", b"}"):
            raise Unsupported(f"expected a body without quoted literals at byte {match.start()}")
        depth += 1 if token == b"{" else -1
        if not depth:
            return match.end()
    raise Unsupported("no end of the selected function")


def select(receipt, expanded, functions, name, target):
    if not re.fullmatch(IDENTIFIER, name.encode()):
        raise Unsupported("expected an ASCII C identifier")
    if name not in functions:
        raise Unsupported(f"no GCC definition of {name} in the main source file")
    item = functions[name]
    # Anchor the proposed header to the location GCC gave us. Its
    # prototype in -aux-info is evidence of selection only.
    pattern = re.compile(rb"(?:" + IDENTIFIER + rb"[ \t]+)+(?P<name>" + name.encode() +
                         rb")\s*\([^;{}]*\)\s*\{")
    span = definition(item, offsets(receipt, expanded, (pattern,)))
    if not span:
        raise Unsupported(f"no unique simple definition at GCC's line {item['gcc']['line']} for {name}")
    start, brace = span
    body = expanded[start:extent(expanded, brace)]
    prefix = re.match(rb"(?:(?:inline\s+)?static\s+(?:inline\s+)?)", body)
    if bool(prefix) != item["gcc"]["prototype"].startswith("static "):
        raise Unsupported(f"the selected storage class differs from GCC's for {name}")
    records = declarations(expanded, start, body)
    storage = {"storage": "static", "inline": b"inline" in prefix[0]} if prefix else {}
    return {**storage, "function": name, "gcc": item["gcc"], "definition": [start, start + len(body)],
            "definition_sha256": sha256(body),
            "type_source": {"model": "lp64" if target == "linux" else "llp64", "declarations": records}}, body


def fragment(detail, body, mode):
    name = detail["function"]
    model = detail["type_source"]["model"]
    args = f"DataModel::{model}, Declarations::{name}"
    result = [
        f'    fn Declarations::{name} → List<Source::Text> {{ {lines(detail["type_source"]["declarations"])} }}',
        f"    fn Header::{name} → Source::Typedef::Header({args}) {{\n"
        f"        Source::Typedef::Header::mk(Source::Typedef::resolve({args}).get(Triv), Refl())\n    }}",
        source_text(name, body),
    ]
    env = f"Header::{name}.types()"
    if mode == "function":
        ty = "Function"
        local = detail.get("inline", False) if detail.get("storage") == "static" else None
        read = source_read(name, detail["imports"], header=env, local=local)
    else:
        ty, reader = (("Store::Procedure", "read_procedure") if mode == "procedure"
                      else ("Store::WordCopy::Plan", "WordCopy::read"))
        read = f'Source::{reader}({env}, b"{name}", Expanded::{name})'
    result.extend([f"    fn Reading::{name} → Option<{ty}> {{\n        {read}\n    }}",
                   f"    fn Imported::{name} → {ty} {{ Reading::{name}.get(Triv) }}",
                   f"    theorem Parsed::{name}: Reading::{name} = Some(Imported::{name}) {{ Refl() }}"])
    return result


def selected(path, job, target, std, name, receipt):
    """Get the target declaration and the exact bytes seen by GCC."""
    expanded = catalogue(path.resolve(), job, target, std, receipt, False, diagnostics=receipt)
    functions = {item["function"]: item for item in receipt.pop("definitions")}
    receipt["selection"] = {"reader": "GCC -aux-info and Heather", "function": name,
                            "main_definitions": len(functions)}
    detail, body = select(receipt, expanded, functions, name, target)
    return expanded, detail, body


def load(path, job, target, std, name, mode, contract, receipt, *, both=False):
    """Read one GCC expansion. All proposed programs come from the Heather reader."""
    if mode == "driver" or contract == "copy_find":
        raise Unsupported("the GCC catalogue reader does not select a driver's external prototypes")
    expanded, detail, body = selected(path, job, target, std, name, receipt)
    if contract:
        required = proof_mode(contract)
        if mode and mode != required:
            raise Unsupported(f"the {contract} proof needs the {required} reader")
        mode = required
    if not mode:
        mode = "procedure" if re.match(rb"(?:static\s+)?void\b", body) else "function"
    if mode == "procedure" and re.search(rb"\bmemcpy\s*\(", body):
        if contract and contract != "write_be32":
            raise Unsupported("the local word and memcpy rule only proves write_be32")
        mode = "word_copy"
    detail.update(mode=mode, imports=[], dependencies={})
    uses = ["std::core::option", "examples::c::source::typedef", "examples::c::source::read"]
    if mode != "function":
        uses.append("examples::c::store::word_copy")
    pieces = []
    if contract == "compressBound":
        callee = "compressBound_z"
        inner, source = select(receipt, expanded, functions, callee, target)
        inner.update(mode="function", imports=[])
        if not both:
            pieces.extend(fragment(inner, source, "function"))
        detail.update(imports=[callee], dependencies={callee: inner})
    if mode == "function" and (both or contract in ORDERS):
        import function_proof
        graph = function_proof.module(detail, expanded, target, contract)
        receipt.update(detail)
        return graph, expanded
    pieces.extend(fragment(detail, body, mode))
    graph = render("// GCC selected the definition. Heather computes the import from the quoted ranges.",
                   "\n".join(f"import {item};" for item in uses), pieces,
                   (contract, target, detail, body) if contract else None, namespace="C::Candidate")
    receipt.update(detail)
    return graph, expanded
