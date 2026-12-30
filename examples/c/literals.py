"""Extract a proposed static string link. The certificate checks its object relocation and execution."""

import re

from check import bytes_term, literal
from linked_image import Image
from read import Unsupported, sha256, source_text

CHUNK = rb'"[\x20-\x21\x23-\x3e\x40-\x5b\x5d-\x7e]*"'
FUNCTION = re.compile(rb"const\s+char\s*\*\s*([A-Za-z_][A-Za-z0-9_]*)\s*\(\s*void\s*\)\s*"
                      rb"\{\s*return\b\s*((?:" + CHUNK + rb"\s*)+);\s*\}")
IMPORTS = """import examples::c::literal::file;
import std::core::option;
import std::data::list::list;
import x86::Thread::Encoded;"""


def observe(image, name, length, target):
    """Read the linked bytes from the file, using GNU objdump for the section map and symbol address."""
    linked = Image(image, target)
    pc = linked.address(name)
    start, code = linked.block(pc, 8, b"CODE")
    if code[:3] != b"\x48\x8d\x05" or code[7] != 0xc3:
        raise Unsupported("expected RIP-relative address calculation into RAX and return")
    dest = pc + 7 + int.from_bytes(code[3:7], "little", signed=True)
    if dest < pc + 7:
        raise Unsupported("the string rule currently needs a forward reference")
    offset, data = linked.block(dest, length, b"DATA")
    return {**linked.identity(), "entry": pc, "dest": dest,
            "instruction_offset": start, "data_offset": offset, "code": code.hex(), "data": data.hex()}


def terms(key, name, data, target, file, image, detail):
    """Propose the literal chunks and a relocated instruction. Never search for the expected string."""
    match = FUNCTION.fullmatch(data)
    if not match or match[1].decode() != name:
        raise Unsupported("expected one return of plain narrow literals")
    chunks = [part[1:-1] for part in re.findall(CHUNK, match[2])]
    obs = observe(image, name, sum(map(len, chunks)) + 1, target)
    detail.update(definition_sha256=sha256(data), link=obs)
    abi = "sysv" if target == "linux" else "windows"
    first, *more = (literal(part) for part in chunks)
    result = f"""namespace C::StringProof::{key} {{
{source_text("selected", data)}

    fn input → Literal::Input {{ Literal::Input::mk(b"{name}", Expanded::selected) }}

    fn definition → Literal::Definition {{
        Literal::Definition::mk(b"{name}", {first}, [{', '.join(more)}])
    }}

{bytes_term("object", file)}

    fn linked → Literal::Image {{
        Literal::Image::mk(Literal::Link::mk({obs['entry']}, {obs['dest']}),
            {literal(bytes.fromhex(obs['code']))}, {literal(bytes.fromhex(obs['data']))})
    }}

    theorem checked: Literal::Certificate(object, Object::Target::{abi}, input, definition, linked) {{
        Literal::issue(object, Object::Target::{abi}, input, definition, linked,
            Refl(), Refl(), Refl(), Refl(), Refl(), Code::encoded([], linked.link.code(), Refl()))
    }}
}}
"""
    return result, {"kind": "literal body", "theorem": f"C::StringProof::{key}::checked"}


def proposal(name, data, target, file, image, detail):
    body, claim = terms("selected", name, data, target, file, image, detail)
    return IMPORTS + "\n\n" + body, claim
