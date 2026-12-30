"""Extract a proposed static string link. The certificate checks its object relocation and execution."""

import re

from check import bytes_term, literal
from read import Unsupported, invoke, sha256, source_text

CHUNK = rb'"[\x20-\x21\x23-\x3e\x40-\x5b\x5d-\x7e]*"'
FUNCTION = re.compile(rb"const\s+char\s*\*\s*([A-Za-z_][A-Za-z0-9_]*)\s*\(\s*void\s*\)\s*"
                      rb"\{\s*return\b\s*((?:" + CHUNK + rb"\s*)+);\s*\}")
IMPORTS = """import examples::c::literal::file;
import std::core::option;
import std::data::list::list;
import x86::Thread::Encoded;"""


def observe(image, name, length, target):
    """Read the linked bytes from the file, using GNU objdump for the section map and symbol address."""
    image = image.resolve()
    payload = image.read_bytes()
    table = invoke(["objdump", "-h", image])
    fmt = b"elf64-x86-64" if target == "linux" else b"pei-x86-64"
    if b"file format " + fmt + b"\n" not in table:
        raise Unsupported(f"wrong linked image format for {target}")
    sections = []
    lines = table.splitlines()
    for i, row in enumerate(lines[:-1]):
        cols = row.split()
        if len(cols) == 7 and cols[0].isdigit():
            size, addr, _, off = [int(x, 16) for x in cols[2:6]]
            sections.append((addr, addr + size, off, set(lines[i + 1].strip().split(b", "))))

    def block(pos, size, kind):
        locations = [(pos - lo + off, flags) for lo, hi, off, flags in sections
                     if lo <= pos and pos + size <= hi and b"ALLOC" in flags]
        if len(locations) != 1:
            raise Unsupported(f"no unique section at {pos:#x}")
        at, flags = locations[0]
        if not {b"CONTENTS", b"LOAD", b"READONLY", kind} <= flags or at + size > len(payload):
            raise Unsupported(f"unexpected linked section at {pos:#x}")
        return at, payload[at:at + size]

    dump = invoke(["objdump", "-d", "--disassemble=" + name, image])
    matches = re.findall(rb"^([0-9a-f]+) <" + re.escape(name.encode()) + rb">:", dump, re.M)
    if len(matches) != 1:
        raise Unsupported(f"expected one linked definition of {name}")
    pc = int(matches[0], 16)
    start, code = block(pc, 8, b"CODE")
    if code[:3] != b"\x48\x8d\x05" or code[7] != 0xc3:
        raise Unsupported("expected RIP-relative address calculation into RAX and return")
    dest = pc + 7 + int.from_bytes(code[3:7], "little", signed=True)
    if dest < pc + 7:
        raise Unsupported("the string rule currently needs a forward reference")
    offset, data = block(dest, length, b"DATA")
    if image.read_bytes() != payload:
        raise Unsupported("image changed during measurement")
    return {"image": str(image), "sha256": sha256(payload), "entry": pc, "dest": dest,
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
