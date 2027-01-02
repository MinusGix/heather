"""Propose registers, symbol locations and a system theorem. All of them are checked."""

import re

from compile_commands import Unsupported
import directory_proof
from expressions import PREFIX
from k1 import require
import lift_code
from record_x86 import LOW
from typedefs import lines

IMPORTS = """import examples::c::decode::cmov;
import examples::c::tactic::pick;
import examples::c::select::machine;
import x86::Base::Size;
import x86::State::Regs;
import x86::Syntax::Instr;
import x86::Syntax::General;
import x86::Syntax::Operand;
import x86::Thread::Asm;
"""

UNSIGNED = {"cmovb": "below", "cmovbe": "belowOrEqual", "cmovae": "aboveOrEqual", "cmova": "above"}
REGISTER = {**LOW, "eax": "rax"}


def instruction(line):
    hint = line["hint"]
    if hint == "ret":
        return "Asm::ret"
    match = re.fullmatch(r"(\w+)\s+%(\w+),\s*%(\w+)", hint)
    if not match:
        raise Unsupported(f"expected a register operation, got {hint}")
    op, src, dst = match.groups()
    width = 32 if src in REGISTER else 64
    require((dst in REGISTER) == (width == 32), f"mixed register sizes in {hint}")
    src, dst = REGISTER.get(src, src), REGISTER.get(dst, dst)
    if src not in REGISTER.values() or dst not in REGISTER.values():
        raise Unsupported(f"unexpected register in {hint}")
    if op in ("cmp", "mov"):
        return f"Asm::{op}(Size::b{width}, Gpr::{dst}, Gpr::{src})"
    if op in UNSIGNED and dst == "rax":
        return f"Select::move(Cond::{UNSIGNED[op]}, Size32Up::b{width}, Gpr::{src})"
    raise Unsupported(f"expected MOV, CMP or an unsigned CMOV to the result register, got {hint}")


def certificate(p):
    row = p.row
    space = f"C::Revision{p.index}"
    subject = f"{PREFIX}::Revision{p.index}Checked0::subject"
    table = directory_proof.for_object(row, p.binary)
    require(table is not None, "no checked directory reader for this object")
    obj = lift_code.unit(p.label, p.binary, [row], decode_block=True, directory=table, propose=instruction)
    label = f"C::Object::Lift::{p.label}::{lift_code.symbol(row)}"
    header = lines(p.info["type_source"]["declarations"])
    size, order = f"Size32Up::b{p.bits}", f"Select::Order::{p.contract}"
    start = row["offset"]
    proof = f"""
namespace {label} {{
    theorem trace: Select::Executes(abi, {size}, {order}, lines) {{ by c_pick }}

    theorem certified: Select::Certified(abi, {header}, {subject},
        object, {size}, {order}, site, {start}, features, lines) {{
        Select::Certified::mk(⟨{space}::Header::{row["name"]}, Refl()⟩, {space}::verified,
            ⟨Refl(), Refl()⟩, checked, trace)
    }}

    theorem returned: Select::InSystem(abi, {subject}, object, {size},
        {order}, {start}, {row["length"]}, features) {{
        certified.on_machine
    }}
}}
"""
    roots = [*p.info["obligations"]]
    roots.extend(f"{label}::{key}" for key in ["checked", "trace", "certified", "returned"])
    return (p.inputs, table.imports), p.definition + "\n" + obj + "\n" + proof, roots


def module(pairs):
    imports = [IMPORTS, lift_code.imports([p.row for p in pairs])]
    chunks, roots = [], []
    for p in pairs:
        uses, proof, claims = certificate(p)
        imports.extend(uses)
        roots.extend(claims)
        chunks.append(proof)
    return "\n".join(dict.fromkeys(imports)) + "\n" + "\n".join(chunks), roots
