"""Propose instruction terms for register and memory forms of a worker tail jump."""

import re

from dequeue_assembly import before
from k1 import require
import lift_code
import notify_assembly
import owner_linked
import queue_assembly as asm

IMPORTS = """import examples::c::submit::machine;
import examples::c::tactic::jump;
import examples::c::object::targets;
import std::core::option;
import std::data::list::list;
import x86::Base::Address;
import x86::State::Regs;
import x86::Syntax::Instr;
import x86::Syntax::General;
import x86::Syntax::Operand;
import x86::Thread::Asm;
import x86::Thread::Calls;
import x86::Thread::Pieces;
import x86::Thread::View::{ View };
"""


def normalize(z):
    hint = z["hint"].removeprefix("rex.W ").lstrip()
    match = re.fullmatch(r"jmp\s+\*-0x([0-9a-f]+)\(%(r[a-z0-9]+)\)", hint)
    if match:
        slot = before(match[2], int(match[1], 16))
        return ("Instr::branch(Branch::jmpIndirect(Tracking::tracked, Size16Up::b64, "
                f"RegMem::mem({slot})))")
    return notify_assembly.normalize(z)


def steps(row, name="steps", shape=None):
    t = "Target::" + row["abi"]
    shape = shape or f"shape({t})"
    return f"""
    theorem {name}: Indirect::Leads({t}, {shape}, lines) {{
        λ own pc v a us => by c_jump(a)
    }}
"""


def object_module(name, rows):
    parts = [lift_code.imports(list(rows.values()))]
    for side, row in rows.items():
        parts.append(owner_linked.object_code(row, "Worker" + name + side, expose_bytes=True))
    return "\n".join(parts) + "\n"


def definition(row, label, namespace, source, parsed):
    require(all(normalize(z) for z in row["lines"]), "unrecognized worker instruction")
    terms = asm.code_blocks(row, label, normalize).replace("concat(", "Detach::concat(")
    return f"""
namespace {namespace} {{
{owner_linked.body(row, label)}

{terms}

{steps(row)}
    theorem path: Indirect::Executes(Target::{row['abi']}, shape(Target::{row['abi']}), lines) {{
        Indirect::execute(steps)
    }}

    theorem verified: Checked({source}, Target::{row['abi']}, body) {{
        Checked::mk({parsed},
            by c_indirect(Lift::{label}::{asm.symbol(row)}::checked, path, exact))
    }}
}}
"""


def machine(name, build, rows):
    parts = [IMPORTS, """import examples::c::detach::step;
import self::submit;
import self::objects;
"""]
    for side, row in rows.items():
        label = "Worker" + name + side
        ns = f"C::Object::Submit::Observed::{name}::{side}"
        src = f"Source::Submit::Observed::{build}"
        parts.append(definition(row, label, ns, src + "::source", src + "::parsed"))
    return "\n".join(parts)
