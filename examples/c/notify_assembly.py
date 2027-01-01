"""Propose short instruction terms for the selected local request completion."""

import re

import lift_code
import owner_linked

import dequeue_assembly
from k1 import require
from owner_linked import pair
import queue_assembly as asm

IMPORTS = """import examples::c::notify::raw;
import examples::c::object::targets;
import examples::c::tactic::test;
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
    op, args = (hint.split() + [""])[:2]
    if op == "ret":
        return "Asm::ret"
    if op == "jmp" and args == "*%rax":
        return ("Instr::branch(Branch::jmpIndirect(Tracking::tracked, Size16Up::b64, "
                "RegMem::reg(Reg::low(Size::b64, Gpr::rax))))")
    if op == "decl":
        return ("Instr::arithmetic(Arithmetic::unary(UnaryOp::dec, Size::b32, "
                f"Ndd::inPlace(RmwDest::mem(Lock::unlocked, {asm.operand(args)})), FlagEffect::set))")
    if args.count(",") == 1:
        src, dst = args.split(",")
        if op == "subl" and src == "$0x1":
            return ("Instr::arithmetic(Arithmetic::alu(AluOp::sub, Size::b32, "
                    f"Ndd::inPlace(RmwOperands::mem(Lock::unlocked, {asm.operand(dst)}, "
                    "RegImm::imm(bv(1, 32)))), FlagEffect::set))")
        if op == "test":
            return f"Asm::test(Size::b64, {asm.operand(src)}, {asm.operand(dst)})"
        if op == "add" and src.startswith("$0x"):
            by = 2**64 - int(src[1:], 0)
            require(0 < by < 2**31, "expected a negative addend")
            return ("Instr::arithmetic(Arithmetic::alu(AluOp::add, Size::b64, "
                    f"Ndd::inPlace(RmwOperands::reg(Reg::low(Size::b64, {asm.operand(dst)}), "
                    f"RegMemImm::imm(bv({by}, 64).neg()))), FlagEffect::set))")
        ref = re.fullmatch(r"-0x([0-9a-f]+)\(%(r[a-z0-9]+)\)", src)
        if ref and op in ("mov", "lea"):
            a = dequeue_assembly.before(ref[2], int(ref[1], 16))
            if op == "mov":
                return f"Asm::load(Size::b64, {asm.operand(dst)}, {a})"
            return f"Instr::move(Move::lea(Size16Up::b64, {asm.operand(dst)}, {a}))"
    return dequeue_assembly.normalize(z)


def execution(row):
    t = "Target::" + row["abi"]
    skip = ("Inl(Skipped::mk(c_zero(z), HasReturned::mk(a.back, Refl(), Refl(), Refl(), a.call.up), "
            "Refl(), Refl()))")
    tail = "Inr(Tail::mk(c_nonzero(nz), " + ", ".join(["Refl()"] * 9) + "))"
    done = "λ z => " + pair(["a.pop", "a.lands", skip])
    call = "λ nz => " + pair(["a.low(c_nonzero(nz))", tail])
    path = pair(["a.read", "a.get", "a.put", "a.test", done, call])
    return f"""
    theorem path: Executes({t}, lines) {{
        λ own pc v p start a => Program::run(own := own, base := pc, lines := lines,
            p, [], Exit({t}, v), 0, v, start.trans(Linear::plus_zero(pc).symm),
            λ us => {path})
    }}
"""

def object_module(name, rows):
    parts = [lift_code.imports(list(rows.values()))]
    for side, row in rows.items():
        parts.append(owner_linked.object_code(row, "Completion" + name + side, expose_bytes=True))
    return "\n".join(parts) + "\n"


def definition(row, label, namespace, source, parsed):
    require(all(normalize(z) for z in row["lines"]), "unrecognized completion instruction")
    terms = asm.code_blocks(row, label, normalize).replace("concat(", "Detach::concat(")
    return f"""
namespace {namespace} {{
{owner_linked.body(row, label)}

{terms}

{execution(row)}

    theorem verified: Checked({source}, Target::{row['abi']}, body) {{
        by c_completion({parsed},
            Lift::{label}::{asm.symbol(row)}::checked, path, exact)
    }}
}}
"""


def machine(name, build, rows):
    """Both sites use the unmodified request handler inside their own object."""
    parts = [IMPORTS, """import examples::c::tactic::completion;
import examples::c::detach::step;
import self::notify;
import self::objects;
"""]
    for side, row in rows.items():
        label = "Completion" + name + side
        ns = f"C::Object::Notify::Observed::{name}::{side}"
        src = f"Source::Notify::Observed::{build}"
        parts.append(definition(row, label, ns, src + "::source", src + "::parsed"))
    return "\n".join(parts)
