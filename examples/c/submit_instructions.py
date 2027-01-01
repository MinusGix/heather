"""Give every submission path the same explicit instruction list.

Even a short prefix refers to the enclosing code. Leaving an instruction
outside that prefix as a call to the decoder pulls the decoder into the
replay of the path. The block equalities check all these proposals
against the ordinary decoder, including bytes beyond the current path.
"""

import re

import dequeue_assembly
from k1 import require
import metrics_assembly
from metrics_assembly import displacement
import notify_assembly
import queue_assembly as asm


def disp(z):
    m = re.search(r"(-?0x[0-9a-f]+)\(%rip\)", z["hint"])
    require(m, "expected a RIP-relative data access")
    return displacement(int(m[1], 0))


def normalize(z):
    op, args = (z["hint"].split() + [""])[:2]
    if op in {"mov", "cmpl"} and "(%rip)" in args:
        address = (f"Address(seg = Seg::ds, origin = AddrOrigin::rip, disp = {disp(z)}, "
                   "addressSize = Size16Up::b64)")
        src, dst = args.split(",")
        if op == "cmpl" and src == "$0x0":
            return ("Instr::arithmetic(Arithmetic::cmp(Size::b32, "
                    f"TwoOperands::mem({address}, RegImm::imm(bv(0, 32)))))")
        if op == "mov" and dst in ("%rax", "%eax"):
            return f"Asm::load(Size::b{64 if dst == '%rax' else 32}, Gpr::rax, {address})"
        if op == "mov" and src in ("%r12", "%rbx", "%rdi", "%rsi"):
            return f"Asm::store(Size::b64, {address}, Gpr::{src[1:]})"
    if (op, args) == ("test", "%eax,%eax") or op == "jne":
        return metrics_assembly.normalize(z)
    if op == "movq":
        if args == "%rax,%xmm1":
            return "Install::Machine::movq(Xmm::x1, Gpr::rax)"
        m = re.fullmatch(r"(-?0x[0-9a-f]+)\(%rip\),%xmm0", args)
        if m:
            d = displacement(int(m[1], 0))
            return ("Instr::simdMove(SimdMove::movFromInt(Encoding::legacy, Size16Up::b64, Xmm::x0.reg(), "
                    f"GprMem::mem(Address(seg = Seg::ds, origin = AddrOrigin::rip, disp = {d}, "
                    "addressSize = Size16Up::b64))))")
    if op == "punpcklqdq" and args == "%xmm1,%xmm0":
        return "Asm::punpck(Half::low, Lane::b64, Xmm::x0, Xmm::x1)"
    if op == "movups":
        return asm.normalize(z)
    if op == "push":
        return ("Instr::stack(StackInstr::push(Size16Up::b64, "
                f"RegMemImm::reg(Reg::low(Size::b64, {asm.operand(args)}))))")
    if op in {"pop", "ret"} or (op == "add" and args.endswith(",%rsp")):
        return metrics_assembly.normalize(z)
    if op in {"call", "jmp"}:
        raw = bytes.fromhex(z["bytes"])
        require(raw[0] in ((0xeb, 0xe9) if op == "jmp" else (0xe8,)), "expected a direct branch")
        d = int.from_bytes(raw[1:], "little", signed=True)
        return f"Asm::{op}({displacement(d)})"
    if op == "lea" and "(%rip)" in args:
        return dequeue_assembly.normalize(z)
    if op == "incl":
        return ("Instr::arithmetic(Arithmetic::unary(UnaryOp::inc, Size::b32, "
                f"Ndd::inPlace(RmwDest::mem(Lock::unlocked, {asm.operand(args)})), FlagEffect::set))")
    if args.count(",") == 1:
        src, dst = args.split(",")
        if op == "mov" and dst == "%eax" and src.startswith("$"):
            x = int(src[1:], 0)
            require(0 <= x < 2**32, "expected a 32-bit immediate")
            value = f"2^32 - {2**32 - x}" if x >= 2**31 else str(x)
            return f"Asm::movImm(Size::b32, Gpr::rax, {value})"
        if op == "sub" and dst == "%rsp":
            return f"Asm::aluImm(AluOp::sub, Size::b64, Gpr::rsp, {int(src[1:], 0)})"
        if op in {"movl", "movq"} and src.startswith("$") and asm.operand(dst):
            size = 32 if op == "movl" else 64
            return (f"Instr::move(Move::mov(Size::b{size}, TwoOperands::mem({asm.operand(dst)}, "
                    f"RegImm::imm(bv({int(src[1:], 0)}, {size})))))")
        if op == "addl" and src == "$0x1":
            return ("Instr::arithmetic(Arithmetic::alu(AluOp::add, Size::b32, "
                    f"Ndd::inPlace(RmwOperands::mem(Lock::unlocked, {asm.operand(dst)}, "
                    "RegImm::imm(bv(1, 32)))), FlagEffect::set))")
    return notify_assembly.normalize(z)
