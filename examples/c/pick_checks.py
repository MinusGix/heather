"""Check the schedule proof separately from instruction decoding."""

from field_checks import refuses
from k1 import require


def exercise(tmp):
    # Keep the bytes out of this test. c_pick proves execution of the
    # instructions. decoder_checks tests what those bytes actually say.
    source = """import examples::c::tactic::pick;
import examples::c::decode::choice_tests;
import std::data::list::list;
import x86::Base::Size;
import x86::State::Regs;
import x86::Syntax::Operand;
import x86::Thread::Asm;
import x86::Thread::Placed;

namespace C::Select::Refuse {
"""
    cmp = "Asm::cmp(Size::b32, Gpr::rdi, Gpr::rsi)"
    mov = "Asm::mov(Size::b32, Gpr::rax, Gpr::rsi)"
    cmov = "move(Cond::belowOrEqual, Size32Up::b32, Gpr::rdi)"

    def block(a=cmp, b=mov, d=cmov, end="Asm::ret"):
        prefix = ", ".join(f"AsmLine::mk([], {i})" for i in [a, b, d])
        return f'[{prefix}, AsmLine::mk(b"\\xc3", {end})]'

    title = "Executes(Object::Target::sysv, Size32Up::b32, Order::minimum, "
    cases = {
        "model": title.replace("sysv", "windows") + "Decode::Choice::least)",
        "width": title.replace("b32", "b64") + "Decode::Choice::least)",
        "wrong_result": title.replace("minimum", "maximum") + "Decode::Choice::least)",
        "signed": title + block(d=cmov.replace("belowOrEqual", "lessOrEqual")) + ")",
        "flags": title + block(a=cmp.replace("rdi, Gpr::rsi", "rsi, Gpr::rdi")) + ")",
        "destination": title + block(b=mov.replace("rax", "rcx")) + ")",
        "fallback": title + block(b=mov.replace("rsi", "rdi")) + ")",
        "candidate": title + block(d=cmov.replace("rdi", "rsi")) + ")",
        "early_exit": title + block(a="Asm::ret") + ")",
        "fallthrough": title + block(end=cmp) + ")",
        "no_ret": title + "[])",
    }
    # A positive control for the constructed terms catches import or
    # elaboration errors in the test, even if all the bad goals fail.
    source += "    theorem right: " + title + block() + ") { by c_pick }\n"
    for name, statement in cases.items():
        source += f"    theorem {name}: {statement} {{ by c_pick }}\n"
    errors = refuses(tmp / "bad_pick.hthr", source + "}\n", cases,
                     "expected CMP, MOV and CMOV", "C::Select::Picks", marker="c_pick")
    for error in errors:
        require("there is no instance" in error or "expected CMP, MOV and CMOV" in error, error)
    return len(errors)
