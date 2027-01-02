"""Check fast x86 decoding at the point a caller supplies the bytes."""

from field_checks import refuses
from k1 import require


def store(base="rdi", offset=0, source="rdi", width=64):
    return f"Asm::store(Size::b{width}, Asm::after(Gpr::{base}, {offset}), Gpr::{source})"


# Include both false results and valid instructions outside the tactic.
# For a mode mismatch the other fields match the requested instruction.
CLAIMS = {
    "backwards": ("39f7", "Asm::cmp(Size::b32, Gpr::rsi, Gpr::rdi)"),
    "compare_wide": ("4839ca", "Asm::cmp(Size::b32, Gpr::rdx, Gpr::rcx)"),
    "compare_memory": ("3937", "Asm::cmp(Size::b32, Gpr::rdi, Gpr::rsi)"),
    "compare_spare": ("39f700", "Asm::cmp(Size::b32, Gpr::rdi, Gpr::rsi)"),
    "tail_is_call": ("e91e000000", "Asm::call(bv(30, 64))"),
    "call_is_tail": ("e817000000", "Asm::jmp(bv(23, 64))"),
    "next_pc": ("e817000000", "Asm::call(bv(28, 64))"),
    "short_call": ("e8170000", "Asm::call(bv(23, 64))"),
    "extra_jump": ("e91e00000000", "Asm::jmp(bv(30, 64))"),
    "unsigned_delta": ("e800ffffff", "Asm::call(bv(0xffffff00, 64))"),
    "save_wrong": ("53", "Instr::stack(Scalar::push(Size16Up::b64, Reg::low(Size::b64, Gpr::rsi)))"),
    "restore_wrong": ("5e", "Instr::stack(Scalar::pop(Size16Up::b64, Reg::low(Size::b64, Gpr::rbx)))"),
    "save_is_pop": ("53", "Instr::stack(Scalar::pop(Size16Up::b64, Reg::low(Size::b64, Gpr::rbx)))"),
    "override": ("6653", "Instr::stack(Scalar::push(Size16Up::b64, Reg::low(Size::b64, Gpr::rbx)))"),
    "wrong_byte": ("c2", "Asm::ret"),
    "extra_byte": ("c390", "Asm::ret"),
    "truncated": ("48897f", store()),
    "spare": ("48893f00", store()),
    "sib": ("48893c", store("rsp")),
    "relative": ("48893d", store("rbp")),
    "reg_backwards": ("4889d3", "Asm::mov(Size::b64, Gpr::rdx, Gpr::rbx)"),
    "reg_width": ("4889d3", "Asm::mov(Size::b32, Gpr::rbx, Gpr::rdx)"),
    "reg_extension": ("4c89c3", "Asm::mov(Size::b64, Gpr::rbx, Gpr::rax)"),
    "reg_extra": ("4c89c300", "Asm::mov(Size::b64, Gpr::rbx, Gpr::r8)"),
    "reg_spill": ("488913", "Asm::mov(Size::b64, Gpr::rbx, Gpr::rdx)"),
    "reg_sign": ("83c480", "Asm::aluImm(AluOp::add, Size::b32, Gpr::rsp, 128)"),
    "reg_digit": ("4883ec20", "Asm::aluImm(AluOp::add, Size::b64, Gpr::rsp, 32)"),
    "reg_reserve": ("4883ec20", "Asm::aluImm(AluOp::sub, Size::b64, Gpr::rsp, 40)"),
    "reg_update_high": ("4983e908", "Asm::aluImm(AluOp::sub, Size::b64, Gpr::rcx, 8)"),
    "reg_operand": ("48832c2420", "Asm::aluImm(AluOp::sub, Size::b64, Gpr::rsp, 32)"),
    "register": ("4889ff", store()),
    "zero_extended": ("48897ff8", store(offset=248)),
    "changed_base": ("48893f", store("rcx")),
    "changed_source": ("48893f", store(source="rcx")),
    "changed_distance": ("48897f08", store(offset=16)),
    "wrong_width": ("48893f", store(width=32)),
    "wrong_rex": ("49893f", store()),
    "legacy_width": ("8937", store(source="rsi")),
    "lost_r": ("44894104", store("rcx", 4, "rax", 32)),
    "lost_b": ("45894810", store("rax", 16, "r9", 32)),
    "swapped_extended": ("4d8908", store("r9", 0, "r8")),
    "changed_w": ("4c894908", store("rcx", 8, "r9", 32)),
    "reg_mode": ("4589c8", store("r8", 0, "r9", 32)),
    "wrong_far": ("48899788000000", store("rdi", 128, "rdx")),
    "far_sign": ("4d8988fcfeffff", store("r8", 4294967036, "r9")),
    "far_short": ("488997880000", store("rdi", 136, "rdx")),
    "far_extra": ("4889978800000000", store("rdi", 136, "rdx")),
    "short_as_far": ("48895720000000", store("rdi", 32, "rdx")),
    "far_as_short": ("48899720", store("rdi", 32, "rdx")),
    "load": ("488b3f", store()),
    "segment": ("48897d08", store("rbp", 8)),
    # Group opcode, /digit, operand width, displacement and literal.
    "call_digit": ("ff17", "Changes::bump(UnaryOp::inc, Size::b32, Gpr::rdi, 0)"),
    "lost_high_base": ("4183680c01", "Changes::add(AluOp::sub, Size::b32, Gpr::rax, 12, 1)"),
    "wrong_high_width": ("41ff480c", "Changes::bump(UnaryOp::dec, Size::b64, Gpr::r8, 12)"),
    "high_wrong_digit": ("4183480c01", "Changes::add(AluOp::sub, Size::b32, Gpr::r8, 12, 1)"),
    "high_sib": ("49ff0424", "Changes::bump(UnaryOp::inc, Size::b64, Gpr::r12, 0)"),
    "far_increment": ("49ff8088000000", "Changes::bump(UnaryOp::inc, Size::b64, Gpr::r8, 128)"),
    "far_missing": ("4183a888000007", "Changes::add(AluOp::sub, Size::b32, Gpr::r8, 136, 7)"),
    "far_spare": ("4183a8880000000007", "Changes::add(AluOp::sub, Size::b32, Gpr::r8, 136, 7)"),
    "far_swapped": ("4183a80700000008", "Changes::add(AluOp::sub, Size::b32, Gpr::r8, 8, 7)"),
    "far_value": ("49c78188000000ff010000", "Changes::write(Size::b64, Gpr::r9, 136, 255)"),
    "far_dest": ("49c78188000000ff010000", "Changes::write(Size::b64, Gpr::r9, 511, 136)"),
    "wrong_update": ("ff0f", "Changes::bump(UnaryOp::inc, Size::b32, Gpr::rdi, 0)"),
    "wrong_counter": ("48ff4708", "Changes::bump(UnaryOp::inc, Size::b32, Gpr::rdi, 8)"),
    "extra_inc": ("ff0701", "Changes::bump(UnaryOp::inc, Size::b32, Gpr::rdi, 0)"),
    "locked": ("f0ff07", "Changes::bump(UnaryOp::inc, Size::b32, Gpr::rdi, 0)"),
    "add_digit": ("830f01", "Changes::add(AluOp::add, Size::b32, Gpr::rdi, 0, 1)"),
    "subtraction": ("832f01", "Changes::add(AluOp::add, Size::b32, Gpr::rdi, 0, 1)"),
    "byte_sign": ("48830780", "Changes::add(AluOp::add, Size::b64, Gpr::rdi, 0, 128)"),
    "short_add": ("834708", "Changes::add(AluOp::add, Size::b32, Gpr::rdi, 8, 1)"),
    "wrong_count": ("83470802", "Changes::add(AluOp::add, Size::b32, Gpr::rdi, 8, 1)"),
    "mov_digit": ("c70f07000000", "Changes::write(Size::b32, Gpr::rdi, 0, 7)"),
    "mov_mode": ("c74707000000", "Changes::write(Size::b32, Gpr::rdi, 0, 7)"),
    "word_sign": ("48c707ffffffff", "Changes::write(Size::b64, Gpr::rdi, 0, 0xffffffff)"),
    "endianness": ("c74104ff010000", "Changes::write(Size::b32, Gpr::rcx, 4, 0xff01)"),
    "word_width": ("c70707000000", "Changes::write(Size::b64, Gpr::rdi, 0, 7)"),
    "short_mov": ("c707070000", "Changes::write(Size::b32, Gpr::rdi, 0, 7)"),
    "wrong_literal": ("48c7471000000000", "Changes::write(Size::b64, Gpr::rdi, 16, 1)"),
}


FEATURE_CLAIMS = {
    "needs_cmov": ("[]", "0f42c6", "Choice::move(Cond::below, Size16Up::b32, Gpr::rsi)"),
    "signed_test": ("[Feature::cmov]", "0f42c6", "Choice::move(Cond::less, Size16Up::b32, Gpr::rsi)"),
    "tie_policy": ("[Feature::cmov]", "0f46c7", "Choice::move(Cond::below, Size16Up::b32, Gpr::rdi)"),
    "direction": ("[Feature::cmov]", "0f47d0", "Choice::move(Cond::above, Size16Up::b32, Gpr::rdx)"),
    "wide": ("[Feature::cmov]", "480f47c2", "Choice::move(Cond::above, Size16Up::b32, Gpr::rdx)"),
    "upper": ("[Feature::cmov]", "490f43c2", "Choice::move(Cond::aboveOrEqual, Size16Up::b64, Gpr::rdx)"),
    "memory": ("[Feature::cmov]", "0f4206", "Choice::move(Cond::below, Size16Up::b32, Gpr::rsi)"),
    "spare": ("[Feature::cmov]", "0f42c600", "Choice::move(Cond::below, Size16Up::b32, Gpr::rsi)"),
    # The same register/memory bytes already accepted in sse_tests.hthr.
    "needs_sse2": ("[Feature::sse]", "66480f6ec1", "from_int(Xmm::x0, Gpr::rcx)"),
    "needs_unpack": ("[Feature::sse]", "660f6cc0", "Asm::punpck(Half::low, Lane::b64, Xmm::x0, Xmm::x0)"),
    "needs_sse": ("[Feature::sse2]", "0f1101", "store(Gpr::rcx, 0, Xmm::x0)"),
    "wrong_half": ("features", "660f6cc0", "Asm::punpck(Half::high, Lane::b64, Xmm::x0, Xmm::x0)"),
    "wrong_lane": ("features", "660f6cc0", "Asm::punpck(Half::low, Lane::b32, Xmm::x0, Xmm::x0)"),
    "wrong_xmm": ("features", "660f6cca", "Asm::punpck(Half::low, Lane::b64, Xmm::x1, Xmm::x1)"),
    "wrong_input": ("features", "66480f6ec7", "from_int(Xmm::x0, Gpr::rcx)"),
    "no_rex": ("features", "660f6ec7", "from_int(Xmm::x0, Gpr::rdi)"),
    "base": ("features", "0f1107", "store(Gpr::rcx, 0, Xmm::x0)"),
    "moved": ("features", "0f115120", "store(Gpr::rcx, 16, Xmm::x2)"),
    "wrong_value": ("features", "0f115120", "store(Gpr::rcx, 32, Xmm::x0)"),
    "short": ("features", "0f1151", "store(Gpr::rcx, 0, Xmm::x2)"),
    "not_memory": ("features", "0f11c1", "store(Gpr::rcx, 0, Xmm::x0)"),
    "not_register": ("features", "66480f6e01", "from_int(Xmm::x0, Gpr::rcx)"),
}


def feature_checks(tmp):
    text = """import examples::c::decode::sse;
import examples::c::decode::sse_tests;
import examples::c::decode::cmov;
import examples::c::decode::choice_tests;
import x86::Base::Size;
import std::data::list::list;
import x86::Config::Feature;
import x86::State::Regs;
import x86::Syntax::Operand;
import x86::Syntax::Simd;
import x86::Thread::Asm;
import x86::Thread::Fetch;
import x86::Thread::Placed;
import x86::Thread::Vecs;

namespace C::Decode::Vectors::Refuse {
"""
    for name, (features, data, claim) in FEATURE_CLAIMS.items():
        encoded = "".join(f"\\x{b:02x}" for b in bytes.fromhex(data))
        text += (f'    theorem {name}: AsmLine::RightWith({features}, AsmLine::mk(b"{encoded}", {claim})) '
                 '{ by c_decode_with }\n')
    text += "    theorem missing: Code::RightWith([Feature::sse2], code) { by c_decode_block }\n}\n"
    errors = refuses(tmp / "bad_feature.hthr", text, [*FEATURE_CLAIMS, "missing"], marker="c_decode_with")
    for error in errors:
        require("there is no instance" in error, error)
    return len(errors)


def exercise(tmp):
    text = """import examples::c::decode::block;
import examples::c::decode::change_tests;
import examples::c::decode::compare;
import x86::Syntax::Instr;
import x86::Syntax::Operand;
import x86::Syntax::General;
import x86::Base::Bits;
import x86::Base::Size;
import x86::State::Regs;
import x86::Thread::Asm;
import x86::Thread::Fetch;
import x86::Thread::Placed;

namespace C::Decode::Refuse {
"""
    for name, (data, claim) in CLAIMS.items():
        encoded = "".join(f"\\x{b:02x}" for b in bytes.fromhex(data))
        text += (f'    theorem {name}: AsmLine::Right(AsmLine::mk(b"{encoded}", {claim})) '
                 '{ by c_decode }\n')
    errors = refuses(tmp / "bad_decode.hthr", text + "}\n", list(CLAIMS), marker="c_decode")
    for error in errors:
        require("there is no instance" in error, error)
    return len(errors) + feature_checks(tmp)
