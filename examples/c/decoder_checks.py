"""Check fast x86 decoding at the point a caller supplies the bytes."""

from field_checks import refuses
from k1 import require


def store(base="rdi", offset=0, source="rdi"):
    return f"Asm::store(Size::b64, Asm::after(Gpr::{base}, {offset}), Gpr::{source})"


# Include both false results and valid instructions outside the tactic.
# For a mode mismatch the other fields match the requested instruction.
CLAIMS = {
    "wrong_byte": ("c2", "Asm::ret"),
    "extra_byte": ("c390", "Asm::ret"),
    "truncated": ("48897f", store()),
    "spare": ("48893f00", store()),
    "sib": ("48893c", store("rsp")),
    "relative": ("48893d", store("rbp")),
    "register": ("4889ff", store()),
    "zero_extended": ("48897ff8", store(offset=248)),
    "changed_base": ("48893f", store("rcx")),
    "changed_source": ("48893f", store(source="rcx")),
    "changed_distance": ("48897f08", store(offset=16)),
    "wrong_width": ("48893f", store().replace("b64", "b32")),
    "wrong_rex": ("49893f", store()),
    "load": ("488b3f", store()),
    "segment": ("48897d08", store("rbp", 8)),
}


VECTOR_CLAIMS = {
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


def vectors(tmp):
    text = """import examples::c::decode::sse;
import examples::c::decode::sse_tests;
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
    for name, (features, data, claim) in VECTOR_CLAIMS.items():
        encoded = "".join(f"\\x{b:02x}" for b in bytes.fromhex(data))
        text += (f'    theorem {name}: AsmLine::RightWith({features}, AsmLine::mk(b"{encoded}", {claim})) '
                 '{ by c_decode_with }\n')
    text += "    theorem missing: Code::RightWith([Feature::sse2], code) { by c_decode_block }\n}\n"
    errors = refuses(tmp / "bad_vector.hthr", text, [*VECTOR_CLAIMS, "missing"], marker="c_decode_with")
    for error in errors:
        require("there is no instance" in error, error)
    return len(errors)


def exercise(tmp):
    text = """import examples::c::decode::rules;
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
    return len(errors) + vectors(tmp)
