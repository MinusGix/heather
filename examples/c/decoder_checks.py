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
    return len(errors)
