"""Propose typed update order and machine instructions for a register-only leaf.

Every term here is a hint. Code::RightWith checks decoding, c_issue checks
the instruction path and c_schedule checks the order and field assignments.
"""

from dataclasses import dataclass
import re

from k1 import require
import lift_input
import queue_assembly
from record_proof import fields, symbol

REGS = {
    "sysv": ("rdi", "rsi", "rdx", "rcx", "r8", "r9"),
    "windows": ("rcx", "rdx", "r8", "r9"),
}
LOW = {"edi": "rdi", "esi": "rsi", "edx": "rdx", "ecx": "rcx", "r8d": "r8", "r9d": "r9"}
POINTER = {"callback", "opaque", "pointer"}
WIDTH = {"l": 4, "q": 8}
ADDRESS = re.compile(r"(0x[0-9a-f]+)?\(%([a-z0-9]+)\)")


def function(path, header):
    return returning(path, header.name, header.local)


def returning(path, name, local):
    """Use ELF st_size. COFF has only an upper bound, so stop at RET."""
    row, data = lift_input.read(path, name)
    binding = "local" if local else "external"
    require(row["binding"] == binding, f"expected {binding} linkage for {name}")
    if row["extent"] == "bounded interval" and row["abi"] == "windows":
        for line in row["lines"]:
            if line["hint"] == "ret":
                n = line["offset"] + len(bytes.fromhex(line["bytes"]))
                if n != row["length"]:
                    row, again = lift_input.read(path, name, length=n)
                    require(again == data, "object changed while checking the COFF extent")
                break
    require(row["lines"] and row["lines"][-1]["hint"] == "ret", "expected a final ret")
    return row, data


@dataclass(frozen=True)
class Update:
    op: str
    base: str
    at: int
    width: int
    # The source operand is a register, an immediate, or absent on INC/DEC.
    value: str | int | None

    def instruction(self):
        size = f"Size::b{self.width * 8}"
        addr = f"Asm::after(Gpr::{self.base}, {self.at})"
        if self.op in ("inc", "dec"):
            return (f"Instr::arithmetic(Arithmetic::unary(UnaryOp::{self.op}, {size}, "
                    f"Ndd::inPlace(RmwDest::mem(Lock::unlocked, {addr})), FlagEffect::set))")
        if isinstance(self.value, str):
            return f"Asm::store({size}, {addr}, Gpr::{self.value})"
        arg = f"RegImm::imm(bv({self.value}, {self.width * 8}))"
        if self.op in ("add", "sub"):
            return (f"Instr::arithmetic(Arithmetic::alu(AluOp::{self.op}, {size}, "
                    f"Ndd::inPlace(RmwOperands::mem(Lock::unlocked, {addr}, {arg})), FlagEffect::set))")
        return f"Instr::move(Move::mov({size}, TwoOperands::mem({addr}, {arg})))"

    def machine(self):
        addr = f"Act::moved(v.gpr.{self.base}, bv({self.at}, 64))"
        if self.op != "mov":
            up = "true" if self.op in ("inc", "add") else "false"
            return f"Effect::Update::adjust({addr}, {self.width}, {up})"
        value = self.value
        if isinstance(value, str):
            value = f"v.gpr.{value}" + (".resize(32)" if self.width == 4 else "")
        return f"Effect::Update::write(Effect::Put::mk({addr}, {self.width}, {value}))"

    def action(self, params, records):
        key, (role, tag) = params[self.base]
        require(role == "pointer", f"destination {key} is not a record pointer")
        addr = f"Store::offset(a.base({symbol(key)}), {self.at})"
        if self.op != "mov":
            up = "true" if self.op in ("inc", "add") else "false"
            return f"Store::Writes::bump({addr}, {self.width}, {up})"
        kind = [ty[0] for _, at, ty in fields(records, tag) if at == self.at]
        require(len(kind) == 1, f"no unique field at offset {self.at} from {key}")
        pointer = kind[0] in POINTER
        if isinstance(self.value, str):
            arg, (ty, _) = params[self.value]
            k = symbol(arg)
            if pointer:
                rhs = f"Some(a.base({k}))" if ty == "pointer" else f"a.pointer({k})"
            else:
                rhs = f"a.words({k}).resize({self.width * 8})"
        else:
            require(not pointer or self.value == 0, "non-null pointer immediate")
            rhs = "None" if pointer else self.value
        put = f"ptr({addr}, {rhs})" if pointer else f"word({addr}, {self.width}, {rhs})"
        return f"Store::Writes::set(Store::Writes::{put})"


def update(hint):
    op, *args = hint.split()
    require(len(args) == 1, f"unexpected instruction {hint}")
    value, _, dst = args[0].rpartition(",")
    addr = ADDRESS.fullmatch(dst)
    require(addr, f"expected an argument-relative store at {hint}")
    at, base = int(addr[1] or "0", 0), addr[2]
    if op == "mov" and value.startswith("%"):
        reg = value[1:]
        return Update(op, base, at, 4 if reg in LOW else 8, LOW.get(reg, reg))
    require(op[-1] in WIDTH, f"unsupported instruction {hint}")
    op, n = op[:-1], WIDTH[op[-1]]
    if op in ("inc", "dec") and not value:
        return Update(op, base, at, n, None)
    require(re.fullmatch(r"\$0x[0-9a-f]+", value), f"expected an immediate at {hint}")
    x = int(value[1:], 0)
    require((op in ("add", "sub") and x == 1) or (op == "mov" and x < 2**31),
            f"unsupported immediate or operation at {hint}")
    return Update(op, base, at, n, x)


def has_readers(row):
    """Choose a proof method. Both methods check the same Code::RightWith claim."""
    def covered(raw):
        if raw == b"\xc3":
            return True
        # MOVQ and PUNPCKLQDQ between registers.
        if raw[:-1] in (b"\x66\x48\x0f\x6e", b"\x66\x0f\x6c"):
            return raw[-1] >= 0xc0
        # Register MOV stores, including extended argument registers.
        mov = raw[1:] if raw and raw[0] & 0xf2 == 0x40 else raw
        if mov.startswith(b"\x89") and len(mov) in (2, 3, 6):
            return mov[1] >> 6 == {2: 0, 3: 1, 6: 2}[len(mov)] and mov[1] & 7 not in (4, 5)
        if raw[:2] == b"\x0f\x11" and len(raw) in (3, 4):
            return raw[2] >> 6 == len(raw) - 3 and raw[2] & 7 not in (4, 5)
        body = raw[1:] if raw[:1] in (b"\x41", b"\x48", b"\x49") else raw
        if len(body) < 2:
            return False
        op, m = body[:2]
        mode, digit = m >> 6, (m >> 3) & 7
        if mode > 2 or m & 7 in (4, 5):
            return False
        # C7 /0 imm32, FF /0 or /1, 83 /0 or /5 imm8.
        extra = len(body) - 2 - (0, 1, 4)[mode]
        return ((op == 0xc7 and digit == 0 and extra == 4)
                or (op == 0xff and digit in (0, 1) and extra == 0)
                or (op == 0x83 and digit in (0, 5) and extra == 1))

    return all(covered(bytes.fromhex(z["bytes"])) for z in row["lines"])


def double(lines):
    """GCC can store the same word twice with one unaligned vector store."""
    parts = [line["hint"].split() for line in lines]
    require(len(lines) == 3 and all(len(p) == 2 for p in parts), "expected a three-instruction vector store")
    (load, source), unpack, (store, destination) = parts
    reg = re.fullmatch(r"%([a-z0-9]+),%xmm0", source)
    src, _, dst = destination.partition(",")
    addr = ADDRESS.fullmatch(dst)
    require(load == "movq" and reg and unpack == ["punpcklqdq", "%xmm0,%xmm0"]
            and store == "movups" and src == "%xmm0" and addr, "unsupported vector sequence")
    base, at = addr[2], int(addr[1] or "0", 0)
    return [Update("mov", base, at + i, 8, reg[1]) for i in (0, 8)]


def instructions(row, ops):
    lines = row["lines"][:-1]
    if row["features"]:
        proposed = [queue_assembly.normalize(line) for line in lines]
        require(all(proposed), "unsupported vector instruction")
    else:
        proposed = [u.instruction() for u in ops]
    return {line["offset"]: term for line, term in zip(lines, proposed, strict=True)}


def proposal(row, info):
    regs = REGS[row["abi"]]
    require(len(info["params"]) <= len(regs), "expected register arguments only")
    params = dict(zip(regs, info["params"]))
    lines = row["lines"][:-1]
    ops = double(lines) if row["features"] else [update(line["hint"]) for line in lines]
    for u in ops:
        require(u.base in params and (not isinstance(u.value, str) or u.value in params),
                f"expected argument registers in {u}")
    require(ops, "expected at least one field update")
    order = [u.action(params, info["records"]) for u in ops]
    used = {reg for u in ops for reg in (u.base, u.value) if isinstance(reg, str)}
    arguments = [i for i, reg in enumerate(regs) if reg in used]
    return ops, order, arguments
