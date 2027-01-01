"""Propose calling contracts for ordinary x86-64 library symbols.

Use instruction boundaries and address expressions as hints. Heather
checks the actual file, decodes the instructions and runs a symbolic call.
No claim about the function result is part of this contract.
"""

from dataclasses import dataclass
import re

from check import bytes_term, literal
from compile_commands import Unsupported
import object_tables
from read import invoke


@dataclass(frozen=True)
class Shape:
    lines: tuple[bytes, ...]
    delta: int
    size: int
    cmov: bool = False
    write: str | int | None = None

    @property
    def data(self):
        return b"".join(self.lines)


def hints(path):
    out = invoke(["objdump", "-drw", "-j", ".text", path.resolve()])
    result = {}
    for line in out.decode("ascii", errors="replace").splitlines():
        match = re.match(r"\s*([0-9a-f]+):\s*((?:[0-9a-f]{2} )+)\s*(.*)", line)
        if match:
            address = int(match[1], 16)
            if address in result:
                raise Unsupported("ambiguous instruction offset")
            result[address] = bytes.fromhex(match[2]), match[3].strip()
    return result


def read_width(op, operands):
    if op in ("movzbl", "movsbl", "testb", "cmpb", "movzbq", "movsbq"):
        return 1
    if op in ("movzwl", "movswl", "testw", "cmpw", "movzwq", "movswq"):
        return 2
    if op in ("movslq", "testl", "cmpl"):
        return 4
    if op in ("testq", "cmpq"):
        return 8
    if op in ("mov", "and", "or", "xor", "cmp", "test", "sub", "add"):
        # AT&T syntax can put the memory operand second on CMP and
        # TEST. Neither writes its destination.
        reg = re.search(r",%([a-z0-9]+)$", operands)
        if not reg and op in ("cmp", "test"):
            reg = re.match(r"%([a-z0-9]+),", operands)
        if reg:
            for size, pattern in ((1, r"[abcd][lh]|[sd]il|[bs]pl|r\d+b"),
                                  (2, r"[abcd]x|[sd]i|[bs]p|r\d+w"),
                                  (4, r"e([abcd]x|[sd]i|[bs]p)|r\d+d"),
                                  (8, r"r([abcd]x|[sd]i|[bs]p|\d+)")):
                if re.fullmatch(pattern, reg[1]):
                    return size
    raise Unsupported("other memory operand")


def store(op, operands, pointer, source):
    """Try a store of the second word or an immediate to the first argument."""
    found = re.fullmatch(r"(%" + source + r"|\$0x[0-9a-f]+),(0x[0-9a-f]+)?\(%" + pointer + r"\)", operands)
    if not found:
        return None
    offset = int(found[2] or "0", 16)
    if op == "mov" and found[1] == "%" + source:
        return offset, 8, source
    sizes = {"movb": 1, "movw": 2, "movl": 4, "movq": 8}
    if op in sizes and found[1].startswith("$"):
        return offset, sizes[op], int(found[1][1:], 16)
    return None


def candidate(disassembly, abi, start, size, *, limit=32):
    if not size:
        raise Unsupported("no symbol size")
    pointer = "rdi" if abi == "sysv" else "rcx"
    end = start + size
    lines, delta, width = [], 0, 0
    cmov = False
    write = None
    pc = start
    while pc < end:
        if pc not in disassembly:
            raise Unsupported("missing instruction")
        raw, desc = disassembly[pc]
        pc += len(raw)
        lines.append(raw)
        if len(lines) > limit:
            raise Unsupported("longer path")
        if "R_X86_64" in desc or "IMAGE_REL_AMD64" in desc:
            raise Unsupported("relocation in function")
        parts = desc.split(maxsplit=1)
        op = parts[0] if parts else ""
        if op == "ret" and (pc == end or (pc < end and abi == "windows")):
            return Shape(tuple(lines), delta, width, cmov, write)
        cmov |= op.startswith("cmov")
        if op.startswith(("j", "call", "ret", "loop", "sys", "ud", "rep")):
            raise Unsupported("control flow")
        if op.startswith(("push", "pop", "leave", "enter", "div", "idiv")):
            raise Unsupported("stack or division")
        if pc > end or not op:
            raise Unsupported("incomplete instruction")
        if "(" in desc and op != "lea":
            if width or len(parts) != 2:
                raise Unsupported("several data accesses")
            instruction = store(op, parts[1], pointer, "rsi" if abi == "sysv" else "rdx")
            if instruction and len(lines) == 1:
                delta, width, write = instruction
                continue
            prefix = r"(?:(?:\$[^,]+|%[a-z0-9]+),)?" if op in ("cmp", "test") else r"(?:\$[^,]+,)?"
            field = re.fullmatch(prefix + r"(0x[0-9a-f]+)?\(%" + pointer + r"\)(?:,%[a-z0-9]+)?", parts[1])
            if not field:
                raise Unsupported("other address or store")
            delta = int(field[1] or "0", 16)
            width = read_width(op, parts[1])
    raise Unsupported("no return")


IMPORTS = """// Each run has to typecheck for a symbolic initial state.
import examples::c::frame::machine;
import examples::c::frame::immediate;
import examples::c::object::directory;
import std::core::option;
import std::data::bytes;
import std::data::list::list;
import std::data::list::window;
import x86::Thread::Decoded;
import x86::Thread::Encoded;
import x86::Thread::Fetch;
import x86::Thread::Pieces;
import x86::State::Regs;
import x86::Syntax::General;
import x86::Thread::View::{ View };
import x86::Thread::Steps::{ Eventually };
"""


def setter(name, plan, extra):
    value = (f"v.gpr.{plan.write}" if isinstance(plan.write, str) else f"bv({plan.write}, {8 * plan.size})")
    return f"""    fn value(v: View) → Bits(8 * input.size) {{ {value} }}

    theorem returns: (own: Rights) → (v: View) → Program(own, v.rip, code) →
        Called(own, v) → own.Writes(input.block(abi, v)) → input.block(abi, v).Apart(v.top()) →
        Eventually(own, input.Written(abi, v, value(v)), v)
    {{
        λ own v p g field apart => Program::run(own := own, base := v.rip, lines := code, p,
            [], input.Written(abi, v, value(v)), 0, v, Linear::plus_zero(v.rip).symm, λ us =>
                (Rights::writing(input.block(abi, v).start, {plan.size}, field),
                    (Rights::reading(v.gpr.rsp, 8, g.readable),
                        (input.landing(abi, v, value(v), apart, g.lands),
                            Input::Written::mk(HasReturned::mk(input.back(abi, v, value(v), apart),
                                Refl(), Refl(), Refl(), g.up), Refl(), Refl(), {extra})))))
    }}

    theorem accepted: Setter(abi, object, b"{name}", input, value, code) {{
        Setter::mk(present, decoded, le_of_leb(Refl()), returns)
    }}
}}"""


def immediate(i, name, offset, plan, abi):
    """The disassembly suggests a value. Decoding must independently agree, including sign extension."""
    if not 0 <= plan.write < 2**64:
        raise Unsupported("store outside the 64-bit range")
    return f"""namespace Entry{i} {{
    fn input → Input {{ Immediate::input({plan.delta}) }}
    fn value(v: View) → Linear {{ bv({plan.write}, 64) }}
    fn store → List<Byte> {{ {literal(plan.lines[0])} }}
    fn code → Code {{ Immediate::code(abi, {plan.delta}, bv({plan.write}, 64), store) }}

{object_tables.leaf(name, offset, "code.bytes()", shared_coff=abi == "windows")}

    theorem decoded: Code::RightWith(input.features, code) {{
        Code::right_with([], code, Code::decoded(code, Refl(), λ _ _ => Refl(), λ _ _ => Refl()))
    }}

    theorem steps: Setter::Leads(abi, input, value, code) {{
        Immediate::leads(abi, {plan.delta}, bv({plan.write}, 64), store)
    }}

    theorem accepted: Setter(abi, object, b"{name}", input, value, code) {{
        Setter::certify(present, decoded, le_of_leb(Refl()), steps)
    }}
}}"""


def function(i, name, offset, plan, abi="sysv"):
    if not re.fullmatch(r"[a-zA-Z_][a-zA-Z0-9_]*", name):
        raise Unsupported("other symbol spelling")
    if (plan.size == 8 and not plan.cmov and isinstance(plan.write, int)
            and len(plan.lines) == 2 and plan.lines[1] == b"\xc3"):
        return immediate(i, name, offset, plan, abi)
    features = "[Feature::cmov]" if plan.cmov else "[]"
    decoder = ("Code::encoded(input.features, code, Refl())" if plan.cmov else
               "Code::right_with([], code, Code::decoded(code, Refl(), λ _ _ => Refl(), λ _ _ => Refl()))")
    instructions = ",\n        ".join("line(" + literal(bs) + ").get(Triv)" for bs in plan.lines)
    extra = "()" if abi == "sysv" else "⟨Refl(), Refl()⟩"
    finish = f"""(Rights::reading(v.gpr.rsp, 8, g.readable),
                (g.lands, Returned::mk(HasReturned::mk(Refl(), Refl(), Refl(), Refl(), g.up),
                    Refl(), Refl(), {extra})))"""
    if plan.size:
        finish = f"(Rights::reading(input.block(abi, v).start, {plan.size}, field),\n                {finish})"
    head = f"""namespace Entry{i} {{
    fn input → Input {{ Input::mk({plan.delta}, {plan.size}, {features}) }}

    fn code → Code {{ [
        {instructions},
    ] }}

{object_tables.leaf(name, offset, "code.bytes()", shared_coff=abi == "windows")}

    theorem decoded: Code::RightWith(input.features, code) {{
        {decoder}
    }}

"""
    if plan.write is not None:
        return head + setter(name, plan, extra)
    return head + f"""    theorem returns: (own: Rights) → (v: View) → Program(own, v.rip, code) →
        Called(own, v) → own.Reads(input.block(abi, v)) → Eventually(own, Returned(abi, v), v)
    {{
        λ own v p g field => Program::run(own := own, base := v.rip, lines := code, p,
            [], Returned(abi, v), 0, v, Linear::plus_zero(v.rip).symm, λ us =>
                {finish})
    }}

    theorem accepted: Certificate(abi, object, b"{name}", input, code) {{
        Certificate::mk(present, decoded, returns)
    }}
}}"""


def part(label, data, entries, abi="sysv"):
    target = "linux" if abi == "sysv" else "windows"
    tables = [object_tables.coff_tables(data)] if abi == "windows" else []
    return "\n\n".join([f"namespace C::Object::Frame::{label} {{", f"    fn abi → Target {{ Target::{abi} }}",
                        bytes_term("object", data), object_tables.directory(target, data), *tables,
                        *(function(i, *entry, abi) for i, entry in enumerate(entries)), "}\n"])
