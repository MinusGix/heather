"""Propose two path proofs for a scalar byte search in an x86-64 text section.

GNU objdump supplies hints. No offset, mnemonic, control-flow edge, effect or
invariant from this module is trusted by the Heather theorem.
"""

from dataclasses import dataclass
import re

from compile_commands import Unsupported
from read import invoke

BRANCHES = {"je": "equal", "jne": "notEqual", "jae": "aboveOrEqual"}


def need(condition, why):
    if not condition:
        raise Unsupported(why)


def reg(name):
    """Map a GNU register spelling to a Heather register and its width."""
    if name in ("%al", "%cl", "%dl", "%r8b"):
        return {"%al": "rax", "%cl": "rcx", "%dl": "rdx", "%r8b": "r8"}[name], 8
    if name in ("%eax", "%ecx", "%edx", "%r9d"):
        return "r" + name[2:].removesuffix("d"), 32
    if name in ("%rax", "%rcx", "%rdx", "%rdi", "%rsi", "%r8", "%r9"):
        return name[1:], 64
    raise Unsupported(f"unhandled register {name}")


@dataclass(frozen=True)
class Instruction:
    pc: int
    data: bytes
    op: str
    asm: str
    operands: tuple = ()

    @property
    def after(self):
        return self.pc + len(self.data)

    def term(self):
        values = ", ".join(f"0x{x:02x}" for x in self.data)
        return f"asm([{values}], {self.asm})"


def instruction(base, pc, raw, text):
    """Read only instructions for which we can propose a decode and a proof."""
    data = bytes.fromhex(raw)
    op, *parts = text.split()
    args = parts[0] if parts else ""
    if "nop" in text or (op == "xchg" and args == "%ax,%ax"):
        return Instruction(pc, data, "nop", "Instr::move(Move::nop)")
    if op == "ret" and not args:
        return Instruction(pc, data, op, "Asm::ret")
    if op == "jmp" or op in BRANCHES:
        target = int(args, 16) - base
        delta = target - pc - len(data)
        dist = f"Asm::back({-delta})" if delta < 0 else f"bv({delta}, 64)"
        term = f"Asm::jmp({dist})" if op == "jmp" else f"Asm::jcc(Cond::{BRANCHES[op]}, {dist})"
        return Instruction(pc, data, op, term, (target,))
    if op == "inc":
        dst, width = reg(args)
        need(width == 64, "expected a 64-bit increment")
        return Instruction(pc, data, "inc", f"Asm::inc(Size::b64, Gpr::{dst})", (dst,))
    mem = re.fullmatch(r"(%\w+),\((%\w+),(%\w+),1\)", args)
    if op == "cmp" and mem:
        (needle, w), (pointer, a), (index, b) = map(reg, mem.groups())
        need((w, a, b) == (8, 64, 64), "expected a byte comparison with a full-width index")
        addr = f"Asm::index(Gpr::{pointer}, Gpr::{index}, Scale::x1)"
        return Instruction(pc, data, "read", f"Asm::cmpMem(Size::b8, {addr}, Gpr::{needle})",
                           (needle, pointer, index))
    need(op in ("mov", "cmp", "xor", "test", "add") and args.count(",") == 1,
         f"no path rule for {text!r} at +{pc:#x}")
    left, right = args.split(",")
    dst, width = reg(right)
    dest = f"Size::b{width}, Gpr::{dst}"
    if (op, left, width) == ("mov", "$0x0", 32):
        return Instruction(pc, data, "clear", f"Asm::movImm({dest}, 0)", (dst,))
    if (op, left, width) == ("add", "$0x1", 64):
        return Instruction(pc, data, "inc", f"Asm::aluImm(AluOp::add, {dest}, 1)", (dst,))
    src, other = reg(left)
    need(width == other, "expected equal register sizes")
    both = f"{dest}, Gpr::{src}"
    if op == "xor" and width == 32 and src == dst:
        return Instruction(pc, data, "zero", f"Asm::alu(AluOp::xor, {both})", (dst,))
    if op == "mov" and width in (32, 64):
        return Instruction(pc, data, "low" if width == 32 else "move", f"Asm::mov({both})", (dst, src))
    need(op in ("cmp", "test") and width == 64, f"unhandled operands in {text!r}")
    return Instruction(pc, data, op, f"Asm::{op}({both})", (dst, src))


def listing(path, start, symbol):
    select = ["--disassemble=" + symbol] if symbol else []
    text = invoke(["objdump", "-dw", "-j", ".text", *select, path.resolve()]).decode("ascii")
    return {int(pc, 16) - start: (data, desc) for pc, data, desc in
            re.findall(r"^\s*([0-9a-f]+):\t([0-9a-f ]+)\t(.+)$", text, re.M)}


def disassemble(path, start, size, *, symbol=None):
    return registers(listing(path, start, symbol), start, size)


def registers(rows, start, size):
    """For COFF, follow the reachable edges. A neighboring symbol need not give the end."""
    pending, seen = [0], {}
    while pending:
        pc = pending.pop()
        if pc in seen:
            continue
        need(pc >= 0 and pc in rows and (not size or pc < size), f"jump outside the function at +{pc:#x}")
        ins = instruction(start, pc, *rows[pc])
        seen[pc] = ins
        if ins.op == "jmp" or ins.op in BRANCHES:
            pending.append(ins.operands[0])
        if ins.op not in ("jmp", "ret"):
            pending.append(ins.after)
    length = size or max(i.after for i in seen.values())
    code, pc = {}, 0
    while pc < length:
        need(pc in rows, f"gap in disassembly at +{pc:#x}")
        code[pc] = instruction(start, pc, *rows[pc])
        pc = code[pc].after
    need(pc == length and seen.keys() <= code.keys(), "inconsistent instruction boundaries")
    return code


@dataclass(frozen=True)
class Word:
    role: str
    term: str


@dataclass
class Edge:
    # An edge to a load stores the register state there. A return
    # stores the symbolic result. Split edges contain both successors.
    kind: str
    value: object


@dataclass
class Test:
    jump: str
    comparison: str
    yes: Edge
    no: Edge

    def condition(self, yes, variable):
        if self.jump != "jne":
            return variable
        taken = "false" if yes else "true"
        return f"Compare::negated(_, {taken}, {variable})"

    def proof(self, yes, no):
        a, b = (no, yes) if self.jump == "jne" else (yes, no)
        return f"(\n{a},\n{b}\n)"


def initial(abi):
    regs = {r: Word("scratch", "v.gpr." + r) for r in ("rax", "rcx", "rdx", "rdi", "rsi", "r8", "r9")}
    args = ("rcx", "rdx", "r8") if abi == "windows" else ("rdi", "rsi", "rdx")
    for reg, role in zip(args, ("pointer", "length", "needle")):
        regs[reg] = Word(role, "v.gpr." + reg)
    return regs


def paths(code, pc, regs, compared=None, visited=frozenset()):
    """Propagate register roles until the next load or return, splitting at each jump."""
    regs = regs.copy()
    while True:
        line = code[pc]
        if line.op == "read":
            return Edge("load", regs)
        if line.op == "ret":
            return Edge("return", regs["rax"].role)
        need(pc not in visited, f"cycle bypasses the load at +{pc:#x}")
        visited = visited | {pc}
        op, args = line.op, line.operands
        pc = line.after
        if op in BRANCHES:
            need(compared is not None, "branch without a known comparison")
            taken = paths(code, args[0], regs, None, visited)
            skipped = paths(code, pc, regs, None, visited)
            yes, no = (skipped, taken) if op == "jne" else (taken, skipped)
            return Edge("split", Test(op, compared, yes, no))
        if op == "jmp":
            pc = args[0]
        elif op in ("zero", "clear"):
            dst, = args
            term = "bv(0, 64)"
            if op == "zero":
                part = f"Bits::zext(32, {regs[dst].term})"
                term = f"Bits::zext(64, {part} ⊕ {part})"
                compared = None
            regs[dst] = Word("count", term)
        elif op == "inc":
            dst, = args
            need(regs[dst].role == "count", "increment of a register other than the index")
            regs[dst] = Word("count", f"({regs[dst].term} + bv(1, 64))")
            compared = None
        elif op in ("move", "low"):
            dst, src = args
            if op == "low":
                need(regs[src].role == "needle", "unrecognized 32-bit copy")
                regs[dst] = Word("needle", f"Bits::zext(64, Bits::zext(32, {regs[src].term}))")
            else:
                regs[dst] = regs[src]
        elif op in ("test", "cmp"):
            roles = tuple(regs[a].role for a in args)
            compared = {("test", ("length", "length")): "zero",
                        ("cmp", ("count", "length")): "index",
                        ("cmp", ("length", "count")): "length"}.get((op, roles))
        else:
            need(op == "nop", f"unhandled path step {op}")


def result(answer, first):
    side, up = ("Inl", "g.call.up") if first else ("Eventually::Around::left", "up")
    return f"""(Rights::reading(v.gpr.rsp, 8, g.call.readable), (g.call.lands,
        {side}(Returned::mk(HasReturned::mk(Refl(), Refl(), Refl(), Refl(), {up}),
            Refl(), Refl(), Refl(), {answer}))))"""


def bound(edge, first):
    """Propose the two proofs at a length test, in instruction order."""
    need(edge.kind == "split", "expected a bound check")
    branch = edge.value
    need(branch.yes.kind == "return" and branch.yes.value in ("length", "count")
         and branch.no.kind == "load", "bound check must split between a return and a load")
    end, more = branch.condition(True, "end"), branch.condition(False, "more")
    i, k, left, state = ("0", "q.n.to_nat()", "Refl()", "q.begin") if first else ("Succ(i)", "k - 1", "rest", "next")
    before = f"{i}, {k}, q.n, x, {left}, fit"
    if branch.jump == "jae":
        need(branch.comparison == "index", "expected an unsigned index check")
        equality = f"reached({before}, {end})"
        proper = f"under({before}, {more})"
    elif branch.comparison == "zero":
        need(first, "expected a zero test at entry")
        equality = f"fit.trans(zero(q.n, {end}))"
        proper = f"Clang::positive(q.n, {more})"
    else:
        need(branch.comparison in ("index", "length"), "wrong operands of length check")
        if branch.comparison == "index":
            equality = f"Compare::equal(x, q.n, {end})"
            different = f"Compare::unequal(x, q.n, {more})"
        else:
            equality = f"Compare::equal(q.n, x, {end}).symm"
            different = f"λ same => Compare::unequal(q.n, x, {more}, same.symm)"
        proper = f"below({before}, {different})"
    answer = "limit" if branch.yes.value == "length" else "index"
    done = result(f"{answer}(q, {i}, x, fit, {state}, {equality})", first)
    up = "g.call.up" if first else "up"
    reached = f"Before::mk({i}, _, {left}, {proper}, loop.at(v, fit), {up}, {state})"
    if first:
        onward = f"Inr({reached})"
    else:
        onward = f"Eventually::Around::turned(k - 1, turn_down(i, k, q.n.to_nat(), left, inside), {reached})"
    return branch.proof(f"λ end => {done}", f"λ more => {onward}")


def iteration(branch):
    need(branch.yes == Edge("return", "count"), "expected a matching byte to return the index")
    hit, miss = branch.condition(True, "yes"), branch.condition(False, "no")
    success = f"g.hit(i, at, inside, Compare::equal(byte, key, {hit}).trans(needle))"
    found = result(success, False)
    missed = f"""λ no => {{
        have next := g.miss(i, at, inside, λ same =>
            Compare::unequal(byte, key, {miss}, same.trans(needle.symm)));
        have rest := turn_kept(i, k, q.n.to_nat(), left, inside);
        {bound(branch.no, False)}
    }}"""
    return branch.proof(f"λ yes => {found}", missed)


def loop_terms(abi, code):
    loads = [i for i in code.values() if i.op == "read"]
    need(len(loads) == 1, "expected one byte comparison in the instruction range")
    load, = loads
    needle, pointer, index = load.operands
    base = initial(abi)
    entry = paths(code, 0, base)
    start = bound(entry, True)
    regs = entry.value.no.value.copy()
    need([regs[x].role for x in load.operands] == ["needle", "pointer", "count"],
         "the load needs a needle, input pointer and index")
    zero = regs[index].term
    fit = "Refl()" if zero == "bv(0, 64)" else f"Bits::cleared(v.gpr.{index})"
    key = f"Bits::zext(8, {regs[needle].term})"
    moved = "Refl()" if regs[needle] == base[needle] else "moved(v.gpr.rdx)"
    regs[index] = Word("count", "i")
    updates = ", ".join(f"{r} = {word.term}" for r, word in regs.items() if word != base[r])
    regs[index] = Word("count", "bv(i, 64)")
    step = paths(code, load.after, regs, "byte")
    need(step.kind == "split" and step.value.comparison == "byte" and step.value.jump in ("je", "jne"),
         "expected an equality test on the input byte")
    turn = iteration(step.value)
    lines = ",\n        ".join(i.term() for i in code.values())
    return f"""    fn code → Code {{ [
        {lines},
    ] }}

    fn point(v: View, i: Bits(64), f: Flags) → View {{
        v with {{ gpr = v.gpr with {{ {updates} }}, rip = v.rip + bv({load.pc}, 64), flags = f }}
    }}

    fn loop → Loop {{ Loop::mk(abi, code, {load.pc}, point) }}

    theorem decoded: Code::AllRight(code) {{
        Code::decoded(code, Refl(), λ _ _ => Refl(), λ _ _ => Refl())
    }}

    theorem entry: loop.Entry() {{
        λ own v xs g => {{
            let q := abi.query(v, xs);
            let x := {zero};
            have fit: x = bv(0, 64) := {fit};
            λ us => {start}
        }}
    }}

    theorem step: loop.Step() {{
        λ own v xs g k i f up left inside at => {{
            let q := abi.query(v, xs);
            let here := v.gpr.{pointer} + bv(i, 64);
            let byte := v.mem.word(8, 1, here);
            let key := {key};
            have needle: key = q.c := {moved};
            let x := bv(i, 64) + bv(1, 64);
            have fit: x = bv(Succ(i), 64) := Bits::count_up(i);
            λ us => (Rights::reading(here, 1, g.allowed(i, at, inside)),
                {turn})
        }}
    }}

    theorem paths: Paths(loop) {{
        Paths::mk(decoded, λ v i f => Refl(), entry, step)
    }}"""


# Both the standalone driver and the build census use this exact
# interface. Only the census shares a path proof between identical bodies.
IMPORTS = """// Proposed from the disassembly. Checked::on_machine consumes the evidence below.
import examples::c::validation::machine;
import examples::c::validation::tests;
import examples::c::edits::select;
import examples::c::object::clang;
import examples::c::object::directory;
import examples::c::source::typedef;
import std::core::option;
import std::data::list::window;
import std::data::bytes;
import x86::Syntax::General;
import x86::Syntax::Instr;
import x86::Syntax::Operand;
import x86::State::Regs;
import x86::Thread::Asm;
import x86::Thread::Decoded;
import x86::Thread::Steps::{ Eventually };
import x86::Thread::View::{ View };"""


def shape(abi, code):
    return f"""    fn abi → Target {{ Target::{abi} }}

{loop_terms(abi, code)}"""


def conclude(loop, paths, *, packaged=False):
    origin = "Location::packaged(Refl(), present)" if packaged else "Location::plain(present)"
    return f"""    theorem accepted: Checked(input, object, {loop}) {{
        Checked::mk(source, {origin}, {paths})
    }}"""


@dataclass(frozen=True)
class Proposal:
    namespace: str
    imports: str
    lines: tuple[Instruction, ...]
    declaration: str
    stack: dict | None = None

    @property
    def body(self):
        return b"".join(i.data for i in self.lines)

    def description(self):
        info = dict(instructions=len(self.lines), text=self.body.hex())
        if self.stack:
            info["stack"] = self.stack
        return info


def register_proof(abi, code):
    return Proposal("Walk", IMPORTS, tuple(code.values()), shape(abi, code))


def propose(path, abi, start, size, *, symbol=None):
    """Choose from actual instructions. Optimization flags are not inputs."""
    rows = listing(path, start, symbol)
    if 0 in rows and rows[0][1].split()[0] in ("push", "sub"):
        from spill_paths import stack_proof
        return stack_proof(rows, abi, start, size)
    return register_proof(abi, registers(rows, start, size))


def certificate(terms, name, platform, abi, data, start, proposal, source, *, part=None, label=None):
    from check import bytes_term
    import object_tables

    code = "Body::code.bytes()"
    evidence = ([object_tables.packaged(name, part, code)] if part else
                [object_tables.directory(platform, data), object_tables.leaf(name, start, code)])
    headers = [proposal.imports] if label is None else []
    scope = label or "ImportedSearch"
    return "\n\n".join([*headers, f"namespace C::Object::{proposal.namespace}::{scope} {{",
                         *terms, source, "namespace Body {\n" + proposal.declaration + "\n}",
                         f"    fn abi → Target {{ Target::{abi} }}", bytes_term("object", data),
                         *evidence, conclude("Body::loop", "Body::paths", packaged=part is not None), "}\n"])
