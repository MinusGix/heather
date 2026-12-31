"""Stack-resident first-match loops. Propose slots and two cut-point proofs.

Instruction boundaries and stack offsets are *hints*. Heather decodes the
original bytes, checks actual addresses, paths, effects and both returns.
"""

from dataclasses import dataclass
import re

import search_paths
from search_paths import need


@dataclass(frozen=True)
class Slot:
    name: str
    size: int
    address: str
    offset: int

    def decl(self):
        return f"""    fn {self.name}(v: View) → Slot(v, {self.size}) {{
        Slot::mk({self.address}, {128 + self.offset}, by bv_decide, by omega)
    }}"""


def stack_slot(name, width, operand, pushed, sub):
    match = re.fullmatch(r"(-?0x[0-9a-f]+)?\(%(rbp|rsp)\)", operand)
    need(match and (match[2] == "rbp") == pushed, "unknown stack base")
    off = int(match[1] or "0", 16)
    base = "v.down()" if pushed else f"(v.gpr.rsp - bv({sub}, 64))"
    delta = f" + bv({abs(off)}, 64)" + (".neg()" if off < 0 else "") if off else ""
    offset = off - (8 if pushed else sub)
    need(-128 <= offset and offset + width <= 40, "slot outside the supported frame")
    return Slot(name, width, base + delta, offset)


@dataclass(frozen=True)
class Loop:
    lines: tuple[search_paths.Instruction, ...]
    slots: tuple[Slot, ...]
    stores: tuple[str, ...]
    sub: int
    head: int
    transform: str
    indexed: bool
    flag: bool
    bound: str
    equal: str

    @property
    def pushed(self):
        return "saved" in self.stores

    @property
    def setup(self):
        if self.pushed and not self.sub:
            return "Setup::push"
        op = "push_and_sub" if self.pushed else "sub"
        return f"Setup::{op}({self.sub})"

    @property
    def depth(self):
        return max(self.sub + 8 * self.pushed, *(-s.offset for s in self.slots))

    @property
    def home(self):
        return 32 if any(s.offset >= 8 for s in self.slots) else 0


def address(operand):
    if operand == "(%rax)":
        return "Asm::at(Gpr::rax)"
    if operand == "(%rax,%rcx,1)":
        return "Asm::index(Gpr::rax, Gpr::rcx, Scale::x1)"
    match = re.fullmatch(r"(-?0x[0-9a-f]+)?\(%(rbp|rsp)\)", operand)
    need(match, "unknown memory operand")
    delta = int(match[1] or "0", 16)
    disp = f"Asm::back({-delta})" if delta < 0 else f"bv({delta}, 64)"
    return f"stack(Gpr::{match[2]}, {disp})"


def register(name):
    if name in ("%rbp", "%rsp", "%r8d"):
        return ("r8", 32) if name == "%r8d" else (name[1:], 64)
    return search_paths.reg(name)


def quote(op, arg, start, pc, data):
    fixed = {("push", "%rbp"): "push_bp", ("pop", "%rbp"): "pop_bp",
             ("ret", ""): "Asm::ret", ("setne", "%al"): "set_ne",
             ("test", "$0x1,%al"): "test_bit"}
    if (op, arg) in fixed:
        return fixed[op, arg]
    if op == "jb":
        after = start + pc + len(data)
        target = int(arg.split()[0], 16)
        need(target < after, "expected a backward JB")
        return f"Asm::jcc(Cond::below, Asm::back({after - target}))"
    if op == "jmp" or op in search_paths.BRANCHES:
        return search_paths.instruction(start, pc, data.hex(), op + " " + arg).asm
    need("," in arg, "expected two operands")
    src, dst = arg.rsplit(",", 1)
    if op == "movzbl":
        r, width = register(dst)
        need(width == 32, "expected widening byte load")
        return f"read_byte(Gpr::{r}, {address(src)})"
    if (op, src) == ("addq", "$0x1"):
        return f"advance({address(dst)})"
    if (op, src) == ("movq", "$0x0"):
        return f"clear_slot({address(dst)})"
    if "(" in dst:
        r, width = register(src)
        need(op in ("mov", "cmp"), "unexpected memory destination")
        fn = "store" if op == "mov" else "cmpMem"
        return f"Asm::{fn}(Size::b{width}, {address(dst)}, Gpr::{r})"
    r, width = register(dst)
    if "(" in src:
        need(op == "mov" or (op == "cmp" and width == 64), "unexpected memory operand")
        if op == "cmp":
            return f"compare_length(Gpr::{r}, {address(src)})"
        return f"Asm::load(Size::b{width}, Gpr::{r}, {address(src)})"
    if op in ("add", "sub") and re.fullmatch(r"\$0x[0-9a-f]+", src):
        return f"Asm::aluImm(AluOp::{op}, Size::b{width}, Gpr::{r}, {int(src[1:], 16)})"
    right, other = register(src)
    need(width == other, "inconsistent operand sizes")
    args = f"Size::b{width}, Gpr::{r}, Gpr::{right}"
    if op in ("mov", "cmp"):
        return f"Asm::{op}({args})"
    need(op in ("add", "xor"), "unhandled stack loop instruction")
    return f"Asm::alu(AluOp::{op}, {args})"

def disassemble(rows, abi, start, size):
    lines, ins = [], {}
    pc = 0
    while pc in rows and pc < 192 and (not size or pc < size):
        raw, text = rows[pc]
        data = bytes.fromhex(raw)
        op, *rest = text.split(maxsplit=1)
        arg = rest[0] if rest else ""
        ins[pc] = op, arg
        asm = quote(op, arg, start, pc, data)
        lines.append(search_paths.Instruction(pc, data, op, asm))
        pc += len(data)
        if op == "ret":
            break
    need(lines and op == "ret" and (not size or pc == size), "expected one closing return")
    it = iter(ins.items())
    _, (op, arg) = next(it)
    pushed = (op, arg) == ("push", "%rbp")
    slots, stores = [], []
    if pushed:
        need(next(it, (0, None))[1] == ("mov", "%rsp,%rbp"), "expected frame pointer")
        slots.append(Slot("saved", 8, "v.down()", -8))
        stores.append("saved")
        _, (op, arg) = next(it, (0, ("", "")))
    sub = 0
    if op == "sub":
        need(re.fullmatch(r"\$0x[0-9a-f]+,%rsp", arg), "unknown stack allocation")
        sub = int(arg[1:].split(",")[0], 16)
        _, (op, arg) = next(it, (0, ("", "")))
    need((pushed or sub) and sub <= 128, "unknown stack setup")
    win = abi == "windows"
    args = (("%rcx", "%rdx", "%r8b", "%r8d") if win else ("%rdi", "%rsi", "%dl", "%edx"))
    transform = ""
    names = {args[0]: "pointer", args[1]: "length", args[2]: "needle", "$0x0": "index"}
    while op in ("mov", "movq"):
        src, _, dest = arg.partition(",")
        if (src, dest) in ((args[3], "%eax"), (args[2], "%al")):
            transform = src
            names.pop(args[2], None)
            names["%al"] = "needle"
        else:
            need(src in names, "unknown argument store")
            name = names.pop(src)
            slots.append(stack_slot(name, 1 if name == "needle" else 8, dest, pushed, sub))
            stores.append(name)
            if name == "index":
                break
        _, (op, arg) = next(it, (0, ("", "")))
    need(not names and stores[-1] == "index", "incomplete stack setup")
    head, (op, arg) = next(it, (-1, ("", "")))
    if op == "jmp":
        need(re.fullmatch(r"[0-9a-f]+ .*", arg), "unknown entry jump")
        head = int(arg.split()[0], 16) - start
    need(head in ins and ins[head][0] == "mov", "missing loop cut")
    ops = list(ins.values())
    indexed = ("movzbl", "(%rax,%rcx,1),%eax") in ops
    flag = ("setne", "%al") in ops
    if indexed:
        if flag:
            tmps = [x[1][4:] for pc, x in ins.items() if pc > head and x[0] == "mov" and x[1].startswith("%al,")]
            need(len(tmps) == 2 and tmps[0] == tmps[1], "unknown Boolean spill")
            slots.append(stack_slot("test_slot", 1, tmps[0], pushed, sub))
        else:
            tmps = [x[1][5:] for pc, x in ins.items() if pc > head and x[0] == "mov" and x[1].startswith("%rax,")]
            need(len(tmps) == 3 and tmps[1] == tmps[2], "unknown return spill")
            slots.append(stack_slot("answer", 8, tmps[1], pushed, sub))
    bounds = [op for op, _ in ops if op in ("jae", "jb")]
    tests = [op for op, _ in ops if op in ("je", "jne")]
    need(len(bounds) == len(tests) == 1, "unknown search branches")
    need(not flag or indexed, "unrecognized SETNE spill")
    need(not indexed or tests[0] == ("jne" if flag else "je"), "unknown widened search branch")
    return Loop(tuple(lines), tuple(slots), tuple(stores), sub, head, transform, indexed, flag, bounds[0], tests[0])


def pair(needs, body):
    for perm in reversed(needs):
        body = f"({perm}, {body})"
    return body


def access(*names):
    return [f"g.{'writes' if s.startswith('+') else 'reads'}({s.lstrip('+')}(v), Refl())" for s in names]


class Memory:
    """Build small proofs about the written slot and each live, untouched slot."""

    def __init__(self, decl, live=(), start=0, state="b.locals"):
        self.m = start
        self.decl = list(decl)
        self.live = {n: state + "." + n for n in live}

    def write(self, name, x, proof=None):
        j = self.m
        self.m += 1
        k = self.m
        self.decl.extend([
            f"let m{k} := {name}(v).put(m{j}, {x});",
            f"have f{k} := {name}(v).keeps(d := loop.area, Refl(), m := m{j}, f{j}, {x});",
        ])
        for other, old in self.live.items():
            if other != name:
                self.decl.append(f"have {other}{k} := {name}(v).other({other}(v), Refl(), m{j}, {x}).trans({old});")
                self.live[other] = f"{other}{k}"
        eq = f"{name}(v).last(m{j}, {x})"
        if proof:
            eq += f".trans({proof})"
        self.decl.append(f"have {name}{k} := {eq};")
        self.live[name] = f"{name}{k}"

    def state(self):
        items = [self.live.get(n, "Refl()") for n in ("pointer", "length", "needle", "index", "saved")]
        return f"State::mk({', '.join(items)}, f{self.m})"

    def decls(self, indent=12):
        return ("\n" + " " * indent).join(self.decl)


def entry(abi, plan):
    key = "v.gpr.r8" if abi == "windows" else "v.gpr.rdx"
    values = {"saved": "v.gpr.rbp", "pointer": "abi.pointer(v)", "length": "q.n",
              "needle": "q.c", "index": "bv(0, 64)"}
    proofs = {}
    if plan.transform in ("%edx", "%r8d"):
        values["needle"] = f"Bits::zext(8, Bits::zext(64, Bits::zext(32, {key})))"
        proofs["needle"] = f"Walk::moved({key})"
    if plan.transform == "%dl":
        values["needle"] = "Bits::zext(8, v.gpr.rax.splice(0, q.c))"
        proofs["needle"] = "Bits::low8(v.gpr.rax, q.c)"
    mem = Memory(["let m0 := v.mem;", "have f0 := loop.area.initial(v);"])
    for name in plan.stores:
        mem.write(name, values[name], proofs.get(name))
    before = f"Before::mk(0, Refl(), Refl(), g.input.call.up, q.begin, {mem.state()})"
    return f"""    theorem entry: loop.Entry() {{
        λ own v xs g => {{
            let q := abi.query(v, xs);
            {mem.decls()}
            λ us => {pair(access(*("+" + n for n in plan.stores)), before)}
        }}
    }}"""


def memory(plan, k=0, state="b.locals"):
    return Memory([], plan.stores, k, state)


def finish(plan, mem, slot="index"):
    """The epilogue still has to read the actual return word and restore RBP."""
    j = mem.m
    if plan.sub:
        start = "v.down()" if plan.pushed else "v.gpr.rsp"
        adjust = f"loop.setup.sp(v) + bv({plan.sub}, 64)"
        eq = f"BitVec::sub_add_cancel({start}, bv({plan.sub}, 64))"
    else:
        adjust = "v.down()"
        eq = "Refl()"
    if plan.pushed:
        stack = "have popped := g.reads(saved(v), Refl());"
        if plan.sub:
            stack = f"""have same: {adjust} = v.down() := {eq};
            have popped: Need::Met(own, Need::reads({adjust}, 8)) := {{
                rw(same); g.reads(saved(v), Refl())
            }};"""
        stack += f"""
            let sp := {adjust} + bv(8, 64);
            let bp := m{j}.word(64, 8, {adjust});
            have back: sp = v.gpr.rsp := {{ {'rw(same); ' if plan.sub else ''}Bits::down_up(v.gpr.rsp) }};
            have restored: bp = v.gpr.rbp := {{ {'rw(same); ' if plan.sub else ''}{mem.live["saved"]} }};"""
    else:
        stack = f"""let sp := {adjust};
            let bp := v.gpr.rbp;
            have back: sp = v.gpr.rsp := {eq};
            have restored: bp = v.gpr.rbp := Refl();"""
    decls = stack + f"""
            let result := {slot}(v).get(m{j});
            have fit: result = bv(i, 64) := {mem.live[slot]};
            have e := leave(g, m{j}, f{j}, sp, bp, back, restored);"""
    needs = access(slot) + (["popped"] if plan.pushed else []) + ["e.popped", "e.lands"]
    term = """Eventually::Around::left(
                        e.result(q, result, { rw(fit); done }, Refl(), Refl(), Refl(), Refl(), Refl(), b.up))"""
    return decls, pair(needs, term)


def miss(plan, k=0, state="b.locals"):
    proof = memory(plan, k, state)
    val = f"index(v).get(m{k}) + bv(1, 64)"
    proof.write("index", val, state + ".incremented")
    turn = f"""Eventually::Around::turned(
                        k - 1, turn_down(i, k, q.n.to_nat(), b.left, inside),
                        Before::mk(Succ(i), turn_kept(i, k, q.n.to_nat(), b.left, inside), Refl(),
                            b.up, next, {proof.state()}))"""
    return proof.decls(), pair(access("index", "+index"), turn)


def byte_test(plan, ret, again):
    """The memory operand of CMP is the needle, on the left of subtraction."""
    eq, ne = "yes", "no"
    if plan.equal == "jne":
        eq, ne = "Compare::negated(_, false, yes)", "Compare::negated(_, true, no)"
    hit = f"""λ yes => {{
                    have equal := Compare::equal(key, byte, {eq});
                    have done := g.input.hit(i, b.source, inside, value.symm.trans(equal.symm).trans(b.locals.needle));
                    {ret}
                }}"""
    fail = f"""λ no => {{
                    have next := g.input.miss(i, b.source, inside, λ same =>
                        Compare::unequal(key, byte, {ne},
                            b.locals.needle.trans(same.symm).trans(value.symm)));
                    {again}
                }}"""
    a, b = (hit, fail) if plan.equal == "je" else (fail, hit)
    return pair(access("pointer", "index") + ["r.allowed"] + access("needle"), f"(\n                {a},\n                {b}\n                )")


def wide_test(plan, ret, again, eq, ne):
    """CMP uses 32-bit extensions of the loaded byte and the stack byte."""
    hit = f"""λ yes => {{
                    have equal := Compare::equal(byte, key, {eq});
                    have done := g.input.hit(i, b.source, inside, r.value.symm.trans(equal).trans(needle_eq));
                    {ret}
                }}"""
    fail = f"""λ no => {{
                    have next := g.input.miss(i, b.source, inside, λ same =>
                        Compare::unequal(byte, key, {ne},
                            r.value.trans(same).trans(needle_eq.symm)));
                    {again}
                }}"""
    a, b = (fail, hit) if plan.flag else (hit, fail)
    return f"(\n                {a},\n                {b}\n                )"


def split(plan, done, body):
    end, more = "end", "more"
    if plan.bound == "jb":
        end, more = "inverted(_, false, end)", "inverted(_, true, more)"
    exit_branch = f"""λ end => {{
                have done := b.locals.end(k, b.left, b.source, {end});
                {done}
            }}"""
    load_branch = f"""λ more => {{
                have inside := b.locals.more(k, b.left, {more});
                {body}
            }}"""
    a, b = (exit_branch, load_branch) if plan.bound == "jae" else (load_branch, exit_branch)
    needs = access("index", "length") + (access("+test_slot") if plan.flag else [])
    return pair(needs, f"(\n            {a},\n            {b}\n            )")


def direct(plan):
    mem = memory(plan)
    turn_decls, again = miss(plan)
    if plan.indexed:
        mem.write("answer", "index(v).get(m0)", "b.locals.index")
        finish_decls, result = finish(plan, mem, "answer")
        ret = pair(access("index", "+answer"), result)
        # The answer spill and the index update are mutually exclusive.
        finish_decls = mem.decls() + "\n            " + finish_decls
        again = "{\n            " + turn_decls + "\n            " + again + "\n            }"
        turn_decls = ""
    else:
        finish_decls, ret = finish(plan, mem)
    if plan.indexed:
        test = wide_test(plan, ret, again, "cmp.symm.trans(yes)", "cmp.symm.trans(no)")
        body = f"""let a := pointer(v).get(m0) + index(v).get(m0);
                have r := read(g, b.locals, b.source, inside, a, b.locals.indexed);
                let byte := m0.word(8, 1, a);
                let key := needle(v).get(m0);
                have needle_eq := b.locals.needle;
                have cmp := compared(byte, key);
                {pair(access("pointer", "index") + ["r.allowed"] + access("needle"), test)}"""
    else:
        test = byte_test(plan, ret, again)
        body = f"""let a := index(v).get(m0) + pointer(v).get(m0);
                have r := read(g, b.locals, b.source, inside, a, b.locals.swapped);
                let key := needle(v).get(m0);
                let byte := Bits::zext(8, extend(m0.word(8, 1, a)));
                have value := low(m0.word(8, 1, a)).trans(r.value);
                {test}"""
    return f"""{finish_decls}
            {turn_decls}
            λ us => {split(plan, ret, body)}"""


def flagged(plan):
    """Two control-flow edges enter the same TEST with different spills."""
    zero = memory(plan)
    zero.write("test_slot", "Bits::zext(8, clear)", "clear_low(w.gpr.rax)")
    end_exit, end_ret = finish(plan, zero)
    end_test = "(λ wrong => false_elim(impossible_ft(never.symm.trans(wrong))), λ _ => " + end_ret + ")"
    done = f"""{end_exit}
                have never := tested(clear, test_slot(v).get(m1), false, test_slot1);
                {pair(access("test_slot"), end_test)}"""
    flag = memory(plan, 1, "s1")
    flag.write("test_slot", "Bits::zext(8, ax)", "Bits::low8(extend(byte), Bits::ofBool(8, bit))")
    hit_exit, ret = finish(plan, flag)
    turn_decls, again = miss(plan, 2, "s2")
    eq = "Compare::negated(_, false, test.symm.trans(yes))"
    ne = "Compare::negated(_, true, test.symm.trans(no))"
    test = wide_test(plan, ret, again, eq, ne)
    needs = access("pointer", "index") + ["r.allowed"] + access("needle", "+test_slot", "test_slot")
    body = f"""let a := pointer(v).get(m1) + index(v).get(m1);
                have r := read(g, s1, b.source, inside, a, s1.indexed);
                let byte := m1.word(8, 1, a);
                let key := needle(v).get(m1);
                have needle_eq := s1.needle;
                let bit := ! beq(wide(byte) - wide(key), bv(0, 32));
                let ax := extend(byte).splice(0, Bits::ofBool(8, bit));
                {flag.decls(16)}
                have s2: State(loop, v, q, i, m2) := {flag.state()};
                {hit_exit}
                {turn_decls}
                have test := tested(ax, test_slot(v).get(m2), bit, test_slot2).trans(
                    inverted(_, _, compared(byte, key)));
                {pair(needs, test)}"""
    return f"""let clear := cleared(w.gpr.rax);
            {zero.decls()}
            have s1: State(loop, v, q, i, m1) := {zero.state()};
            λ us => {split(plan, done, body)}"""


def step(plan):
    return f"""    theorem step: loop.Step() {{
        λ own v xs g k w b => {{
            let q := abi.query(v, xs);
            let i := b.i;
            let m0 := w.mem;
            have f0 := b.locals.frame;
            {flagged(plan) if plan.flag else direct(plan)}
        }}
    }}

    theorem paths: Paths(loop) {{ Paths::mk(decoded, entry, step) }}"""


IMPORTS = """// Paths proposed from the disassembly, checked from the file bytes.
import examples::c::spill::machine;
import examples::c::spill::asm;
import examples::c::spill::tests;
import examples::c::validation::tests;
import x86::Syntax::General;
import x86::Syntax::Instr;
import x86::Syntax::Operand;
import x86::State::Regs;
import x86::Thread::Asm;
import examples::c::edits::select;
import examples::c::object::directory;
import examples::c::source::typedef;
import std::core::option;
import std::core::bool::{ impossible_ft };
import std::tactic::bv_decide;
import std::data::list::window;
import std::data::bytes;
import x86::Thread::Decoded;
import x86::Thread::Steps::{ Eventually };
import x86::Thread::View::{ View };"""


def shape(abi, plan):
    lines = ",\n        ".join(x.term() for x in plan.lines)
    slots = "\n\n".join(s.decl() for s in plan.slots)
    return f"""    fn abi → Target {{ Target::{abi} }}

    fn code → Code {{ [
        {lines},
    ] }}

{slots}

    fn locals(v: View) → Locals(v) {{
        Locals::mk(pointer(v), length(v), needle(v), index(v))
    }}

    fn loop → Loop {{
        Loop::mk(abi, code, {plan.head}, {plan.setup}, Area::mk({plan.depth}, {plan.home}), locals)
    }}

    theorem decoded: Code::AllRight(code) {{
        Code::decoded(code, Refl(), λ _ _ => Refl(), λ _ _ => Refl())
    }}

{entry(abi, plan)}

{step(plan)}"""


def stack_proof(rows, abi, start, size):
    plan = disassemble(rows, abi, start, size)
    stack = dict(below=plan.depth, above=plan.home,
                 cut=plan.head, slots={s.name: dict(offset=s.offset, size=s.size) for s in plan.slots})
    return search_paths.Proposal("Spill", IMPORTS, plan.lines, shape(abi, plan), stack)
