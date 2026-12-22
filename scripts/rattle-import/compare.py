#!/usr/bin/env python3
"""Compare lib/x86 with Rattle's own Lean model on random instructions.

    compare.py RATTLE_CHECKOUT decode|run|step|base [--seed N] [--count N] [--keep FILE] [--spoil]

First run this in the checkout's x86-model/x86/lean:

    lake build X86.Decode.Encodable X86.Insn.Instr X86.State.Apic

To use another Lean version, copy that folder with its links followed (cp -rL),
remove lean-toolchain from the copy, build there, and pass `--lean COPY
--toolchain leanprover/lean4:v4.36.0`.

`decode` samples byte strings from every opcode map, and `run` samples integer
instructions with register values and flags. `step` samples every family of
instructions, from random states of the whole register file. All that the
instruction asks of the machine gets the same made-up answers on both sides, and
both sides give one number that is computed from every register and every request. `base` samples the operations on
words and integers from the files that are written by hand. Lean says what each one gives, and
Heather's kernel must prove the same by computing it. `--keep` writes the
theorems to one file. `--spoil` changes every answer, and then all must fail."""
import argparse
import os
import random
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.dont_write_bytecode = True
import heather

REPO = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
# Files with the types that syntax trees are made of.
SYNTAX = ["State/Regs", "State/Tiles", "State/X87", "State/Mxcsr", "Base/Size", "Arith/Scalar", "Syntax/Operand", "Syntax/VecShape",
          "Syntax/LaneSize", "Syntax/General", "Syntax/X87Instr", "Syntax/Simd", "Syntax/System", "Syntax/Instr"]
# Both sides use the same made-up processor, which has every feature.
LEAN = """def cpu : CpuModel :=
  { vendor := .intel, cpuid := fun _ _ => ⟨0#32, 0#32, 0#32, 0#32⟩, result := fun _ n _ => 0#n
    lacksMsr := fun _ => true, features := fun _ => true, vmx := .absent }
def dialect : Dialect := { cpu := cpu, mode := .long64, apxEnabled := true, allSegments := false }
"""
HEATHER = """fn chip → CpuModel { Portable::baseline(Mode::long64, Nil).cpu with { features = |_| true } }
fn everything → Dialect { Dialect(cpu = chip, mode = Mode::long64, apxEnabled = true, allSegments = false) }
"""


STEP_IMPORTS = ["Base::Bits", "Base::Table", "Config::Config", "Decode::Encodable", "Encode::Portable", "Init::Basic", "Insn::Instr", "Machine::Prog",
                "Machine::Request", "Sem::Sem", "State::Apic", "State::Cet", "State::Control", "State::Debug", "State::Fred", "State::Mxcsr", "State::Regs",
                "State::Segment", "State::Tiles", "State::Translation", "State::Uintr", "State::Virt", "State::X87", "Std::List", "Std::Nat"]


# Opcodes that random bytes hardly ever hit.
RARE = ([[0x9B], [0x0F, 0x01, 0xC8], [0x0F, 0x01, 0xC9], [0x0F, 0x01, 0xFA], [0x0F, 0x01, 0xFB], [0xF3, 0x0F, 0xAE, 0xF1], [0xF2, 0x0F, 0xAE, 0xF1], [0x66, 0x0F, 0xAE, 0xF1], [0xC6, 0xF8], [0xC7, 0xF8], [0x0F, 0x01, 0xD5], [0x0F, 0x01, 0xD6]]
        + [[0x0F, 0x01, x] for x in range(0xD8, 0xE0)] + [[0xF3, 0x0F, 0x01, x] for x in range(0xEC, 0xF0)] + [[0xF3, 0x0F, 0xC7, 0xF0]]
        + [[0xC5, v, op, 0xC1 + 8 * r] for v in (0xF4, 0xF8, 0xF5, 0xF9) for op in (0x41, 0x42, 0x44, 0x45, 0x46, 0x47, 0x4A, 0x90, 0x92, 0x93, 0x98, 0x99) for r in (0, 2)]
        + [[0xC4, 0xE2, v, op, m] for v in (0x78, 0x79, 0x7A, 0x7B, 0x68, 0x69) for op in (0x49, 0x4B, 0x5C, 0x5E) for m in (0xC0, 0x00, 0x04, 0xD1)])


def byte():
    return random.randrange(256)


def hexes(bs):
    return "[" + ", ".join(f"0x{b:02X}" for b in bs) + "]"


def lean_types(folder, files):
    """The inductives and structures in these files, by full name, with their text."""
    out = {}
    for file in files:
        space, current = [], None
        with open(file) as f:
            for line in f:
                if m := re.match(r"namespace (\S+)", line):
                    space.append(m[1])
                elif (m := re.match(r"end (\S+)", line)) and space and m[1] == space[-1]:
                    space.pop()
                elif m := re.match(r"(?:inductive|structure) ([\w.]+)", line):
                    current = ".".join(space + [m[1]])
                    out[current] = line
                    continue
                elif line[0].isspace() and current:
                    out[current] += line
                    continue
                current = None
    return out


class Lean:
    def __init__(self, jobs, checkout, folder, toolchain):
        self.jobs = jobs
        self.checkout, self.folder, self.lake = checkout, folder, ["lake"] + ([f"+{toolchain}"] if toolchain else [])

    def run(self, text, seconds=1000):
        head = "import X86.Decode.Encodable\nimport X86.Insn.Instr\nopen X86 X86.Decode X86.Insn\nset_option maxErrors 100000\nset_option linter.unusedVariables false\n"
        with tempfile.NamedTemporaryFile("w", suffix=".lean") as f:
            f.write(head + text)
            f.flush()
            return subprocess.run(["sh", "-c", f"ulimit -c 0 -t {seconds} -v {24 << 20}; exec \"$@\"", "sh", *self.lake, "env", "lean", f.name],
                                  cwd=self.folder, capture_output=True, text=True).stdout

    def deriving(self, name, order):
        """`deriving` lines for the types that allow it."""
        while order:
            out = self.run("".join(f"deriving instance {name} for {t}\n" for t in order))
            bad = {int(n) - 6 for n in re.findall(r"^\S+?:(\d+):\d+: error", out, re.M)}
            if not bad:
                break
            order = [t for i, t in enumerate(order) if i not in bad]
        return "".join(f"deriving instance {name} for {t}\n" for t in order)

    def each(self, text, evals):
        """The answer to each of these commands, or None where Lean takes too long or too much memory."""
        def some(part):
            out = self.answers(text + "".join(part), 20)
            if len(out) == len(part):
                return out
            return [None] if len(part) == 1 else some(part[:len(part) // 2]) + some(part[len(part) // 2:])
        with ThreadPoolExecutor(self.jobs) as threads:
            return [a for out in threads.map(some, [evals[i:i + 25] for i in range(0, len(evals), 25)]) for a in out]

    def answers(self, text, seconds=1000):
        out = self.run(text, seconds)
        if m := re.search(r"^\S+:\d+:\d+: error.*$", out, re.M):
            sys.exit("Lean: " + out[m.start():][:2000])
        return [line[4:].split("\t") for line in out.split("\n") if line.startswith("CASE")]


def needs_first(types, roots):
    """Every type these mention, each after those it mentions."""
    short, out = {}, []
    for t in types:
        short.setdefault(t.split(".")[-1], []).append(t)

    def visit(t, path):
        if t in out or t in path:
            return
        body = re.sub(r"/--.*?-/|--[^\n]*", "", types[t], flags=re.S)
        for word in re.findall(r"[A-Z]\w*", body):
            for u in short.get(word, []):
                visit(u, path | {t})
        out.append(t)
    for t in roots:
        visit(t, frozenset())
    return out


# --- decoding

def byte_strings(count):
    # Mostly register and memory forms that exercise displacements and scales.
    def tail():
        return [random.choice([0xC8, 0xC1, 0x00, 0x04, 0x44, 0x84, 0x05, 0x45, byte(), byte(), byte()])] + [byte() for _ in range(9)]
    out = []
    while len(out) < count:
        op = byte()
        p = random.choice([[], [], [0x48], [0x66], [0x41], [0x4C], [0xF3], [0xF2], [0xF0], [0x64], [0x66, 0x49], [0x40 + byte() % 16]])
        kinds = [p + [op], p + [0x0F, op], p + [0x0F, 0x38, op], p + [0x0F, 0x3A, op], [0xC5, byte(), op],
                 [0xC4, (byte() & 0xE0) | random.choice([1, 2, 3]), byte(), op],
                 [0x62, (byte() & 0xF0) | random.choice([1, 2, 3, 4, 5, 6]), byte() | 4, byte(), op]]
        weights = [4, 4, 2, 1, 4, 4, 4]
        out.append((random.choices(kinds, weights)[0] + tail())[:15])
    return out


class Shown:
    """Read what Lean's `repr` prints for an instruction, and write it in Heather."""
    TOKEN = re.compile(r"\s*(0x[0-9a-f]+#\d+|\d+|:=|[A-Za-z_][\w.']*|[(){}\[\],])")

    def __init__(self, world):
        class Nothing:
            need = {}
        self.types, self.emit = {}, heather.Emitter(world, Nothing, "X86.Syntax.Instr")
        for module in ("X86." + m.replace("/", ".") for m in SYNTAX):
            if module in world.files:
                for d in world.source(module).decls:
                    if d.kind != "def":
                        self.types.setdefault(d.name, []).append(d)

    def heather(self, text):
        self.at, self.toks = 0, self.TOKEN.findall(text)
        assert "".join(self.toks) == re.sub(r"\s", "", text), text
        out = self.app(None)
        assert self.peek() is None, text
        return out

    def peek(self):
        return self.toks[self.at] if self.at < len(self.toks) else None

    def take(self, want=None):
        self.at += 1
        got = self.toks[self.at - 1]
        assert want in (None, got), (want, got, self.toks)
        return got

    def many(self, close, item):
        out = []
        while self.peek() != close:
            out.append(item())
            if self.peek() == ",":
                self.take()
        self.take(close)
        return out

    def app(self, want):
        head = self.peek()
        if head == "some":
            self.take()
            return f"Some({self.atom(want)})"
        if not ("." in head and head[0].isalpha()):
            return self.atom(want)
        *_, ty, ctor = self.take().split(".")
        [d] = [d for d in self.types.get(ty, ()) if any(ctor in names for names, _, _ in d.members)]
        wants, args = self.emit.wants(d, ctor), []
        while self.peek() not in (None, ")", ",", "}", "]"):
            args.append(self.atom(wants[len(args)] if len(args) < len(wants) else None))
        args = self.emit.fill(self.emit.constructor_holes(d, ctor), (), args) if args else []
        return f"{heather.ident(ty)}::{heather.ident(ctor)}" + (f"({', '.join(args)})" if args else "")

    def atom(self, want):
        t = self.take()
        if t == "(":
            parts = self.many(")", lambda: self.app(want))
            return "()" if not parts else parts[0] if len(parts) == 1 else f"MkPair({', '.join(parts)})"
        if t == "[":
            return "[" + ", ".join(self.many("]", lambda: self.app(want))) + "]"
        if t == "{":
            return self.record(want)
        if "#" in t:
            value, width = t.split("#")
            return f"bv({value}, {width})"
        if "." in t:
            self.at, end, toks = 0, self.at, self.toks
            self.toks = [t]
            out = self.app(want)
            self.at, self.toks = end, toks
            return out
        return "None" if t == "none" else t

    def record(self, want):
        depth, names = 0, []
        for i in range(self.at, len(self.toks)):
            t = self.toks[i]
            depth += (t in "{([") - (t in "})]")
            if depth < 0:
                break
            if t == ":=" and depth == 0:
                names.append(self.toks[i - 1])
        found = [d for ds in self.types.values() for d in ds if d.kind == "record" and self.emit.fields_of(d) == names]
        [d] = [want] if want in found else found

        def field():
            name = self.take()
            self.take(":=")
            return f"{heather.ident(name)} = {self.app(self.emit.field_type(d, name))}"
        return f"{heather.ident(d.name)}({', '.join(self.many('}', field))})"


def full_paths(claims):
    """Write out the module of each constructor that shares its name with a function, such as the encoder's `Move::extend`."""
    functions, homes = set(), {}
    for at, _, files in os.walk(f"{REPO}/lib/x86"):
        for file in files:
            path = os.path.join(at, file)
            with open(path) as f:
                text = f.read()
            for t, body in re.findall(r"^namespace (\S+) \{\n(.*?)^\}", text, re.M | re.S):
                functions |= {f"{t}::{name}" for name in re.findall(r"^    fn (\w+)", body, re.M)}
            module = os.path.relpath(path, f"{REPO}/lib").removesuffix(".hthr").replace("/", "::")
            for t, body in re.findall(r"^inductive (\w+)[^\n]*\{\n(.*?)^\}", text, re.M | re.S) if "/Syntax/" in path else ():
                homes |= {f"{t}::{c}": module for c in re.findall(r"^    (\w+)", body, re.M)}
    def write(m):
        return f"{homes[m[0]]}::{m[0]}" if m[0] in homes and m[0] in functions else m[0]
    return [tuple(re.sub(r"(?<!:)\b\w+::\w+\b(?!::)", write, x) for x in c) for c in claims]


def decode(lean, count):
    files = [f"{lean.folder}/X86/{f}.lean" for f in SYNTAX if os.path.exists(f"{lean.folder}/X86/{f}.lean")]
    types = lean_types(lean.folder, files)
    cases = byte_strings(count)
    text = lean.deriving("Repr", needs_first(types, ["X86.Instr"])) + LEAN + """def shown (bs : List Nat) : String := Id.run do
  let bytes := bs.map (BitVec.ofNat 8)
  for n in [1:bs.length + 1] do
    if let some i := decodeBytes dialect (bytes.take n) then
      return s!"{n}\\t{Std.Format.pretty (repr i) 1000000}"
  return "0"
"""
    chunks = [cases[i:i + 50] for i in range(0, len(cases), 50)]
    for i, chunk in enumerate(chunks):
        text += f"def cases{i} : List (List Nat) := {chunk}\n#eval for c in cases{i} do IO.println s!\"CASE{{shown c}}\"\n"
    reader, seen, out = Shown(heather.World(os.path.join(lean.checkout, "x86-model"))), set(), []
    for bs, (n, *shown) in zip(cases, lean.answers(text), strict=True):
        n = int(n)
        if tuple(bs[:n or 15]) in seen:
            continue
        seen.add(tuple(bs[:n or 15]))
        if n:
            out.append((f"decodes{len(out)}", "", f"d({hexes(bs[:n])})", f"Some({reader.heather(shown[0])})", "None"))
        else:
            out.append((f"rejects{len(out)}", "", f"rejects(Nil, {hexes(bs)})", "true", "false"))
    return """import x86::Base::Bits;
import x86::Decode::Decoder;
import x86::Decode::Encodable;
import x86::Encode::Portable;
import x86::State::Mxcsr;
import x86::State::Regs;
import x86::State::Tiles;
import x86::State::X87;
import x86::Syntax::General;
import x86::Syntax::Instr;
import x86::Syntax::Operand;
import x86::Syntax::Simd;
import x86::Syntax::System;
import x86::Syntax::X87Instr;
""" + HEATHER + """fn d(xs: List<Nat>) → Option<Instr> { Encodable::decodeBytes(everything, List::map(|x| bv(x, 8), xs)) }
// No beginning of the bytes is an instruction.
fn rejects(seen, rest: List<Nat>) → Bool {
    match rest generalizing (seen) {
        Nil => !Option::isSome(d(seen)),
        Cons(x, xs) => !Option::isSome(d(seen)) && rejects(append(seen, [x]), xs)
    }
}
""", full_paths(out)


# --- running

def value(small):
    n = random.choice([0, 1, 2**63, 2**64 - 1, 2**31, 2**32 - 1, 0x7F, 0x80, 0xFF, 0x8000,
                       random.getrandbits(64), random.getrandbits(64), random.getrandbits(32), random.getrandbits(8)])
    return n % 256 if small else n


def integer_instruction():
    p = random.choice([[], [0x66], [0x48], [0x40 + byte() % 16], [0x48 + byte() % 8], [0x66, 0x40 + byte() % 16]])
    regs, imm = 0xC0 | byte(), [byte() for _ in range(4)]
    op = random.randrange(8) * 8 + random.randrange(6)
    alu = [op] + ([regs] if op % 8 < 4 else []) + imm
    return p + random.choice([alu, alu, alu, [random.choice([0x80, 0x81, 0x83]), regs] + imm, [random.choice([0xF6, 0xF7]), regs] + imm,
                              [random.choice([0xFE, 0xFF]), regs & 0xCF],
                              random.choice([[0x0F, 0xAF, regs], [0x69, regs] + imm, [0x6B, regs, byte()]])])


def run(lean, count):
    cases = []
    for _ in range(count):
        small = random.random() < .3
        cases.append((integer_instruction(), [value(small) for _ in range(16)], random.getrandbits(7)))
    files = [os.path.join(at, f) for at, _, fs in os.walk(f"{lean.folder}/X86") for f in fs if f.endswith(".lean")]
    types = {t: b for t, b in lean_types(lean.folder, sorted(files)).items() if t.startswith("X86.") and ".Encode" not in t}
    text = lean.deriving("Inhabited", needs_first(types, ["X86.Regs"])) + LEAN + """def names : List Gpr :=
  [.rax, .rcx, .rdx, .rbx, .rsp, .rbp, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]
def flagsOf (n : Nat) : Flags :=
  { cf := n.testBit 0, pf := n.testBit 1, af := n.testBit 2, zf := n.testBit 3, sf := n.testBit 4
    of := n.testBit 5, df := n.testBit 6 }
def drive (s : Nat) : Nat → Prog (Unit × Regs) → Prog (Unit × Regs)
  | n + 1, .ask (.any b) k => drive (s / 2) n (k (s % (b + 1)))
  | n + 1, .ask (.choice _) k => drive (s / 2) n (k (s % 2 == 1))
  | _, p => p
def go (bs vs : List Nat) (f : Nat) : String := Id.run do
  let bytes := bs.map (BitVec.ofNat 8)
  for n in [1:bs.length + 1] do
    if let some (.arithmetic i) := decodeBytes dialect (bytes.take n) then
      let gpr := (names.zip vs).foldl (fun t p => t.set p.1 (BitVec.ofNat 64 p.2)) (default : Regs).gpr
      let r := { (default : Regs) with gpr := gpr, flags := flagsOf f }
      return match drive (f * 77 + 5) 40 (i.run ⟨cpu, r⟩ r) with
        | .ret (_, t) => s!"{n}\\tdone({names.map fun g => (t.gpr.get g).toNat}, {t.flags.toBits.toNat})"
        | .exit _ => s!"{n}\\texits"
        | .ask .. => s!"{n}\\tasks"
  return "0\\t"
"""
    for i, (b, v, f) in enumerate(cases):
        text += f"def c{i} : List Nat × List Nat × Nat := ({b}, {v}, {f})\n"
    text += f"#eval for (b, v, f) in [{', '.join(f'c{i}' for i in range(len(cases)))}] do IO.println s!\"CASE{{go b v f}}\"\n"
    out = []
    for (b, v, f), (n, shown) in zip(cases, lean.answers(text), strict=True):
        if int(n):
            wrong = re.sub(r"\((\[)(\d+)", lambda m: f"([{int(m[2]) ^ 1}", shown) if "(" in shown else "asks"
            out.append((f"runs{len(out)}", "(r: Regs)", f"go(r, {hexes(b[:int(n)])}, {v}, {f})", shown, wrong))
    return """import x86::Base::Table;
import x86::Decode::Encodable;
import x86::Encode::Portable;
import x86::Init::Basic;
import x86::Insn::General::Arithmetic;
""" + HEATHER + """fn names → List<Gpr> { [Gpr::rax, Gpr::rcx, Gpr::rdx, Gpr::rbx, Gpr::rsp, Gpr::rbp, Gpr::rsi, Gpr::rdi, Gpr::r8, Gpr::r9, Gpr::r10, Gpr::r11, Gpr::r12, Gpr::r13, Gpr::r14, Gpr::r15] }
fn load(t: Table<Gpr, Bits(64)>, xs: List<Gpr>, vs: List<Nat>) → Table<Gpr, Bits(64)> {
    match xs generalizing (t, vs) { Nil => t, Cons(x, rest) => match vs { Nil => t, Cons(v, more) => load(Table::set(t, x, bv(v, 64)), rest, more) } }
}
fn flagsOf(n: Nat) → Flags {
    let bit = |i: Nat| BitVec::getLsbD(bv(n, 7), i);
    Flags(cf = bit(0), pf = bit(1), af = bit(2), zf = bit(3), sf = bit(4), of = bit(5), df = bit(6))
}
// Answer questions about results that the manuals leave open with the binary digits of s.
fn drive(n, s: Nat, p: Prog<Pair<Unit, Regs>>) → Prog<Pair<Unit, Regs>> {
    match n generalizing (s, p) {
        0 => p,
        Succ(m) => match p {
            ask(q, k) => match q generalizing (k) {
                any(b) => drive(m, s / 2, k(s % (b + 1))),
                choice(_) => drive(m, s / 2, k(beq(s % 2, 1))),
                _ => p
            },
            _ => p
        }
    }
}
inductive Outcome { done(gprs: List<Nat>, flags: Nat), exits, asks, undecoded }
// Decode the bytes and run them on these registers and flags. The rest of the state is `r`.
fn go(r: Regs, bs, vs: List<Nat>, f: Nat) → Outcome {
    let start = r with { gpr = load(r.gpr, names, vs), flags = flagsOf(f) };
    match Encodable::decodeBytes(everything, List::map(|x| bv(x, 8), bs)) {
        None => undecoded,
        Some(i) => match i {
            arithmetic(a) => match drive(40, f * 77 + 5, Arithmetic::run(a, Env(cpu = chip, start = start), start)) {
                ret(x) => done(List::map(|g| Bits::toNat(Table::get(x.snd.gpr, g)), names), Bits::toNat(Flags::toBits(x.snd.flags))),
                exit(_) => exits,
                ask(_, _) => asks
            },
            _ => undecoded
        }
    }
}
""", out


# --- any instruction

# The two sides say the same. `mix` makes one number of many. `drive` answers
# requests with numbers that follow from `s`, and mixes what was asked into `h`.
STEP_LEAN = """def mix (h x : Nat) : Nat := (h * 1000003 + x + 1) % 2305843009213693951
def next (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
def wide (n s : Nat) : Bits n := Bits.ofNat n (s * 0x9E3779B97F4A7C15F39CC0605CEDC8341082276BF3A27251F86C6A11D0C18E95)
def chip (amd : Bool) : CpuModel := { cpu with vendor := if amd then .amd else .intel }
def state (user : Bool) (gs vs ms xs : List Nat) (flags mxcsr status : Nat) : Regs :=
  let ring := if user then ring3 else ring0
  let data := Segment.flatData (.ofBits (if user then 0x2B#16 else 0x18#16)) ring
  { gpr := .ofFn fun g => Bits.ofNat 64 (gs.getD g.number 0)
    vec := .ofFn fun v => Bits.ofNat 512 (vs.getD (v.toNat % 5) 0), mask := .ofFn fun k => Bits.ofNat 64 (ms.getD (k.number.toNat % 3) 0)
    rip := 0x401000#64, flags := .ofBits (Bits.ofNat 64 flags), systemFlags := .ofBits 0x202#64
    mxcsr := .ofBits (Bits.ofNat 32 mxcsr), pkru := 0#32, ssp := 0x7000#64
    x87 := { reg := .ofFn fun i => Bits.ofNat 80 (xs.getD (i.toNat % 5) 0), inUse := .ofFn fun i => status.testBit i.toNat
             control := .ofBits 0x37F#16, status := .ofBits (Bits.ofNat 16 status)
             lastOpcode := 0#11, lastIp := 0#64, lastData := 0#64, lastCs := 0#16, lastDs := 0#16 }
    tiles := .initial
    cs := .flatCode64 (.ofBits (if user then 0x33#16 else 0x10#16)) ring
    ss := data, ds := data, es := data, fs := { data with base := 0x5000#64 }, gs := { data with base := 0x6000#64 }
    ldtr := .empty (.null ring0), tr := ⟨⟨.null ring0, ⟨0#64, 0xFFFF#32⟩, 0x8B#16⟩, .b32⟩
    gdtr := ⟨0x1000#64, 0x7F#16⟩, idtr := ⟨0x2000#64, 0xFFF#16⟩, cpl := ring
    cr0 := .ofBits 0x80050033#64, cr2 := 0#64, cr3 := .ofBits 0x9000#64, cr4 := .ofBits 0x450620#64, cr8 := 0#4
    xcr0 := { x87 := true, sse := true, avx := true, bndregs := false, bndcsr := false, opmask := true, zmmHi256 := true
              hi16Zmm := true, pkru := true, tilecfg := true, tiledata := true, apx := false }
    efer := .known 0xD01#64, debug := .initial, xss := 0#64
    xfd := 0#64, xfdErr := 0#64, pkrs := 0#32, uintr := .initial, virt := .initial, pasid := 0#64, userMsrCtl := 0#64
    star := .ofBits 0x23001000000000#64, lstar := 0x3000#64, cstar := 0x3100#64, fmask := 0x700#64, kernelGsBase := 0x8000#64
    sysenter := ⟨.null ring0, 0#64, 0#64, 0#16⟩, tscAux := 7#32, tscAdjust := 0#64
    cet := .initial, fred := .initial, pat := 0x0007040600070406#64, hidden := .initial }
def segments (r : Regs) : List Nat :=
  [r.es, r.cs, r.ss, r.ds, r.fs, r.gs].flatMap fun s => [s.selector.toBits.toNat, s.base.toNat, s.limit.toNat, s.dpl.toNat, s.spareBits.toNat]
def parts (r : Regs) : List Nat :=
  ((List.range 32).map fun n => (r.gpr.get (Gpr.ofNumber n)).toNat)
    ++ [r.rip.toNat, r.rflags.toNat, r.mxcsr.toBits.toNat, r.pkru.toNat, r.ssp.toNat, r.cpl.toNat, r.cr0.toBits.toNat, r.cr2.toNat,
        r.cr3.toBits.toNat, r.cr4.toBits.toNat, r.cr8.toNat, r.xcr0.toBits.toNat, r.efer.toBits.toNat, r.xss.toNat, r.kernelGsBase.toNat]
    ++ ((List.range 8).map fun n => (r.x87.reg.get (Bits.ofNat 3 n)).toNat)
    ++ [r.x87.shortTags.toNat, r.x87.statusWord.toNat, r.x87.control.toBits.toNat, r.x87.lastOpcode.toNat, r.x87.lastIp.toNat, r.x87.lastData.toNat]
    ++ ((List.range 32).map fun n => (r.vec.get (Bits.ofNat 5 n)).toNat)
    ++ ((List.range 8).map fun n => (r.mask.get ⟨Bits.ofNat 3 n⟩).toNat)
    ++ segments r ++ [r.gdtr.base.toNat, r.idtr.base.toNat, r.debug.dr6.toBits.toNat, r.debug.dr7.toBits.toNat]
    ++ [r.tiles.palette.toNat, r.tiles.startRow.toNat] ++ r.monitored
def mixAll (h : Nat) (xs : List Nat) : Nat := xs.foldl mix h
def stops : Exit → Nat
  | .raise e => 100 + e.vector.toNat
  | .stop _ => 1
  | .resume => 2
  | .stuck _ => 3
def drive : Nat → Nat → Nat → Regs → Prog (Unit × Regs) → Nat × Nat
  | _, _, h, r, .ret (_, t) => (0, mixAll (mixAll h (parts r)) (parts t))
  | _, _, h, r, .exit x => (stops x, mixAll h (parts r))
  | 0, _, h, _, .ask .. => (4, h)
  | n + 1, s, h, r, .ask (.any b) k => drive n (next s) (mix h b) r (k (s % (b + 1)))
  | n + 1, s, h, r, .ask (.choice _) k => drive n (next s) (mix h 2) r (k (s % 2 == 1))
  | n + 1, s, h, r, .ask (.translate la _) k => drive n (next s) (mix h la.toNat) r (k (.ok (la.toNat % 2 ^ 46)))
  | n + 1, s, h, r, .ask (.translatePhysical a _) k => drive n (next s) (mix h a) r (k (.ok a))
  | _ + 1, _, h, _, .ask (.fetch _) _ => (5, h)
  | n + 1, s, h, r, .ask (.load loc) k => drive n (next s) (mixAll h loc) r (k (wide _ s))
  | n + 1, s, h, r, .ask (.store _ bytes) k => drive n (next s) (bytes.foldl (fun h x => mix (mix h x.1) x.2.toNat) h) r (k ())
  | n + 1, s, h, r, .ask (.rmw _ loc f) k => drive n (next s) (mix (mixAll h loc) (f (wide _ s)).toNat) r (k (wide _ s))
  | n + 1, s, h, r, .ask (.fence _) k => drive n (next s) (mix h 9) r (k ())
  | n + 1, s, h, r, .ask (.persist f) k => drive n (next s) (mix h 10) (f r) (k ())
  | n + 1, s, h, r, .ask (.changeTlb _) k => drive n (next s) (mix h 11) r (k ())
  | n + 1, s, h, r, .ask .readApic k => drive n (next s) (mix h 12) r (k .idle)
  | n + 1, s, h, r, .ask (.writeApic _) k => drive n (next s) (mix h 13) r (k ())
  | n + 1, s, h, r, .ask (.platform (.readMsr i)) k => drive n (next s) (mix h i.toNat) r (k (some (wide _ s)))
  | n + 1, s, h, r, .ask (.platform (.writeMsr i v)) k => drive n (next s) (mix (mix h i.toNat) v.toNat) r (k ())
  | n + 1, s, h, r, .ask (.platform (.portIn p)) k => drive n (next s) (mix h p.number.toNat) r (k (wide _ s))
  | n + 1, s, h, r, .ask (.platform (.portOut p v)) k => drive n (next s) (mix (mix h p.number.toNat) v.toNat) r (k ())
  | n + 1, s, h, r, .ask (.platform .random) k => drive n (next s) (mix h 14) r (k (if s % 4 == 0 then none else some (wide _ s)))
  | n + 1, s, h, r, .ask (.platform .clock) k => drive n (next s) (mix h 15) r (k s)
  | _ + 1, _, h, _, .ask (.platform _) _ => (6, h)
  | _ + 1, _, h, _, .ask (.virt _) _ => (7, h)
"""
STEP_HEATHER = """fn mix(h, x: Nat) → Nat { (h * 1000003 + x + 1) % 2305843009213693951 }
fn next(s: Nat) → Nat { (s * 6364136223846793005 + 1442695040888963407) % 18446744073709551616 }
fn wide(n, s: Nat) → Bits(n) { Bits::ofNat(n, s * 0x9E3779B97F4A7C15F39CC0605CEDC8341082276BF3A27251F86C6A11D0C18E95) }
fn made(amd: Bool) → CpuModel { chip with { vendor = if amd { Vendor::amd } else { Vendor::intel } } }
fn state(user: Bool, gs, vs, ms, xs: List<Nat>, flags, mxcsr, status: Nat) → Regs {
    let ring = if user { Segment::ring3 } else { Segment::ring0 };
    let data = Segment::flatData(Selector::ofBits(if user { bv(0x2B, 16) } else { bv(0x18, 16) }), ring);
    let null = Selector::null(Segment::ring0);
    Regs(
        user = UserRegs(
            gpr = Table::ofFn(|g: Gpr| Bits::ofNat(64, List::getD(gs, Gpr::number(g), 0))),
            vec = Table::ofFn(|v: VReg| Bits::ofNat(512, List::getD(vs, Bits::toNat(v) % 5, 0))),
            mask = Table::ofFn(|k: KReg| Bits::ofNat(64, List::getD(ms, Bits::toNat(k.number) % 3, 0))),
            rip = bv(0x401000, 64), flags = Flags::ofBits(Bits::ofNat(64, flags)), systemFlags = SystemFlags::ofBits(bv(0x202, 64)),
            mxcsr = Mxcsr::ofBits(Bits::ofNat(32, mxcsr)), pkru = bv(0, 32), ssp = bv(0x7000, 64),
            x87 = X87(reg = Table::ofFn(|i: Bits(3)| Bits::ofNat(80, List::getD(xs, Bits::toNat(i) % 5, 0))),
                inUse = Table::ofFn(|i: Bits(3)| BitVec::getLsbD(bv(status, 16), Bits::toNat(i))),
                control = X87Control::ofBits(bv(0x37F, 16)), status = X87Status::ofBits(Bits::ofNat(16, status)),
                lastOpcode = bv(0, 11), lastIp = bv(0, 64), lastData = bv(0, 64), lastCs = bv(0, 16), lastDs = bv(0, 16)),
            tiles = Tiles::initial,
            cs = Segment::flatCode64(Selector::ofBits(if user { bv(0x33, 16) } else { bv(0x10, 16) }), ring),
            ss = data, ds = data, es = data, fs = data with { base = bv(0x5000, 64) }, gs = data with { base = bv(0x6000, 64) }),
        system = SystemRegs(
            ldtr = SystemSegment::empty(null),
            tr = Tss(toSystemSegment = SystemSegment(selector = null, table = SystemTable(base = bv(0, 64), limit = bv(0xFFFF, 32)), accessRights = bv(0x8B, 16)), size = Size16To32::b32),
            gdtr = TableRegister(base = bv(0x1000, 64), limit = bv(0x7F, 16)), idtr = TableRegister(base = bv(0x2000, 64), limit = bv(0xFFF, 16)), cpl = ring,
            cr0 = Cr0::ofBits(bv(0x80050033, 64)), cr2 = bv(0, 64), cr3 = Cr3::ofBits(bv(0x9000, 64)), cr4 = Cr4::ofBits(bv(0x450620, 64)), cr8 = bv(0, 4),
            xcr0 = Xcr0(x87 = true, sse = true, avx = true, bndregs = false, bndcsr = false, opmask = true, zmmHi256 = true,
                hi16Zmm = true, pkru = true, tilecfg = true, tiledata = true, apx = false),
            efer = Efer::known(bv(0xD01, 64)), debug = Debug::initial, xss = bv(0, 64), xfd = bv(0, 64), xfdErr = bv(0, 64), pkrs = bv(0, 32),
            uintr = Uintr::initial, virt = Virt::initial, pasid = bv(0, 64), userMsrCtl = bv(0, 64),
            star = Star::ofBits(bv(0x23001000000000, 64)), lstar = bv(0x3000, 64), cstar = bv(0x3100, 64), fmask = bv(0x700, 64), kernelGsBase = bv(0x8000, 64),
            sysenter = Sysenter(cs = null, rsp = bv(0, 64), rip = bv(0, 64), spare = bv(0, 16)), tscAux = bv(7, 32), tscAdjust = bv(0, 64),
            cet = Cet::initial, fred = Fred::initial, pat = bv(0x0007040600070406, 64)),
        hidden = HiddenRegs::initial)
}
fn segment(s: Segment) → List<Nat> { [Bits::toNat(Selector::toBits(s.selector)), Bits::toNat(s.base), Bits::toNat(s.limit), Bits::toNat(s.dpl), Bits::toNat(s.spareBits)] }
fn upto(n: Nat) → List<Nat> { List::range(n) }
fn parts(r: Regs) → List<Nat> {
    List::flatten([
        List::map(|n| Bits::toNat(Table::get(r.gpr, Gpr::ofNumber(n))), upto(32)),
        [Bits::toNat(r.rip), Bits::toNat(Regs::rflags(r)), Bits::toNat(Mxcsr::toBits(r.mxcsr)), Bits::toNat(r.pkru), Bits::toNat(r.ssp), Bits::toNat(r.cpl),
            Bits::toNat(Cr0::toBits(r.cr0)), Bits::toNat(r.cr2), Bits::toNat(Cr3::toBits(r.cr3)), Bits::toNat(Cr4::toBits(r.cr4)), Bits::toNat(r.cr8),
            Bits::toNat(Xcr0::toBits(r.xcr0)), Bits::toNat(Efer::toBits(r.efer)), Bits::toNat(r.xss), Bits::toNat(r.kernelGsBase)],
        List::map(|n| Bits::toNat(Table::get(r.x87.reg, Bits::ofNat(3, n))), upto(8)),
        [Bits::toNat(X87::shortTags(r.x87)), Bits::toNat(X87::statusWord(r.x87)), Bits::toNat(X87Control::toBits(r.x87.control)), Bits::toNat(r.x87.lastOpcode),
            Bits::toNat(r.x87.lastIp), Bits::toNat(r.x87.lastData)],
        List::map(|n| Bits::toNat(Table::get(r.vec, Bits::ofNat(5, n))), upto(32)),
        List::map(|n| Bits::toNat(Table::get(r.mask, KReg(number = Bits::ofNat(3, n)))), upto(8)),
        segment(r.es), segment(r.cs), segment(r.ss), segment(r.ds), segment(r.fs), segment(r.gs),
        [Bits::toNat(r.gdtr.base), Bits::toNat(r.idtr.base), Bits::toNat(Dr6::toBits(r.debug.dr6)), Bits::toNat(Dr7::toBits(r.debug.dr7))],
        [Bits::toNat(r.tiles.palette), Bits::toNat(r.tiles.startRow)],
        r.monitored])
}
fn mixAll(h: Nat, xs: List<Nat>) → Nat { List::foldl(mix, h, xs) }
fn stops(x: Exit) → Nat { match x { raise(e) => 100 + Bits::toNat(Exception::vector(e)), stop(_) => 1, resume => 2, stuck(_) => 3 } }
// Answer the requests of p with numbers that follow from s. h stands for all that was asked, and r for the saved registers.
fn drive(n, s, h: Nat, r: Regs, p: Prog<Pair<Unit, Regs>>) → Pair<Nat, Nat> {
    match n generalizing (s, h, r, p) {
        0 => match p { ret(x) => MkPair(0, mixAll(mixAll(h, parts(r)), parts(x.snd))), exit(x) => MkPair(stops(x), mixAll(h, parts(r))), ask(_, _) => MkPair(4, h) },
        Succ(m) => match p {
            ret(x) => MkPair(0, mixAll(mixAll(h, parts(r)), parts(x.snd))),
            exit(x) => MkPair(stops(x), mixAll(h, parts(r))),
            ask(q, k) => match q generalizing (k) {
                any(b) => drive(m, next(s), mix(h, b), r, k(s % (b + 1))),
                choice(_) => drive(m, next(s), mix(h, 2), r, k(beq(s % 2, 1))),
                translate(la, _) => drive(m, next(s), mix(h, Bits::toNat(la)), r, k(Translation::ok(Bits::toNat(la) % 70368744177664))),
                translatePhysical(a, _) => drive(m, next(s), mix(h, a), r, k(Translation::ok(a))),
                fetch(_) => MkPair(5, h),
                load(loc) => drive(m, next(s), mixAll(h, loc), r, k(wide(8 * List::length(loc), s))),
                store(_, bytes) => drive(m, next(s), List::foldl(|h, x| mix(mix(h, x.fst), Bits::toNat(x.snd)), h, bytes), r, k(())),
                rmw(_, loc, f) => { let old: Loc::Value(loc) = wide(8 * List::length(loc), s); drive(m, next(s), mix(mixAll(h, loc), Bits::toNat(f(old))), r, k(old)) },
                fence(_) => drive(m, next(s), mix(h, 9), r, k(())),
                persist(f) => drive(m, next(s), mix(h, 10), f(r), k(())),
                changeTlb(_) => drive(m, next(s), mix(h, 11), r, k(())),
                readApic => drive(m, next(s), mix(h, 12), r, k(Apic::idle)),
                writeApic(_) => drive(m, next(s), mix(h, 13), r, k(())),
                platform(q) => match q generalizing (k) {
                    readMsr(i) => drive(m, next(s), mix(h, Bits::toNat(i)), r, k(Some(wide(64, s)))),
                    writeMsr(i, v) => drive(m, next(s), mix(mix(h, Bits::toNat(i)), Bits::toNat(v)), r, k(())),
                    portIn(p) => drive(m, next(s), mix(h, Bits::toNat(p.number)), r, k(wide(_, s))),
                    portOut(p, v) => drive(m, next(s), mix(mix(h, Bits::toNat(p.number)), Bits::toNat(v)), r, k(())),
                    random => drive(m, next(s), mix(h, 14), r, k(if beq(s % 4, 0) { None } else { Some(wide(64, s)) })),
                    clock => drive(m, next(s), mix(h, 15), r, k(s)),
                    _ => MkPair(6, h)
                },
                virt(_) => MkPair(7, h)
            }
        }
    }
}
// Decode the bytes, and carry the instruction out from this state. 9 says that they are no instruction.
fn go(user, amd: Bool, bytes, gs, vs, ms, xs: List<Nat>, flags, mxcsr, status, s: Nat) → Pair<Nat, Nat> {
    let r = state(user, gs, vs, ms, xs, flags, mxcsr, status);
    match Encodable::decodeBytes(everything, List::map(|x| bv(x, 8), bytes)) {
        None => MkPair(9, 0),
        Some(i) => drive(120, s, 0, r, Instr::run(i, Env(cpu = made(amd), start = r), r with { rip = r.rip + Bits::ofNat(64, List::length(bytes)) }))
    }
}
"""


def lanes(width, picks):
    """A register full of numbers of one width."""
    return sum(random.choice(picks) % 2**width << at for at in range(0, 512, width))


def vectors():
    singles = [0, 1 << 31, 0x3F800000, 0xBF800000, 0x40490FDB, 0x7F800000, 0xFF800000, 0x7FC00000, 0x7F800001, 1, 0x00800000, 0x4B000000, 0x3E99999A,
               random.getrandbits(32), random.getrandbits(32)]
    doubles = [0, 1 << 63, 0x3FF << 52, 0xBFF << 52, 0x400921FB54442D18, 0x7FF << 52, 0x7FF8 << 48, 1, 1 << 52, 0x4330 << 48, random.getrandbits(64),
               (0x3FF << 52) + random.getrandbits(52), (0x3E0 + random.randrange(64) << 52) + random.getrandbits(52)]
    small = [0, 1, 0x7F, 0x80, 0xFF, 2, 0x55, random.getrandbits(8), random.getrandbits(8)]
    return [lanes(32, singles), lanes(64, doubles), lanes(8, small), random.getrandbits(512), random.choice([0, lanes(32, singles), lanes(16, small)])]


def x87_values():
    def number(e, m):
        return random.getrandbits(1) << 79 | e << 64 | m
    return [number(0x3FFF, 1 << 63), number(random.randrange(0x3FF0, 0x4010), 1 << 63 | random.getrandbits(63)), number(0, 0),
            random.choice([number(0x7FFF, 1 << 63), number(0x7FFF, 3 << 62), number(0, 1), number(0x4005, 5 << 61)]), random.getrandbits(80)]


def step(lean, count):
    # Decode far more than is needed, and take as many of each family.
    pool = byte_strings(max(count * 8, 12000))
    pool += [bytes(head + [random.getrandbits(8) for _ in range(12)]) for _ in range(8) for head in RARE]
    pool = [list(b) for b in dict.fromkeys(tuple(b) for b in pool)]
    files = [os.path.join(at, f) for at, _, fs in os.walk(f"{lean.folder}/X86") for f in fs if f.endswith(".lean")]
    types = lean_types(lean.folder, files)
    families = re.findall(r"^  \| (\w+) \(", types["X86.Instr"], re.M)
    text = LEAN + "def family : Instr → String\n" + "".join(f'  | .{f} .. => "{f}"\n' for f in families) + """def shown (bs : List Nat) : String := Id.run do
  let bytes := bs.map (BitVec.ofNat 8)
  for n in [1:bs.length + 1] do
    if let some i := decodeBytes dialect (bytes.take n) then return s!"{n}\\t{family i}"
  return "0\\t"
"""
    def sort(part):
        return lean.answers(text + "".join(f"#eval for c in ({part[i:i + 100]} : List (List Nat)) do IO.println s!\"CASE{{shown c}}\"\n"
                                           for i in range(0, len(part), 100)))
    with ThreadPoolExecutor(lean.jobs) as threads:
        parts = [pool[i::lean.jobs] for i in range(lean.jobs)]
        sorted_pool = [(bs, a) for part, out in zip(parts, threads.map(sort, parts)) for bs, a in zip(part, out, strict=True)]
    by_family = {}
    for bs, (n, family) in sorted_pool:
        if int(n):
            by_family.setdefault(family, []).append(bs[:int(n)])
    chosen = []
    while len(chosen) < count and any(by_family.values()):
        for xs in by_family.values():
            if xs:
                chosen.append(xs.pop())
    chosen = chosen[:count]
    print("families without a sample:", ", ".join(f for f in families if f not in by_family) or "none")
    cases = []
    for bs in chosen:
        def number():
            return random.choice([random.randrange(2**12), random.randrange(2**40), random.randrange(2**40) & ~63, value(False)])
        mxcsr = random.choice([0x1F80, 0x1F80, 0x9FC0, 0x3F80, 0x7F80, 0x1F00])
        gprs = [number() for _ in range(16)]
        if {0xF2, 0xF3} & set(bs[:-1]) and 0xA4 <= bs[-1] <= 0xAF:
            gprs[1] = random.randrange(24)  # a repeated string instruction may prepare all RCX elements at once
        cases.append((random.random() < .7, random.random() < .4, bs, gprs, vectors(),
                      [random.choice([0, 1, 2**64 - 1, random.getrandbits(64)]) for _ in range(3)], x87_values(),
                      random.getrandbits(12) & 0xCD5, mxcsr, random.choice([0, random.randrange(8) << 11]) | random.choice([0, 0, 0x0100]), random.getrandbits(64)))
    text = LEAN + STEP_LEAN + """def go (user amd : Bool) (bytes gs vs ms xs : List Nat) (flags mxcsr status s : Nat) : String :=
  let r := state user gs vs ms xs flags mxcsr status
  match decodeBytes dialect (bytes.map (BitVec.ofNat 8)) with
  | none => "9\\t0"
  | some i =>
    let (n, h) := drive 120 s 0 r (i.run ⟨chip amd, r⟩ { r with rip := r.rip + Bits.ofNat 64 bytes.length })
    s!"{n}\\t{h}"
"""
    evals = []
    for user, amd, *rest in cases:
        evals.append(f'#eval IO.println s!"CASE{{go {str(user).lower()} {str(amd).lower()} {" ".join(map(str, rest))}}}"\n')
    out, kinds = [], {}
    for (user, amd, bs, *rest), answer in zip(cases, lean.each(text, evals), strict=True):
        if not answer:
            print("no answer from Lean:", " ".join(f"{b:02X}" for b in bs), rest[0])
            continue
        n, h = answer
        kinds[n] = kinds.get(n, 0) + 1
        args = ", ".join([str(user).lower(), str(amd).lower(), hexes(bs), *map(str, rest)])
        out.append((f"steps{len(out)}", "", f"go({args})", f"MkPair({n}, {h})", f"MkPair({n}, {int(h) ^ 1})"))
    print("how they end:", ", ".join(f"{k}: {v}" for k, v in sorted(kinds.items(), key=lambda x: int(x[0]))))
    return "".join(f"import x86::{m};\n" for m in STEP_IMPORTS) + HEATHER + STEP_HEATHER, out


# --- the hand-written base

# Lean, Heather, and what comes out. `a` and `b` are words of n bits, and `k` is a number.
WORDS = [("a + b", "a + b", "w"), ("a - b", "a - b", "w"), ("a * b", "a * b", "w"), ("a / b", "a / b", "w"), ("a % b", "a % b", "w"),
         ("a &&& b", "a & b", "w"), ("a ||| b", "a | b", "w"), ("a ^^^ b", "a ^ b", "w"), ("~~~a", "BitVec::complement(a)", "w"),
         ("-a", "BitVec::neg(a)", "w"), ("a <<< k", "a << k", "w"), ("a >>> k", "a >> k", "w"),
         ("a.sshiftRight k", "BitVec::sshiftRight(a, k)", "w"), ("a.signExtend k", "BitVec::signExtend(k, a)", "w"),
         ("a.setWidth k", "BitVec::setWidth(k, a)", "w"), ("a ++ b", "BitVec::append(a, b)", "w"),
         ("a.getLsbD k", "BitVec::getLsbD(a, k)", "b"), ("a == b", "beq(a, b)", "b"), ("a != b", "bne(a, b)", "b"),
         ("a.toInt", "BitVec::toInt(a)", "i")]
INTS = [("i + j", "i + j", "i"), ("i - j", "i - j", "i"), ("i * j", "i * j", "i"), ("i % j", "i % j", "i"),
        ("decide (i < j)", "blt(i, j)", "b"), ("decide (i ≤ j)", "ble(i, j)", "b")]
NATS = [("k / l", "k / l", "n"), ("k % l", "k % l", "n"), ("k - l", "k - l", "n"), ("k ^ (l % 9)", "pow(k, l % 9)", "n"),
        ("k == l", "beq(k, l)", "b"), ("decide (k < l)", "blt(k, l)", "b"), ("decide (k ≤ l)", "ble(k, l)", "b")]


def base(lean, count):
    def integer(text):
        n = int(text)
        return f"OfNat({n})" if n >= 0 else f"NegSucc({-n - 1})"
    lines, out = ["def withWidth {w : Nat} (r : BitVec w) := (r.toNat, w)"], []
    for at in range(count):
        n = random.choice([0, 1, 2, 7, 8, 13, 16, 64, 64, 80])
        a, b = (random.choice([0, 1, 2**n - 1, 2**n >> 1, random.getrandbits(n), random.getrandbits(n)]) % 2**n for _ in range(2))
        k, l = (random.choice([0, 1, n, max(n, 1) - 1, n + 3, random.randrange(100)]) for _ in range(2))
        i, j = (random.choice([0, 1, -1, 7, -7, random.randrange(-300, 300), random.randrange(-2**70, 2**70)]) for _ in range(2))
        # Go through the operations in turn, so that none is left out.
        kind, ops = [("w", WORDS), ("i", INTS), ("n", NATS)][0 if at % 4 < 2 else at % 4 - 1]
        left, right, gives = ops[(at // 4 * 2 + at % 2 if kind == "w" else at // 4) % len(ops)]
        shown = {"w": f"withWidth ({left})"}.get(gives, left)
        lines.append(f'#eval let (a, b) := ({a}#{n}, {b}#{n}); let (k, l) := ({k}, {l}); let (i, j) : Int × Int := ({i}, {j}); '
                     f'IO.println s!"CASE{{{shown}}}"')
        words = f"let a = bv({a}, {n}); let b = bv({b}, {n}); let k: Nat = {k}; let l: Nat = {l}; let i = {integer(i)}; let j = {integer(j)}; "
        out.append((words, right, gives, n))
    claims = []
    for at, ((words, right, gives, n), [shown]) in enumerate(zip(out, lean.answers("\n".join(lines) + "\n"), strict=True)):
        if gives == "w":
            # Say the width too, so that it is compared.
            number, width = re.findall(r"\d+", shown)
            right, want, wrong = f"BitVec::toNat(n = {width}, {right})", number, str(int(number) + 1)
        elif gives == "i":
            want, wrong = integer(shown), integer(str(int(shown) + 1))
        elif gives == "n":
            want, wrong = shown, str(int(shown) + 1)
        else:
            want, wrong = shown, {"true": "false", "false": "true"}[shown]
        claims.append((f"base{at}", "", f"{{ {words}{right} }}", want, wrong))
    return """import std::num::int;
import std::num::nat;
import x86::Base::Prelude;
import x86::Init::Basic;
import x86::Std::BitVec;
import x86::Std::Int;
import x86::Std::Nat;
""", claims


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("checkout")
    p.add_argument("what", choices=["decode", "run", "step", "base"])
    p.add_argument("--seed", type=int, default=1)
    p.add_argument("--count", type=int, default=1000)
    p.add_argument("--jobs", type=int, default=6)
    p.add_argument("--lean")
    p.add_argument("--toolchain")
    p.add_argument("--keep")
    p.add_argument("--spoil", action="store_true")
    a = p.parse_args()
    random.seed(a.seed)
    lean = Lean(a.jobs, a.checkout, os.path.abspath(a.lean or os.path.join(a.checkout, "x86-model/x86/lean")), a.toolchain)
    head, claims = {"decode": decode, "run": run, "step": step, "base": base}[a.what](lean, a.count)
    theorems = [f"theorem {name}{params}: {left} == {wrong if a.spoil else right} {{ Refl() }}" for name, params, left, right, wrong in claims]
    if a.keep:
        with open(a.keep, "w") as f:
            f.write(f"// {len(theorems)} random instructions, with the answers of Rattle's own Lean model.\n"
                    f"// Written by scripts/rattle-import/compare.py {a.what} --seed {a.seed} --count {a.count}.\n" + head + "\n".join(theorems) + "\n")
    # A spoiled file must fail at every theorem, so check those one by one.
    size = 1 if a.spoil else 50
    with tempfile.TemporaryDirectory() as folder, ThreadPoolExecutor(a.jobs) as pool:
        def check(i):
            """The errors in one file, each found with the theorems before it taken out."""
            left, errors = theorems[i:i + size], []
            while left:
                r = check_once(i, left)
                if not r.returncode:
                    break
                shown = r.stdout + r.stderr
                name = re.search(r"^theorem (\w+)", shown, re.M)
                errors.append((name and name[1], shown))
                if a.spoil or not name:
                    break
                left = [x for x in left if not re.match(rf"theorem {name[1]}\b", x)]
            return errors

        def check_once(i, some):
            path = os.path.join(folder, f"compare{i}.hthr")
            with open(path, "w") as f:
                f.write(head + "\n".join(some) + "\n")
            return subprocess.run([f"{REPO}/scripts/capped", f"{REPO}/target/release/heather", "check", path, "--root", f"{REPO}/lib",
                                   "--cache", f"{REPO}/target/k1-cache"], capture_output=True, text=True)
        # The first run fills the cache for the others.
        starts = range(0, len(theorems), size)
        results = [check(starts[0])] + list(pool.map(check, starts[1:]))
    failed = [r for r in results if r]
    print(f"{len(theorems)} theorems in {len(results)} files, {len(failed)} files failed")
    if a.spoil:
        sys.exit(len(failed) != len(results))
    errors = [(name, (re.search("error: (.*)", shown) or [shown, shown])[1][:300]) for r in failed for name, shown in r]
    for name, error in errors:
        print(f"{name}: {'not decided, too much work for the kernel' if 'ran out of steps' in error else error}")
    sys.exit(any("ran out of steps" not in error for _, error in errors))

if __name__ == "__main__":
    main()
