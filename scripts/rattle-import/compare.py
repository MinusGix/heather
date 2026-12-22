#!/usr/bin/env python3
"""Compare lib/x86 with Rattle's own Lean model on random instructions.

    compare.py RATTLE_CHECKOUT decode|run|base [--seed N] [--count N] [--keep FILE] [--spoil]

First run this in the checkout's x86-model/x86/lean:

    lake build X86.Decode.Encodable X86.Insn.General.Arithmetic

To use another Lean version, copy that folder with its links followed (cp -rL),
remove lean-toolchain from the copy, build there, and pass `--lean COPY
--toolchain leanprover/lean4:v4.36.0`.

`decode` samples byte strings from every opcode map, and `run` samples integer
instructions with register values and flags. `base` samples the operations on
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
    def __init__(self, checkout, folder, toolchain):
        self.checkout, self.folder, self.lake = checkout, folder, ["lake"] + ([f"+{toolchain}"] if toolchain else [])

    def run(self, text):
        head = "import X86.Decode.Encodable\nimport X86.Insn.General.Arithmetic\nopen X86 X86.Decode X86.Insn\nset_option maxErrors 100000\nset_option linter.unusedVariables false\n"
        with tempfile.NamedTemporaryFile("w", suffix=".lean") as f:
            f.write(head + text)
            f.flush()
            return subprocess.run(self.lake + ["env", "lean", f.name], cwd=self.folder, capture_output=True, text=True).stdout

    def deriving(self, name, order):
        """`deriving` lines for the types that allow it."""
        while order:
            out = self.run("".join(f"deriving instance {name} for {t}\n" for t in order))
            bad = {int(n) - 6 for n in re.findall(r"^\S+?:(\d+):\d+: error", out, re.M)}
            if not bad:
                break
            order = [t for i, t in enumerate(order) if i not in bad]
        return "".join(f"deriving instance {name} for {t}\n" for t in order)

    def answers(self, text):
        out = self.run(text)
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
""", out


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
    p.add_argument("what", choices=["decode", "run", "base"])
    p.add_argument("--seed", type=int, default=1)
    p.add_argument("--count", type=int, default=1000)
    p.add_argument("--jobs", type=int, default=6)
    p.add_argument("--lean")
    p.add_argument("--toolchain")
    p.add_argument("--keep")
    p.add_argument("--spoil", action="store_true")
    a = p.parse_args()
    random.seed(a.seed)
    lean = Lean(a.checkout, os.path.abspath(a.lean or os.path.join(a.checkout, "x86-model/x86/lean")), a.toolchain)
    head, claims = {"decode": decode, "run": run, "base": base}[a.what](lean, a.count)
    theorems = [f"theorem {name}{params}: {left} == {wrong if a.spoil else right} {{ Refl() }}" for name, params, left, right, wrong in claims]
    if a.keep:
        with open(a.keep, "w") as f:
            f.write(f"// {len(theorems)} random instructions, with the answers of Rattle's own Lean model.\n"
                    f"// Written by scripts/rattle-import/compare.py {a.what} --seed {a.seed} --count {a.count}.\n" + head + "\n".join(theorems) + "\n")
    # A spoiled file must fail at every theorem, so check those one by one.
    size = 1 if a.spoil else 50
    with tempfile.TemporaryDirectory() as folder, ThreadPoolExecutor(a.jobs) as pool:
        def check(i):
            path = os.path.join(folder, f"compare{i}.hthr")
            with open(path, "w") as f:
                f.write(head + "\n".join(theorems[i:i + size]) + "\n")
            return subprocess.run([f"{REPO}/scripts/capped", f"{REPO}/target/release/heather", "check", path, "--root", f"{REPO}/lib",
                                   "--cache", f"{REPO}/target/k1-cache"], capture_output=True, text=True)
        # The first run fills the cache for the others.
        starts = range(0, len(theorems), size)
        results = [check(starts[0])] + list(pool.map(check, starts[1:]))
    failed = [r for r in results if r.returncode]
    print(f"{len(theorems)} theorems in {len(results)} files, {len(failed)} files failed")
    if a.spoil:
        sys.exit(len(failed) != len(results))
    for r in failed[:3]:
        print((r.stdout + r.stderr)[:1500])
    sys.exit(bool(failed))


if __name__ == "__main__":
    main()
