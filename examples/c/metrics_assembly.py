"""Candidate control flow and x86 instructions for uv__work_done after the loop."""

import re

import dequeue_assembly as loop
import owner_linked
from k1 import require
from owner_linked import pair
import queue_assembly as asm

IMPORTS = loop.IMPORTS + """import examples::c::metrics::epilogue;
import examples::c::tactic::test;
import examples::c::tactic::container;
import self::paths;
"""


def parts(row):
    p = loop.parts(row)
    end = next(z["offset"] for z in row["lines"] if z["offset"] >= p["empty"] and z["hint"].startswith("ret"))
    groups = [z for z in row["lines"] if p["exit"] <= z["offset"] < p["empty"]]
    target = groups[2]
    require(groups[1]["hint"].startswith("je") and target["hint"].startswith("mov"), "expected two-instruction guard")
    m = re.fullmatch(r"mov\s+(-?0x[0-9a-f]+)\(%(r[a-z0-9]+)\),%rax", target["hint"])
    require(m, "missing internal pointer load")
    return dict(exit=p["exit"], update=target["offset"], empty=p["empty"], ret=end,
                disp=int(m[1], 0), base=m[2])


def displacement(i):
    return f"bv({i}, 64)" if i >= 0 else f"bv({-i}, 64).neg()"


def normalize(z):
    op, args = (z["hint"].split() + [""])[:2]
    if op == "ret":
        return "Asm::ret"
    if op == "pop":
        return ("Instr::stack(StackInstr::pop(Size16Up::b64, "
                f"RegMem::reg(Reg::low(Size::b64, {asm.operand(args)}))))")
    if op == "jne":
        raw = bytes.fromhex(z["bytes"])
        require(len(raw) == 2, "expected a short branch over the store")
        return f"Asm::jcc(Cond::notEqual, bv({raw[1]}, 64))"
    if args.count(",") == 1:
        src, dst = args.split(",")
        if op == "mov" and dst == "%edx":
            return f"Asm::load(Size::b32, Gpr::rdx, {asm.operand(src)})"
        if op == "mov" and src.startswith("-"):
            reg = src.split("%")[1][:-1]
            return f"Asm::load(Size::b64, {asm.operand(dst)}, {loop.before(reg, -int(src.split('(')[0], 0))})"
        if op == "test":
            return f"Asm::test(Size::b32, {loop.reg32(src)}, {loop.reg32(dst)})"
        if op == "cmp" and src == "$0x1":
            return f"Asm::cmpImm(Size::b32, {loop.reg32(dst)}, 1)"
        if op == "cmpl" and src == "$0x0":
            return ("Instr::arithmetic(Arithmetic::cmp(Size::b32, "
                    f"TwoOperands::mem({asm.operand(dst)}, RegImm::imm(bv(0, 32)))))")
        if op == "add" and dst == "%rsp":
            return f"Asm::aluImm(AluOp::add, Size::b64, Gpr::rsp, {int(src[1:], 0)})"
        if op in {"add", "sub"} and "(" in dst:
            return (f"Instr::arithmetic(Arithmetic::alu(AluOp::{op}, Size::b64, "
                    f"Ndd::inPlace(RmwOperands::mem(Lock::unlocked, {asm.operand(dst)}, "
                    f"RegImm::reg(Reg::low(Size::b64, {asm.operand(src)})))), FlagEffect::set))")
    return asm.normalize(z)


def checks(row, name, side):
    p = parts(row)
    platform = "Target::" + row["abi"]
    reg = "v.gpr." + p["base"]
    at = "Source::Owner::Measured::" + name + "::layout.path.target"
    if asm.packed(row):
        yes, no = "first(v.gpr.rdx.resize(32), branch)", "many(v.gpr.rdx.resize(32), branch)"
        zero = "gcc_yes(t, branch)"
        nonzero = "gcc_no(t, branch)"
    else:
        yes, no = "c_zero(branch)", "c_nonzero(branch)"
        zero = "Compare::equal(t, bv(0, 32), Compare::negated(_, false, branch))"
        nonzero = "Compare::unequal(t, bv(0, 32), Compare::negated(_, true, branch))"
    def done(mem):
        return f"Arrived::mk(Refl(), Same::mk(Refl(), Refl(), Refl(), Refl(), Refl()), {mem})"
    stop = f"λ branch => Inl(⟨{yes}, {done('Refl()')}⟩)"
    go = f"λ branch => Inr(⟨{no}, {done('Refl()')}⟩)"
    skip = f"λ branch => {done(f'skipped(c, v.mem, {nonzero})')}"
    last = "λ branch => { have z := " + zero + "; " + pair(["a.load(z)", "a.write(z)", done("taken(c, v.mem, z)")]) + " }"
    update = pair(["a.read", "a.get", "a.set", "a.read", "a.test", skip, last])
    return f"""
    fn loop → Dequeue::Plan {{ Dequeue::Observed::{name}::{side}::plan }}

    fn path → Path {{ Path::mk({p['update']}, λ v => {reg} + {displacement(p['disp'])}) }}

    theorem address(v: View): path.pointer(v) = loop.base({platform}, v) - bv({at}, 64) + bv(40, 64) {{
        by c_address
    }}

    theorem guard: path.Guards(loop, {platform}, features, lines) {{
        λ own pc v p start => Program::run(own := own.using(features), base := pc, lines := lines,
            p, [loop.empty, path.update], path.choice(loop, {platform}, pc, v), loop.exit, v, start,
            λ us => ({stop}, {go}))
    }}

    theorem updates: path.Stores(loop, {platform}, features, lines) {{
        λ own pc v p start a => {{
            let c := path.action(loop, {platform}, v);
            let t := c.time(c.put(v.mem, 16));
            Program::run(own := own.using(features), base := pc, lines := lines,
                p, [loop.empty], Arrived({platform}, pc + bv(loop.empty, 64), v, c.result(v.mem)), path.update,
                v, start, λ us => {update})
        }}
    }}
"""


def restore(row, name, side):
    """Propose pop order from the tail. The frame and decoded code check it independently."""
    p = parts(row)
    platform = "Target::" + row["abi"]
    frame = "Work::Observed::" + name + "::" + side + "::frame"
    _, pushes, reserve = owner_linked.schedule(row)
    remaining = owner_linked.preserved(row, pushes)
    body = [z for z in row["lines"] if p["empty"] <= z["offset"] < p["ret"]]
    require(body and body[0]["hint"].startswith("add") and body[0]["hint"].endswith("%rsp"),
            "missing stack adjustment")
    reg = {}
    proof, steps = [], []
    at = f"z.gpr.rsp + bv({reserve}, 64)"
    for z in body[1:]:
        pop = re.fullmatch(r"pop\s+%(r[a-z0-9]+)", z["hint"])
        require(pop and pop[1] not in reg, "unrecognized restore")
        r = pop[1]
        proof.append(f"have pop_{r}: Work::Pop(own, z.mem, {at}, v.gpr.{r}) := {{ rw(sp); by c_pop(h) }};")
        reg[r] = f"pop_{r}.word"
        steps.append(f"pop_{r}.read")
        at += " + bv(8, 64)"
    require(sorted([*reg, *remaining]) == sorted(owner_linked.nonvolatile(row["abi"])),
            "register not accounted for")
    for i, r in enumerate(remaining):
        proof.append(f"have held_{r}: z.gpr.{r} = v.gpr.{r} := Work::Resident::item(stay, {i}, Refl(), Refl());")
        reg[r] = "held_" + r
    proof.append(f"have target: Work::Pop(own, z.mem, {at}, v.returnTo()) := {{ rw(sp); by c_return(h) }};")
    proof.append(f"have top: {at} = v.gpr.rsp := {{ rw(sp); by c_address }};")
    saved = "Work::Restored::saved(" + ", ".join(reg[r] for r in owner_linked.nonvolatile("sysv")) + ")"
    extra = "Refl()" if row["abi"] == "sysv" else (
        f"Work::Restored::windows({reg['rdi']}, {reg['rsi']}, Work::Resident::vectors(stay))")
    done = f"""Work::Final::mk(
                    HasReturned::mk(target.word, Work::Restored::plus(top), {saved}, Work::Resident::controls(stay), up),
                    {extra}, Refl())"""
    steps.extend(["target.read", "target.lands(h.call.lands)", done])
    lines = "\n            ".join(proof)
    return f"""
    fn frame → Work::Prologue {{ {frame} }}

    theorem restore: Work::Restores({platform}, frame.spills, frame.reserve, frame.stay, loop.empty, features, lines) {{
        λ own pc v z p start sp up h stay => {{
            {lines}
            Program::run(own := own.using(features), base := pc, lines := lines, p, [],
                Work::Final({platform}, v, z), loop.empty, z, start, λ us => {pair(steps)})
        }}
    }}
"""


def binding(row, name, side):
    base = "Detach::Observed::" + name
    src = base + "::sources"
    version = base + "::" + side + "::version"
    args = ""
    if row["abi"] == "sysv":
        args = "(rules: Work::Linux::Policy)"
        version += "(rules)"
    return f"""
    theorem checked{args}: Verified({src}, {version}, loop, path) {{
        verified({src}, {version}, loop, path, lines, Paths::mk(address, guard, updates), exact)
    }}

    theorem restored{args}: Returns({version}, loop) {{
        returns({version}, loop, lines, restore, exact)
    }}
"""


def module(row, name, side):
    p = parts(row)
    def choose(z):
        return normalize(z) if p["exit"] <= z["offset"] <= p["ret"] else None
    code = asm.code_blocks(row, name + side, choose).replace("concat(", "Detach::concat(")
    return f"""namespace C::Object::Metrics::Observed::{name}::{side} {{
{code}
{checks(row, name, side)}
{restore(row, name, side)}
{binding(row, name, side)}
}}
"""
