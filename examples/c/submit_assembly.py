"""Propose the real null-worker exit and the stores preceding the uv_once call."""

from pathlib import Path
import re
import struct

import coff_ranges
import lift_code
import object_tables

import dequeue_assembly
from k1 import require
import metrics_assembly
from metrics_assembly import displacement
import notify_assembly
import owner_linked
from owner_linked import pair, projection
import queue_assembly as asm

IMPORTS = """import examples::c::submit::front;
import examples::c::metrics::epilogue;
import examples::c::tactic::container;
import examples::c::tactic::test;
import examples::c::detach::step;
import examples::c::object::targets;
import std::core::option;
import std::data::list::list;
import x86::Base::Address;
import x86::State::Regs;
import x86::Syntax::Instr;
import x86::Syntax::General;
import x86::Syntax::Operand;
import x86::Thread::Asm;
import x86::Thread::Calls;
import x86::Thread::Pieces;
import x86::Thread::View::{ View };
"""


def relative(z):
    """RIP is the address of the next instruction."""
    m = re.fullmatch(r"(?:lea|movq)\s+(-?0x[0-9a-f]+)\(%rip\),%[a-z0-9]+(?:\s+#.*)?", z["hint"])
    require(m, "missing RIP-relative address")
    d = displacement(int(m[1], 0))
    return f"Reloc::Relative::mk({z['offset']}, {len(bytes.fromhex(z['bytes']))}, {d})"


def end(z):
    return z["offset"] + len(bytes.fromhex(z["bytes"]))


def edge(row, call, name):
    raw = bytes.fromhex(call["bytes"])
    require(len(raw) == 5 and raw[0] == 232, "expected a relative call")
    dest, sym, index = owner_linked.callee(row, owner_linked.checked(row), name, call["offset"] + 1)
    delta = end(call) + int.from_bytes(raw[1:], "little", signed=True)
    require(delta >= 0 and dest == row["linked"]["address"] + delta, "wrong call destination")
    return f"Reloc::Edge::mk({end(call)}, {delta}, {dest}, {sym}, {index})"


def normalize(z):
    op, args = (z["hint"].split() + [""])[:2]
    if op == "push":
        return ("Instr::stack(StackInstr::push(Size16Up::b64, "
                f"RegMemImm::reg(Reg::low(Size::b64, {asm.operand(args)}))))")
    if op in {"pop", "ret"} or (op == "add" and args.endswith(",%rsp")):
        return metrics_assembly.normalize(z)
    if op == "call":
        d = int.from_bytes(bytes.fromhex(z["bytes"])[1:], "little", signed=True)
        return f"Asm::call({displacement(d)})"
    if op == "lea" and "(%rip)" in args:
        return dequeue_assembly.normalize(z)
    if op == "incl":
        return ("Instr::arithmetic(Arithmetic::unary(UnaryOp::inc, Size::b32, "
                f"Ndd::inPlace(RmwDest::mem(Lock::unlocked, {asm.operand(args)})), FlagEffect::set))")
    if args.count(",") == 1:
        src, dst = args.split(",")
        if op == "mov" and dst == "%eax" and src.startswith("$"):
            return f"Asm::movImm(Size::b32, Gpr::rax, {int(src[1:], 0)})"
        if op == "sub" and dst == "%rsp":
            return f"Asm::aluImm(AluOp::sub, Size::b64, Gpr::rsp, {int(src[1:], 0)})"
        if op in {"movl", "movq"} and src.startswith("$") and asm.operand(dst):
            size = 32 if op == "movl" else 64
            return (f"Instr::move(Move::mov(Size::b{size}, TwoOperands::mem({asm.operand(dst)}, "
                    f"RegImm::imm(bv({int(src[1:], 0)}, {size})))))")
        if op == "addl" and src == "$0x1":
            return ("Instr::arithmetic(Arithmetic::alu(AluOp::add, Size::b32, "
                    f"Ndd::inPlace(RmwOperands::mem(Lock::unlocked, {asm.operand(dst)}, "
                    "RegImm::imm(bv(1, 32)))), FlagEffect::set))")
    return notify_assembly.normalize(z)


def parts(row):
    lines = row["lines"]
    j = next(i for i, z in enumerate(lines) if z["hint"].startswith("call"))
    prefix = lines[:j + 1]
    pushes = ["v.gpr." + z["hint"].split("%")[1] for z in prefix if z["hint"].startswith("push")]
    amounts = [int(m[1], 0) for z in prefix if (m := re.fullmatch(r"sub\s+\$(0x[0-9a-f]+),%rsp", z["hint"]))]
    win = row["abi"] == "windows"
    require(len(amounts) == int(win), "unexpected reservation")
    patch = [relative(z) for z in prefix if "(%rip)" in z["hint"]]
    require(len(patch) == 2, "unexpected references before uv_once")
    offsets = {z["offset"] for z in prefix}
    # Follow the rejection branch including any jump to a shared epilogue.
    here = row["targets"][0]
    tail = []
    while True:
        require(here not in offsets, "unexpected loop in the error path")
        offsets.add(here)
        instr = next(z for z in lines if z["offset"] == here)
        tail.append(instr)
        if instr["hint"].startswith("ret"):
            break
        here = end(instr)
        if instr["hint"].startswith("jmp"):
            raw = bytes.fromhex(instr["bytes"])
            here += int.from_bytes(raw[1:], "little", signed=True)
    require(all(normalize(z) for z in prefix + tail), "unsupported setup instruction")
    return dict(call=prefix[-1], offsets=offsets, tail=tail, pushes=pushes, reserve=sum(amounts),
                guard=patch[0], init=patch[1], win=win,
                refs=[z for z in prefix if "(%rip)" in z["hint"]])


def descriptor(row, p):
    """Propose saved registers. The symbolic execution checks all of them."""
    win = p["win"]
    remaining = owner_linked.preserved(row, p["pushes"])
    stay = ", ".join(map(projection, remaining))
    if p["reserve"] == 40 or "v.gpr.r14" in p["pushes"]:
        loop, request = ("extra.rsi", "extra.rdi") if win else ("saved.rbx", "saved.r14")
        node = f"{request} + bv({160 if win else 112}, 64)"
    else:
        loop, request, node = ("extra.rsi", "saved.rbx", "extra.rdi") if win else (
            "saved.rbp", "saved.rbx", "saved.r12")
    return f"""
    fn frame → Work::Activation {{
        Work::Activation::mk(Target::{row['abi']}, λ v => [{", ".join(p['pushes'])}], {p['reserve']},
            λ saved extra => [{stay}])
    }}

    theorem fits(v: View): Work::Fits(frame, v) {{ by c_activation(v) }}

    fn prefix → Prefix {{
        Prefix::mk(frame, {edge(row, p['call'], 'uv_once')},
            {p['guard']}, {p['init']},
            λ saved extra => Held::mk({loop}, {request}, {node}))
    }}
"""


def rejection(p):
    """Read exactly the words that the actual epilogue pops."""
    reg = {k: "Refl()" for k in owner_linked.nonvolatile("windows")}
    proof, steps = [], []
    if p["win"]:
        proof.append("have h := a.home;")
        at = "frame.sp(v)"
        for z in p["tail"]:
            if z["hint"].startswith("add"):
                at += f" + bv({p['reserve']}, 64)"
            if z["hint"].startswith("pop"):
                r = z["hint"].split("%")[1]
                proof.append(f"have pop_{r}: Work::Pop(own, prefix.early(v), {at}, v.gpr.{r}) := by c_pop(h);")
                steps.append(f"pop_{r}.read")
                reg[r] = f"pop_{r}.word"
                at += " + bv(8, 64)"
        proof.append(f"have target: Work::Pop(own, prefix.early(v), {at}, v.returnTo()) := by c_return(h);")
        proof.append(f"have top: {at} = v.gpr.rsp := by c_address;")
        saved = "Work::Restored::saved(" + ", ".join(reg[r] for r in owner_linked.nonvolatile("sysv")) + ")"
        extra = f"Work::Restored::windows({reg['rdi']}, {reg['rsi']}, Refl())"
        ret = f"HasReturned::mk(target.word, Work::Restored::plus(top), {saved}, Refl(), a.call.up)"
        steps.extend(["target.read", "target.lands(a.call.lands)"])
    else:
        extra = "Refl()"
        ret = "HasReturned::mk(Refl(), Refl(), Refl(), Refl(), a.call.up)"
        steps.extend(["Rights::reading(_, 8, a.call.readable)", "a.call.lands"])
    steps.append(f"Inl(Invalid::mk(c_zero(z), {ret}, {extra}, Refl(), Refl()))")
    return proof, "λ z => " + pair(steps)


def path(p):
    proof, zero = rejection(p)
    k = 2 if p["win"] else 1
    before, normal = [], []
    for i in range(len(p["pushes"])):
        start, name = (before, "a") if p["win"] else (normal, "w")
        start.append(f"{name}.spills." + "right." * i + "left")
    for i in range(k + 4):
        if i == k:
            normal.append("w.read")
        normal.append("w.data." + "right." * i + "left")
    normal.extend(["w.push", "w.lands", "Inr(Initializing::mk(nz, Returning::Enter::mk("
                   "Refl(), Refl(), Refl(), a.call.up), Refl(), Refl(), Refl(), Refl()))"])
    go = "λ nonzero => { have nz := c_nonzero(nonzero); have w := a.normal(nz); " + pair(normal) + " }"
    lines = "\n            ".join(proof)
    return f"""
    theorem run: prefix.Runs(lines) {{
        λ own v program a => {{
            {lines}
            Program::run(own := own, base := v.rip, lines := lines, program, [prefix.once.delta],
                Stop(prefix, v), 0, v, Linear::plus_zero(v.rip).symm,
                λ us => {pair(before + [zero, go])})
        }}
    }}
"""


def data_symbol(row, name):
    """Select a primary data symbol. The Heather reader checks the section as well."""
    data = Path(row["file"]).read_bytes()
    if row["abi"] == "windows":
        table, count, _, _ = object_tables.coff_names(data)
        values = coff_ranges.symbols(data, table, count)
        return object_tables.single((i, off, s) for i, n, off, s, kind, storage in values
                                    if n == name and kind == 0 and storage == 3)
    headers, _, _ = object_tables.elf_headers(data)
    table, count, offset, size = object_tables.elf_names(headers)
    strings = data[offset:offset + size]
    values = struct.iter_unpack("<IBBHQQ", data[table:table + count * 24])
    return object_tables.single((i, off, s) for i, (n, info, _, s, off, _) in enumerate(values)
                                if info == 1 and strings[n:n + len(name) + 1] == name + b"\0")


def memory(row, z, name, member=0):
    item, start, section = data_symbol(row, name.encode())
    rel = row["relocation"]
    i, field = object_tables.single((i, f) for i, f in enumerate(rel["fields"])
                                    if z["offset"] <= f["at"] - row["start"] < end(z) and f["via"] == "direct")
    ref = field["symbol"]
    target = object_tables.single(r for r in rel["values"] if r["symbol"] == ref and r["via"] == "direct")
    require(target["section"] == ".bss" and target["name"] == (name if ref == item else ".bss"),
            f"unexpected reference to {name}")
    origin = target["address"] - (start if ref == item else 0)
    addr = origin + start
    disp = re.search(r"(-?0x[0-9a-f]+)\(%rip\)", z["hint"])
    require(disp and addr + member == row["linked"]["address"] + end(z) + int(disp[1], 0),
            f"reference misses {name}")
    return dict(name=name, item=item, start=start, section=section, origin=origin, address=addr, member=member,
                symbol=ref, index=i, at=field["at"] - row["start"])


def bss(v):
    return f"Reloc::Bss::mk({v['section']}, {v['item']}, {v['start']}, bv({v['origin']}, 64))"


def access(v):
    return f"Reloc::Access::mk({v['symbol']}, {v['index']}, {v['at']})"


def targets(row, p):
    image = owner_linked.checked(row)
    guard = memory(row, p["refs"][0], "once")
    action = image.address("init_once")
    init = action - (row["linked"]["address"] - row["start"])
    require(init >= 0, "initializer not in the expected code section")
    return dict(guard=guard, init=init, action=action, callee=image.address("uv_once"), resume=end(p["call"]))


def object_module(name, rows):
    chunks = [lift_code.imports(list(rows.values()))]
    for side, row in rows.items():
        chunks.append(owner_linked.object_code(row, "Submission" + name + side, expose_bytes=True))
    return "\n".join(chunks) + "\n"


def binding(row, p, label, build):
    q = targets(row, p)
    src = "Source::Submit::Observed::" + build
    return f"""
    fn site → Front {{
        Front::mk(body, {row['linked']['address']}, prefix,
            {bss(q['guard'])}, {access(q['guard'])}, {q['init']})
    }}

    theorem verified: Public({src}::source, site) {{
        Public::mk({src}::parsed, Refl(), Refl(),
            by c_whole(Lift::{label}::{asm.symbol(row)}::checked), by c_call(b"uv_once"), Refl(),
            by c_bss(b"once"), by c_text(b"init_once"), fits, Prefix::exact(run, exact))
    }}
"""


def machine(name, build, rows):
    sections = [IMPORTS, "import self::submit;\nimport self::objects;\n"]
    for side, row in rows.items():
        label = "Submission" + name + side
        p = parts(row)
        terms = asm.code_blocks(row, label, lambda z: normalize(z) if z["offset"] in p["offsets"] else None)
        sections.append(f"""
namespace C::Object::Submit::Observed::{name}::{side} {{
{owner_linked.body(row, label)}

{terms.replace("concat(", "Detach::concat(")}

{descriptor(row, p)}
{path(p)}
{binding(row, p, label, build)}
}}
""")
    return "\n".join(sections)
