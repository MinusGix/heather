"""Instruction proposals for the compiled removal loop of uv__work_done."""

from pathlib import Path
import re
import struct

import coff_ranges
import object_tables
import owner_linked
from read import sha256

from k1 import require
from owner_linked import pair
import queue_assembly as asm


IMPORTS = asm.IMPORTS + """import examples::c::dequeue::bind;
import examples::c::tactic::local;
import self::detach;
import self::assembly;
import std::data::bitvec::resize;
import x86::Thread::Calls;
import x86::Thread::Compare;
"""


def parts(row):
    """Offsets of the initial test, body, indirect call, back edge and two exits."""
    _, release = asm.interval(row)
    seq = row["lines"][row["lines"].index(release) + 1:]
    i, = (i for i, z in enumerate(seq) if z["hint"].startswith("call") and "*" in z["hint"])
    test = next(z for z in seq[:i] if z["hint"].startswith("je"))
    body = next(z for z in seq[seq.index(test) + 1:i] if z["hint"].startswith("mov ") and "(%rax)," in z["hint"])
    jump = next(z for z in seq[i + 1:] if z["hint"].startswith("jne"))
    marker = next(z for z in seq[:i] if "(%rip)" in z["hint"])
    raw = bytes.fromhex(marker["bytes"])
    target = row["linked"]["address"] + marker["offset"] + len(raw) + int.from_bytes(raw[-4:], "little", signed=True)
    b = bytes.fromhex(test["bytes"])
    empty = test["offset"] + len(b) + int.from_bytes(b[1:], "little", signed=True)
    return dict(start=seq[0]["offset"], body=body["offset"], call=seq[i]["offset"], back=seq[i + 1]["offset"],
                marker=target, found=marker["offset"], empty=empty, exit=seq[seq.index(jump) + 1]["offset"])


def reg32(arg):
    if re.fullmatch(r"%e(?:[abcd]x|[sd]i|[sb]p)", arg):
        return "Gpr::r" + arg[2:]
    if re.fullmatch(r"%r(?:[89]|1[0-5])d", arg):
        return "Gpr::" + arg[1:-1]
    raise ValueError(f"unknown 32-bit register {arg}")


def before(base, n):
    return f"(Asm::after(Gpr::{base}, 0) with {{ disp = bv({n}, 64).neg() }})"


def normalize(z):
    op, args = (z["hint"].split() + [""])[:2]
    if "nop" in z["hint"] or (op, args) == ("xchg", "%ax,%ax"):
        return "Instr::move(Move::nop)"
    if op == "movslq" and args == "%edx,%rbx":
        return ("Instr::move(x86::Syntax::General::Move::extend(x86::Syntax::General::Sign::signed, Size16Up::b64, Gpr::rbx, "
                "Size32Down::b32, RegMem::reg(Reg::low(Size::b32, Gpr::rdx))))")
    if op == "dec":
        return ("Instr::arithmetic(Arithmetic::unary(UnaryOp::dec, Size::b64, "
                f"Ndd::inPlace(RmwDest::reg(Reg::low(Size::b64, {asm.operand(args)}))), FlagEffect::set))")
    if op == "jne":
        raw = bytes.fromhex(z["bytes"])
        disp = int.from_bytes(raw[1:], "little", signed=True)
        return f"Asm::jcc(Cond::notEqual, Asm::back({-disp}))"
    if op == "lea" and "(%rip)" in args:
        src, dst = args.split(",")
        disp = int(src.split("(")[0], 0)
        term = f"bv({disp}, 64)" if disp >= 0 else f"bv({-disp}, 64).neg()"
        address = ("Address(seg = Seg::ds, origin = AddrOrigin::rip, "
                   f"disp = {term}, addressSize = Size16Up::b64)")
        return f"Instr::move(Move::lea(Size16Up::b64, {asm.operand(dst)}, {address}))"
    if op == "lea" and args == "0x1(%rbx),%edx":
        return "Instr::move(Move::lea(Size16Up::b32, Gpr::rdx, Asm::after(Gpr::rbx, 1)))"
    if op == "call" and args == "*-0x10(%rax)":
        return ("Instr::branch(Branch::callIndirect(Tracking::tracked, Size16Up::b64, "
                f"RegMem::mem({before('rax', 16)})))")
    if args.count(",") == 1:
        src, dst = args.split(",")
        if op == "lea" and src == "-0x18(%rax)":
            return f"Instr::move(Move::lea(Size16Up::b64, {asm.operand(dst)}, {before('rax', 24)}))"
        if op == "cmp" and dst == "-0x18(%rax)":
            return f"Asm::cmpMem(Size::b64, {before('rax', 24)}, {asm.operand(src)})"
        if op == "mov" and src.startswith("$"):
            return f"Asm::movImm(Size::b32, {reg32(dst)}, {int(src[1:], 0)})"
        if op == "xor" and src == dst:
            return f"Asm::alu(AluOp::xor, Size::b32, {reg32(dst)}, {reg32(src)})"
        if op == "cmove":
            return (f"Instr::move(Move::cmovcc(Cond::equal, Size16Up::b32, Ndd::inPlace({reg32(dst)}), "
                    f"RegMem::reg(Reg::low(Size::b32, {reg32(src)}))))")
    return asm.normalize(z)


def registers(row):
    windows = row["abi"] == "windows"
    gcc = asm.packed(row)
    if gcc:
        cursor, marker = ("extra.rsi", "saved.rbp") if windows else ("saved.rbp", "saved.r13")
        count = "saved.rbx"
        status = "bv(4294963215, 32)" if windows else "bv(4294967171, 32)"
    else:
        cursor, marker = ("saved.rbx", "saved.r14") if windows else ("saved.r15", "saved.r12")
        dec, = (z["hint"].split()[-1][1:] for z in row["lines"] if z["hint"].startswith("dec "))
        require(dec in (("rdi", "rsi") if windows else ("rbx", "r14")), "unexpected loop counter")
        count = ("extra." if windows else "saved.") + dec
        status = "saved.rbp.resize(32)"
    return cursor, marker, count, status


def invoke(row):
    forward = ["a.read_prev", "a.read_next"] if asm.packed(row) else ["a.read_next", "a.read_prev"]
    checks = forward + ["a.write_head", "a.read_prev", "a.write_next", "a.read_work"]
    _, marker, _, error = registers(row)
    reg = "v.gpr." + marker.split(".")[1]
    def call(value):
        end = f"push(remove(v.mem, v.gpr.rax), v.gpr.rsp, pc, {parts(row)['call']}, 3)"
        post = f"Enter::mk(Refl(), Refl(), {value}, Refl(), Refl(), Refl(), Refl(), Refl(), {end})"
        return pair(["a.read_done", "a.push_return", "a.low", post])
    if asm.packed(row):
        checks.extend(f"λ branch => {call(f'{name}(work(v.mem, v.gpr.rax), {reg}, {error}, branch)')}"
                      for name in ["hit", "miss"])
    else:
        checks.append(call(f"conditional(work(v.mem, v.gpr.rax), {reg}, v.gpr.rbp.resize(32))"))
    return pair(checks)


def tests(row, name, side):
    points = parts(row)
    t = "Target::" + row["abi"]
    entry = row["linked"]["address"]
    code = "bv(4294963215, 32)" if row["abi"] == "windows" else "bv(4294967171, 32)"
    before = f"Detach::Observed::{name}::{side}::plan"
    displacement = points["marker"] - entry - points["found"] - 7
    addend = f"bv({displacement}, 64)" if displacement >= 0 else f"bv({-displacement}, 64).neg()"
    def cases(back):
        cursor = f"plan.values({t}, v).local" if back else f"{before}.cursor({t}, v)"
        load = f"front({t}, v)"
        left, right = (load, cursor) if asm.packed(row) else (cursor, load)
        yes = "Compare::negated(_, false, branch)" if back else "branch"
        no = "Compare::negated(_, true, branch)" if back else "branch"
        eq = f"Compare::equal({left}, {right}, {yes})"
        ne = f"Compare::unequal({left}, {right}, {no})"
        if not asm.packed(row):
            eq += ".symm"
            ne = f"λ e => {ne}(e.symm)"
        count = "Refl()" if back else "()"
        stop = f"λ branch => Inl(⟨{eq}, Stopped::mk(Refl(), Refl(), Refl(), Refl(), Refl(), Refl(), {count}, {count})⟩)"
        clear = "clear(v.gpr.rbx)" if asm.packed(row) else "Refl()"
        registers = "Refl()" if back else f"Registers::same(here, {clear})"
        go = f"λ branch => Inr(⟨{ne}, Body::mk(Refl(), Refl(), Refl(), Refl(), Refl(), Refl(), Refl(), {registers})⟩)"
        branches = [go, stop] if back else [stop, go]
        return pair(["Rights::reading(_, 8, read)", *branches])
    return f"""
    theorem first: plan.First({t}, {before}, {entry}, {code}, features, lines) {{
        λ own bias v p start read => {{
            let pc := bias + bv({entry}, 64);
            have here: bias + bv({entry}, 64) + bv({points['found']}, 64) + bv(7, 64) + {addend}
                = bias + bv({points['marker']}, 64) := by c_address;
            let initial := plan.initial({before}.cursor({t}, v), bias, {code});
            Program::run(own := own.using(features), base := pc, lines := lines,
                p, [plan.body, plan.empty], Test(plan, {t}, pc, v, false, initial),
                {points['start']}, v, start, λ us => {cases(False)})
        }}
    }}

    theorem next: plan.Next({t}, features, lines) {{
        λ own pc v p start read => Program::run(own := own.using(features), base := pc, lines := lines,
            p, [plan.body, plan.exit], Test(plan, {t}, pc, v, true, plan.values({t}, v).tick(plan)),
            plan.back, v, start, λ us => {cases(True)})
    }}
"""


def local(file, windows, name):
    """Propose the static function's primary symbol index and section."""
    if windows:
        table, count, _, _ = object_tables.coff_names(file)
        symbols = coff_ranges.symbols(file, table, count)
        return object_tables.single((i, s) for i, n, _, s, kind, storage in symbols
                                    if n == name and kind == 0x20 and storage == 3)
    headers, _, _ = object_tables.elf_headers(file)
    table, count, offset, size = object_tables.elf_names(headers)
    pool = file[offset:offset + size]
    rows = struct.iter_unpack("<IBBHQQ", file[table:table + count * 24])
    return object_tables.single((i, s) for i, (n, info, _, s, _, _) in enumerate(rows)
                                if info == 2 and pool[n:n + len(name) + 1] == name + b"\0")


def marker(row):
    """The section symbol sometimes stands for a local function at offset zero."""
    p = parts(row)
    target = "uv__cancelled"
    image = owner_linked.checked(row)
    require(image.address(target) == p["marker"], "the loaded address does not name the cancellation marker")
    require(image.identity()["sha256"] == row["linked"]["sha256"], "linked image changed")
    rel = row["relocation"]
    file = Path(row["file"]).read_bytes()
    require(sha256(file) == row["object_sha256"], "thread pool object changed")
    function, section = local(file, row["abi"] == "windows", target.encode())
    at = p["found"] + 3
    index, field = object_tables.single((i, x) for i, x in enumerate(rel["fields"])
                                        if x["at"] == row["start"] + at and x["via"] == "direct")
    symbol = field["symbol"]
    destination = object_tables.single(x for x in rel["values"] if x["via"] == "direct" and x["symbol"] == symbol)
    require(destination["address"] == p["marker"], "the link map disagrees with the image")
    return dict(section=section, label=destination["section"], function=function, symbol=symbol, index=index, at=at)


def attach(row, name, side):
    r = marker(row)
    section = asm.literal(r["label"].encode())
    q = f"Detach::Observed::{name}"
    v = q + "::" + side + "::version"
    rules = ""
    if row["abi"] == "sysv":
        rules = "(rules: Work::Linux::Policy)"
        v += "(rules)"
    return f"""
    fn local → Reloc::Local {{
        Reloc::Local::mk({r['section']}, {section}, {r['function']}, {r['symbol']}, {r['index']}, {r['at']})
    }}

    theorem located: Reloc::PointsAt(Work::Observed::{name}::{side}::instance.route.body,
            b"uv__cancelled", plan.marker, local) {{
        by c_local(b"uv__cancelled")
    }}

    theorem checked{rules}: Verified({q}::sources, {v}, plan) {{
        Verified::of_paths(s := {q}::sources, a := {v}, f := plan, lines := lines,
            local, located, Paths::mk(first, next, call, Refl()), λ _ => Refl(), Refl(), exact)
    }}
"""


def module(row, name, side):
    label = name + side
    places = parts(row)
    keys = ("body", "back", "empty", "exit", "marker")
    values = ", ".join(str(places[key]) for key in keys)
    direction = "ascending" if asm.packed(row) else "descending"
    reg = ", ".join(registers(row))
    t = "Target::" + row["abi"]
    def choose(z):
        return normalize(z) if places["start"] <= z["offset"] < places["exit"] else None
    code = asm.code_blocks(row, label, choose).replace("concat(", "Detach::concat(")
    return f"""namespace C::Object::Dequeue::Observed::{name}::{side} {{
{code}

    fn plan → Plan {{
        Plan::mk({values}, Direction::{direction}, λ saved extra => Registers::mk({reg}),
            λ saved extra => Work::Observed::{name}::{side}::instance.frame.carry(saved, extra).fst,
            Work::Observed::{name}::{side}::instance.frame.stay)
    }}

    theorem call: plan.Invokes({t}, features, lines) {{
        λ own pc v p start a => Program::run(own := own.using(features), base := pc, lines := lines,
            p, [], Enter(plan, {t}, pc, v), plan.body, v, start, λ us => {invoke(row)})
    }}
{tests(row, name, side)}
{attach(row, name, side)}
}}
"""
