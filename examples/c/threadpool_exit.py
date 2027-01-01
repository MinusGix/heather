"""Propose a path from the shutdown case through its restoring tail jump."""

import re

from check import literal
from k1 import require
import lift_code
from metrics_assembly import displacement
import owner_linked as unit
import submit_assembly as front

IMPORTS = """import examples::c::tactic::paired;
import examples::c::tactic::address_arg;
import examples::c::tactic::routes;
import examples::c::tactic::static;
import examples::c::tactic::unwind;
import examples::c::metrics::epilogue;
import examples::c::tactic::transfers;
import std::core::bool;
import std::core::option;
import std::data::list::list;
import x86::Base::Address;
import x86::State::Regs;
import x86::Syntax::Instr;
import x86::Syntax::General;
import x86::Syntax::Operand;
import x86::Thread::Asm;
import x86::Thread::Fetch;
import x86::Thread::Calls;
import x86::Thread::Pieces;
import x86::Thread::View::{ View };
"""


def frame(row):
    saved = []
    reserve = []
    for z in row["lines"]:
        if z["hint"].startswith("call"):
            break
        if m := re.fullmatch(r"push\s+%(r[a-z0-9]+)", z["hint"]):
            saved.append("v.gpr." + m[1])
        elif m := re.fullmatch(r"sub\s+\$(0x[0-9a-f]+),%rsp", z["hint"]):
            reserve.append(int(m[1], 0))
    require(len(reserve) <= 1, "multiple frame reservations")
    remain = unit.preserved(row, saved)
    stay = ", ".join(map(unit.projection, remain))
    term = (f"Work::Activation::mk(Target::{row['abi']}, λ v => [{', '.join(saved)}], "
            f"{sum(reserve)}, λ saved extra => [{stay}])")
    return term, saved


def normalize(z):
    if z["hint"].startswith("jmp"):
        raw = bytes.fromhex(z["bytes"])
        require(raw[0] == 233 and len(raw) == 5, "different tail jump")
        return f"Asm::jmp({displacement(int.from_bytes(raw[1:], 'little', signed=True))})"
    instr = front.normalize(z)
    require(instr, z["hint"])
    return instr


def sequence(row, label, lines):
    start = lines[0]["offset"]
    pos = row["linked"]["address"]
    data = b"".join(bytes.fromhex(z["bytes"]) for z in lines)
    code = ",\n            ".join(
        f'AsmLine::mk({literal(bytes.fromhex(z["bytes"]))}, {normalize(z)})' for z in lines)
    checked = f"Lift::{label}::{lift_code.symbol(row)}::checked"
    return f"""
    fn paths → Code {{
        [{code}]
    }}

    fn suffix → Reloc::Piece {{
        Reloc::Piece::mk({pos}, {start}, Fragment::mk({pos + start}, {literal(data)}), paths)
    }}

    theorem decoded: Reloc::InBody(body,b"worker",suffix) {{
        Reloc::InBody::mk({checked},Refl(),Refl(),Refl(),Fragment::Part::mk(Refl(),Refl()),Refl(),
            Fragment::Checked::mk(Refl(), Code::decoded(paths, Refl(), λ _ _ => Refl(), λ _ _ => Refl())))
    }}
"""


def argument(z, start):
    if "(%rip)" in z["hint"]:
        local = dict(z, offset=z["offset"] - start)
        return "Work::Argument::address(" + front.relative(local) + ")", "λ pc _ _ => pc"
    match = re.fullmatch(r"mov\s+%(r[a-z0-9]+),%(?:rcx|rdi)", z["hint"])
    require(match, "unrecognized argument move")
    return "Work::Argument::retained", "λ _ saved extra => " + unit.projection(match[1])


def edge(row, start, instr):
    delta = front.end(instr) - start + int.from_bytes(bytes.fromhex(instr["bytes"])[1:], "little", signed=True)
    require(delta >= 0, "backward transfer")
    fields = row["relocation"]["fields"]
    (index, field), = [(i, v) for i, v in enumerate(fields)
                       if v["at"] == row["start"] + instr["offset"] + 1]
    target = row["linked"]["address"] + start + delta
    return f"Reloc::Edge::mk({front.end(instr) - start}, {delta}, {target}, {field['symbol']}, {index})"


def restoration(row, pushes, ret):
    # One theorem produces all saved values. A padding push may be
    # discarded by ADD before the first POP.
    regs = {}
    result = []
    top = "stack"
    prelude = "have stack := (layout(v)).restore(h,sp);"
    discard = len(pushes) - len(ret) + 1
    require(0 <= discard <= 1 and ret[0]["hint"].startswith("add"), "unexpected stack restore")
    if discard:
        prelude += " rw(Linear::plus_zero(z.gpr.rsp)) in stack;"
        top += ".right"
    for line in ret[1:]:
        name = line["hint"].split("%")[1]
        require(name not in regs and line["hint"].startswith("pop"), "unrecognized pop")
        regs[name] = top + ".left.word"
        result.append(top + ".left.read")
        top += ".right"
    require(sorted(regs) == sorted(unit.nonvolatile(row["abi"])), "incomplete epilogue")
    saved = "Work::Restored::saved(" + ", ".join(regs[r] for r in unit.nonvolatile("sysv")) + ")"
    extra = ("Refl()" if row["abi"] == "sysv" else
             f"Work::Restored::windows({regs['rdi']}, {regs['rsi']}, Work::Resident::vectors(stay))")
    result.append(f"⟨Refl(), by c_tail_call(up, {top}.left, {top}.right.word, {saved}, "
                  f"{extra}, Work::Resident::controls(stay), arg := by c_argument)⟩")
    return prelude, result


def epilogue(two):
    ret = [z for z in two[:-1] if z["hint"].startswith(("pop", "add"))]
    second, = [z for z in two[:-1] if z not in ret]
    return ret, second


def proof(row, label, name, one, two):
    block = sequence(row, label, one + two)
    activation, pushes = frame(row)
    ret, second = epilogue(two)
    start = one[0]["offset"]
    x, source = argument(one[0], start)
    y, keep = argument(second, start)
    a, b = edge(row, start, one[-1]), edge(row, start, two[-1])
    parts, steps = restoration(row, pushes, ret)
    return f"""
{block}
    fn frame → Work::Activation {{ {activation} }}

    theorem layout(v: View): Work::FrameLayout(frame,v) {{ by c_stack_layout(v) }}

    fn path → Work::Handover {{
        Work::Handover::mk(frame, Work::Unary::mk({a}, {x}), Work::Unary::mk({b}, {y}), {source}, {keep})
    }}

    theorem call: path.Calls(paths) {{
        λ own pc z up room us => by c_offer(by c_keep_call(by c_unary(up, room, arg := by c_argument)))
    }}

    theorem jump: path.Jumps(paths) {{
        λ own pc v z sp up h stay => {{
            {parts}
            λ us => {unit.pair(steps)}
        }}
    }}
""" + binding(row, name, one[0], second, two[-1])


def argument_data(row, z, name):
    direct = "(%rip)" in z["hint"]
    if not direct:
        reg = z["hint"].split()[1].split(",")[0]
        z = next(line for line in row["lines"] if line["hint"].startswith("lea")
                 and reg in line["hint"] and f"<{name}>" in line["hint"])
    return z, front.memory(row, z, name), direct


def static(row, z, name):
    z, item, direct = argument_data(row, z, name)
    value = front.bss(item)
    proof = (f'Work::StaticArg::mk({front.relative(z)}, {front.access(item)}, by c_bss(b"{name}"), '
             f'{"Refl()" if direct else "Triv"})')
    return value, proof


def services(name):
    names = [("cond", "uv_cond_signal"), ("mutex", "uv_mutex_unlock")]
    if name == "signal":
        names.reverse()
    return names


def binding(row, name, one, second, jump):
    (first, left), (last, right) = services(name)
    f, x = static(row, one, first)
    g, y = static(row, second, last)
    disp = int.from_bytes(bytes.fromhex(jump["bytes"])[1:], "little", signed=True) % 2**64
    return f"""
    fn {first} → Reloc::Bss {{ {f} }}
    fn {last} → Reloc::Bss {{ {g} }}

    theorem target: Reloc::Named(body,suffix,path.leading.edge,b"{left}") {{
        by c_call(b"{left}")
    }}

    theorem tail: Reloc::Endpoint(body,suffix,b"worker",path.trailing.edge,Reloc::Transfer::tail,b"{right}") {{
        Reloc::Endpoint::mk(Tail::part, {disp}, Tail::transfer, Refl(), Refl(), Refl(), Refl(), Refl())
    }}

    theorem paired: Work::Paired(path,body,suffix,b"worker",
        Work::StaticCall::mk(b"{left}",b"{first}",{first}), Work::StaticCall::mk(b"{right}",b"{last}",{last}))
    {{
        Work::Paired::mk(decoded, target, tail, {x}, {y}, Refl(), layout, call, jump)
    }}
"""
