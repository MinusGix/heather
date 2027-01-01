"""Generate short instruction terms and prove each against an existing object decoder.

Disassembly and register hints only propose the terms. The final proof uses the
decoder's whole instruction list and the bytes, relocations and frame already
checked for the corresponding owner calculation.
"""

import re

from check import literal
from k1 import require
from lift_code import groups, symbol
import owner_linked
from owner_linked import pair
from owner_provider import UNLOCK

IMPORTS = """import examples::c::detach::packed;
import examples::c::object::targets;
import std::core::option;
import std::data::bitvec::ring;
import std::data::list::list;
import x86::Thread::Pieces;
import x86::Thread::Ranges;
import x86::Thread::View::{ View };
import x86::Thread::Steps::{ Eventually };
import x86::Thread::Tree;
import examples::c::spill::asm;
import x86::Base::Address;
import x86::State::Regs;
import x86::Syntax::Instr;
import x86::Syntax::General;
import x86::Syntax::Operand;
import x86::Thread::Asm;
import x86::Syntax::Simd;
import x86::Syntax::LaneSize;
import x86::Syntax::VecShape;
import x86::Thread::Vecs::{ Xmm };
import examples::c::detach::exit;
import x86::Thread::Fetch;
import x86::Thread::Image;
import self::registration;
"""


def interval(row):
    lock, _, _ = owner_linked.schedule(row)
    start = len(lock)
    for i, z in enumerate(row["lines"][start:], start):
        if z["hint"].startswith("call"):
            return row["lines"][start:i], z
    raise ValueError("expected the second call of the work callback")


def displacement(row):
    body, _ = interval(row)
    base, _ = owner_linked.carried(row)
    ref = re.search(r"(-?0x[0-9a-f]+)\(%" + base + r"\)", body[0]["hint"])
    require(ref, "expected a displacement from the retained base")
    return int(ref[1], 0) % (1 << 64)


def packed(row):
    return any(z["hint"].startswith("punpcklqdq") for z in row["lines"])


def block(row):
    """Propose a proof for one of the observed load orders and sentinel initializations."""
    _, release = interval(row)
    vector = packed(row)
    windows = row["abi"] == "windows"
    base, _ = owner_linked.carried(row)
    loc = "v.gpr.rsp + bv(32, 64)" if windows else "v.gpr.rsp"
    reg = ("extra.rsi" if windows else "saved.rbp") if vector else loc.replace("v.gpr.rsp", "sp")
    prefix = displacement(row)
    head, rear = [f"v.gpr.{base} + bv({(prefix + i) % (1 << 64)}, 64)" for i in (0, 8)]
    other = "v.gpr.rsp + bv(40, 64)" if windows else "v.gpr.rsp + bv(8, 64)"
    finish = "Passed::mk(Refl(), Refl(), Refl(), Refl(), Refl(), Refl(), Refl(), "
    early = str(vector).lower()
    if vector:
        fast = ([] if windows else ["aligned"]) + ["Rights::writing(_, 16, a.perm.stack)", finish + "a.packed(yes))"]
    else:
        fast = ["a.put_next", "a.put_prev", finish + "word(a.empty(yes)))"]
    links = ["a.put_next", "a.read_owner"]
    if vector:
        links.reverse()
    slow = ["a.read_rear", "a.put_prev", "a.put_last", *links, "a.put_rear", f"a.put_head({early})",
            "a.put_first", finish + f"word(a.full({early}, no)))"]
    proof = pair(["a.read_head", f"λ yes => {pair(fast)}", f"λ no => {pair(slow)}"])
    return f"""    fn plan → Block {{
        Block::mk(
            λ v => Slots::mk({head}, {rear},
                {loc}, {other}),
            λ saved extra sp => {reg}, {release["offset"]})
    }}
    theorem run: plan.Runs(frame, features, lines) {{
        λ own pc v p start aligned a => Program::run(own := own.using(features), base := pc, lines := lines,
            p, [plan.stop], Passed(plan, frame, pc, v), frame.next, v, start, λ us => {proof})
    }}
"""



def operand(arg):
    if re.fullmatch(r"%r[a-z0-9]+", arg):
        return "Gpr::" + arg[1:]
    m = re.fullmatch(r"(-?0x[0-9a-f]+)?\(%(r[a-z0-9]+)\)", arg)
    if not m or m[2] == "rip":
        return None
    off = int(m[1] or "0", 0) % (1 << 64)
    reg = "Gpr::" + m[2]
    if m[2] in ("rsp", "rbp"):
        return f"Spill::stack({reg}, bv({off}, 64))"
    return f"Asm::after({reg}, {off})"


def normalize(z):
    """Use the hint only when we recognize it. Fall back to the original decoder."""
    raw = bytes.fromhex(z["bytes"])
    op, args = (z["hint"].split() + [""])[:2]
    if op in {"jmp", "je"}:
        width = 1 if len(raw) == 2 else 4
        delta = int.from_bytes(raw[-width:], "little", signed=True) % (1 << 64)
        jump = "jcc(Cond::equal, " if op == "je" else "jmp("
        return f"Asm::{jump}bv({delta}, 64))"
    if op == "movq" and re.fullmatch(r"%(rsp|rsi|rdi|rcx|rdx|r8|r9),%xmm0", args):
        return f"Install::Machine::movq(Xmm::x0, {operand(args.split(',')[0])})"
    if op == "punpcklqdq" and args == "%xmm0,%xmm0":
        return "Asm::punpck(Half::low, Lane::b64, Xmm::x0, Xmm::x0)"
    if args.count(",") != 1:
        return None
    src, dst = args.split(",")
    if op in {"movaps", "movups"} and src == "%xmm0" and operand(dst):
        align = "aligned" if op == "movaps" else "unaligned"
        return (f"Instr::simdMove(SimdMove::movStore(Alignment::{align}, Lane::single, "
                f"VecForm::legacy, {operand(dst)}, Xmm::x0.reg()))")
    if op not in ("lea", "mov", "cmp"):
        return None
    x, y = operand(src), operand(dst)
    if not x or not y:
        return None
    if op == "lea":
        return f"Instr::move(Move::lea(Size16Up::b64, {y}, {x}))"
    if op == "mov":
        op = "load" if "(" in x else "store" if "(" in y else "mov"
    return f"Asm::{op}(Size::b64, {y}, {x})"


def rewrite(row, label):
    hot, release = interval(row)
    run = {z["offset"] for z in hot}
    if packed(row):
        first = next(i for i, z in enumerate(row["lines"]) if z["hint"].startswith("punpcklqdq")) - 2
        run.update(z["offset"] for z in row["lines"][first:])
    require(release["offset"] not in run, "expected separate unlock")
    return code_blocks(row, label, lambda z: normalize(z) if z["offset"] in run else None)


def code_blocks(row, label, choose):
    """Mirror lift_code.decode's blocks and concatenation tree to keep each equality small."""
    original = f"Lift::{label}::{symbol(row)}"
    pieces = [f"    fn features → List<Feature> {{ {original}::features }}"]
    nodes = []
    for group in groups(row["lines"]):
        key = "block" + str(group[0]["offset"])
        items = []
        for z in group:
            raw = literal(bytes.fromhex(z["bytes"]))
            instr = choose(z)
            instr = instr or f"Lift::candidate(features, {raw}).get(Triv).instr"
            items.append(f"            AsmLine::mk({raw}, {instr}),")
        body = "\n".join(items)
        pieces.append(f"""    fn {key} → Code {{
        [
{body}
        ]
    }}

    theorem {key}_same: {key} = {original}::{key} {{ Refl() }}""")
        nodes.append((key, key + "_same"))
    while len(nodes) > 1:
        joined = [(f"({a} ++ {b})", f"concat({p}, {q})") for (a, p), (b, q) in zip(nodes[::2], nodes[1::2])]
        nodes = joined + ([nodes[-1]] if len(nodes) % 2 else [])
    (lines, eq), = nodes
    pieces.append(f"""    fn lines → Code {{ {lines} }}

    theorem exact: lines = {original}::lines {{
        {eq}
    }}""")
    return "\n\n".join(pieces)


def release_call(row):
    _, release = interval(row)
    at = release["offset"]
    raw = bytes.fromhex(release["bytes"])
    require(len(raw) == 5 and raw[0] == 0xe8, "expected a near relative unlock call")
    dest, sym, index = owner_linked.callee(row, owner_linked.checked(row), UNLOCK, at + 1)
    delta = 5 + int.from_bytes(raw[1:], "little", signed=True)
    require(delta >= 0 and row["linked"]["address"] + at + delta == dest,
            "expected a forward call to unlock")
    return release, dest, sym, index, delta


def release_proof(row, label, outer):
    release, dest, sym, index, delta = release_call(row)
    work = owner_linked.SITE + ".reg.work"
    piece = owner_linked.piece(row, label, [release], work)
    return f"""
    namespace Unlock {{
        fn body → Reloc::Body {{ {outer}::body }}

{piece}

        fn route → Reloc::Route {{ Reloc::Route::mk(body, part, {dest}, {sym}, {index}) }}

        theorem to: Reloc::To(route, {work}, b"uv_mutex_unlock", 5, {delta}) {{
            Reloc::To::mk(inside, Refl(), Refl(), Reloc::Call::mk(Refl(),
                Reloc::Reference::mk(Refl(), Refl(), Refl())), Refl())
        }}

        theorem call: Reloc::Pushes(route.edge({delta}), code) {{
            λ own v p room up => Program::run(own := own, base := v.rip, lines := code,
                p, [{delta}], Reloc::Pushed(route.edge({delta}), v), 0, v, Linear::plus_zero(v.rip).symm,
                λ us => (Rights::writing(_, 8, room.slot), (room.destination,
                    Reloc::Pushed::mk(Returning::Enter::mk(Refl(), Refl(), Refl(), up), Refl(), Refl(), Refl()))))
        }}
    }}

    theorem transfer: Exit({outer}::instance, {work}, plan, Unlock::route, {delta}) {{
        Exit::mk(result, Reloc::Direct::mk(Unlock::to, Refl(), Unlock::call), Refl(), Refl(), Refl())
    }}
"""


def program(row, name, side):
    label = name + side
    outer = f"Work::Observed::{name}::{side}"
    local = "λ v => Linear::plus_zero(v.gpr.rsp).symm" if row["abi"] == "sysv" else "λ _ => Refl()"
    upper = "BitVec::add_assoc(v.gpr.rsp, bv(32,64), bv(8,64)).symm" if row["abi"] == "windows" else "Refl()"
    var, _ = owner_linked.carried(row)
    advance = displacement(row)
    return f"""namespace C::Object::Detach::Observed::{name}::{side} {{
    fn frame → Work::Prologue {{ {outer}::frame }}

{rewrite(row, label)}

{block(row)}
    theorem result: Checked(plan, frame, {outer}::body.features, {outer}::body.lines) {{
        have direct: Checked(plan,frame,features,lines) := Checked::mk(
            λ v => Adjacent::mk(BitVec::add_assoc(v.gpr.{var}, bv({advance},64), bv(8,64)).symm, {upper}),
            λ v => BitVec::add_assoc(v.gpr.{var}, bv({advance},64), bv(16,64)), {local}, le_of_leb(Refl()), run);
        rw(exact) in direct;
        direct
    }}
{release_proof(row, label, outer)}
}}
"""
