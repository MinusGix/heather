"""Resume uv_queue_work at the return from uv_once through the call to uv_mutex_lock."""

import re

import constant_slot
import owner_linked
from submit_assembly import object_module
from k1 import require
from owner_linked import pair
import queue_assembly as asm
import submit_assembly as front

IMPORTS = front.IMPORTS + """import examples::c::submit::publish;
import examples::c::tactic::resume;
import x86::Syntax::Simd;
import x86::Syntax::LaneSize;
import x86::Syntax::VecShape;
import x86::Thread::Vecs::{ Xmm };
import x86::Thread::Tree;
import x86::Thread::Ranges;
"""


def normalize(z):
    op, args = (z["hint"].split() + [""])[:2]
    if op == "movq":
        if args == "%rax,%xmm1":
            return "Install::Machine::movq(Xmm::x1, Gpr::rax)"
        m = re.fullmatch(r"(-?0x[0-9a-f]+)\(%rip\),%xmm0", args)
        if m:
            d = front.displacement(int(m[1], 0))
            return ("Instr::simdMove(SimdMove::movFromInt(Encoding::legacy, Size16Up::b64, Xmm::x0.reg(), "
                    f"GprMem::mem(Address(seg = Seg::ds, origin = AddrOrigin::rip, disp = {d}, "
                    "addressSize = Size16Up::b64))))")
    if op == "punpcklqdq" and args == "%xmm1,%xmm0":
        return "Asm::punpck(Half::low, Lane::b64, Xmm::x0, Xmm::x1)"
    if op == "movups":
        return asm.normalize(z)
    return front.normalize(z)


def parts(row):
    first = front.parts(row)
    lines = row["lines"]
    i = lines.index(first["call"]) + 1
    j = next(k for k in range(i, len(lines)) if lines[k]["hint"].startswith("call"))
    body = lines[i:j + 1]
    require(all(normalize(z) for z in body), "unsupported assignment instruction")
    refs = [z for z in body if "(%rip)" in z["hint"]]
    require(len(refs) == 3, "expected two local functions and the lock")
    direct = not any(z["hint"].startswith("movq") for z in body)
    if direct:
        work, done, mutex = refs
        method = "immediate"
    else:
        done, work, mutex = refs
        require(work["hint"].startswith("movq"), "missing function pointer load")
        owner = next(z for z in body if z["hint"].startswith("mov "))
        method = "before" if work["offset"] < owner["offset"] else "after"
    return dict(first=first, work=work, done=done, mutex=mutex, method=method,
                offsets={z["offset"] for z in body}, call=body[-1])


def descriptor(row, p):
    win = p["first"]["win"]
    if p["method"] == "immediate":
        node, mutex = ("extra.rsi" if win else "saved.rbx"), "addr"
    else:
        node, mutex = ("extra.rdi", "extra.rsi") if win else ("saved.r12", "saved.rbp")
    return front.descriptor(row, p["first"]) + f"""
    fn middle → Middle {{
        Middle::mk(Method::{p['method']}, {front.relative(p['work'])}, {front.relative(p['done'])},
            {front.relative(p['mutex'])}, {front.edge(row, p['call'], 'uv_mutex_lock')},
            λ addr saved extra => Ticket::mk(prefix.saved(saved, extra).request, {node}, {mutex}))
    }}
"""


def path(p):
    steps = {
        "immediate": ["h.room.owner", "h.room.first", "h.room.last"],
        "before": ["h.read", "h.room.owner", "h.room.both"],
        "after": ["h.room.owner", "h.read", "h.room.both"],
    }[p["method"]]
    steps += ["Rights::writing(_, 8, h.next.slot)", "h.next.destination",
              "Locking::mk(Returning::Enter::mk(Refl(), Refl(), Refl(), h.up), Refl(), Refl(), Refl())"]
    return f"""
    theorem publish: middle.Runs(prefix, features, lines) {{
        λ own pc z program h =>
            c_resume(own := own.using(features), base := pc, lines := lines, program, [middle.lock.delta],
                Locking(prefix, middle, pc, z), prefix.once.next, z, h.here,
                λ us => {pair(steps)})
    }}
"""


def targets(row, p):
    image = owner_linked.checked(row)
    base = row["linked"]["address"] - row["start"]
    work = image.address("uv__queue_work")
    done = image.address("uv__queue_done")
    require(min(work, done) >= base, "unexpected callback section")
    slot = None
    if p["method"] != "immediate":
        slot = constant_slot.observe(row, image, front.end(p["work"]), work)
    lock = front.memory(row, p["mutex"], "mutex")
    return dict(mode=p["method"], constant=slot, work=work, worker=work - base, done=done, completion=done - base,
                mutex=lock, lock=image.address("uv_mutex_lock"), resume=front.end(p["call"]))


def binding(row, p, build):
    t = targets(row, p)
    src = "Source::Submit::Observed::" + build
    location, value = "Location::code", 'c_text(b"uv__queue_work")'
    prefix = ""
    if t["constant"] is not None:
        x = t["constant"]
        data, fix = constant_slot.terms(x)
        prefix = f"""
    fn data → Reloc::Constant {{ {data} }}
    fn access → Reloc::Access {{ {front.access(x)} }}
    fn adjustment → Reloc::Fix {{ {fix} }}
"""
        location = "Location::slot(data, access, adjustment)"
        value = 'c_constant(b"uv__queue_work")'
    return f"""{prefix}
    fn next → Publish {{
        Publish::mk(middle, {front.bss(t['mutex'])}, {front.access(t['mutex'])},
            {t['worker']}, {t['completion']}, {location})
    }}

    theorem bound: next.location.Binds(site, middle, next.worker) {{
        ⟨Refl(), by {value}⟩
    }}

    theorem global: Reloc::InBss(body, middle.mutex, b"mutex", next.mutex, 0, next.ref) {{
        by c_bss(b"mutex")
    }}

    theorem lock: Reloc::Named(body, site.part(), middle.lock, b"uv_mutex_lock") {{
        by c_call(b"uv_mutex_lock")
    }}

    theorem ready: CheckedPost({src}::source, site, next) {{
        CheckedPost::mk(verified, lock, Refl(), global, bound, by c_text(b"uv__queue_done"),
            Middle::exact(publish, exact))
    }}
"""


def machine(name, build, rows):
    sections = [IMPORTS, "import self::submit;\nimport self::objects;\n"]
    for side, row in rows.items():
        label = "Submission" + name + side
        p = parts(row)
        offsets = p["offsets"] | p["first"]["offsets"]
        terms = asm.code_blocks(row, label, lambda z: normalize(z) if z["offset"] in offsets else None)
        sections.append(f"""
namespace C::Object::Submit::Observed::{name}::{side} {{
{owner_linked.body(row, label)}

{terms.replace("concat(", "Detach::concat(")}

{descriptor(row, p)}
{front.path(p["first"])}
{front.binding(row, p["first"], label, build)}
{path(p)}
{binding(row, p, build)}
}}
""")
    return "\n".join(sections)
