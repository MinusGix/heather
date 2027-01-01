"""Resume uv_queue_work at the return from uv_once through the call to uv_mutex_lock."""

import re

import constant_slot
import owner_linked
from submit_assembly import object_module
from k1 import require
from owner_linked import pair
import queue_assembly as asm
import submit_assembly as front

IMPORTS = front.IMPORTS + """import examples::c::submit::packed;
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


SCALAR = ("owner", "first", "last")


def stores(body, win):
    """Infer the order and address producers from destinations. Check both in the path proof."""
    base = 136 if win else 88
    role = {base + 16: "owner", base: "first", base + 8: "last"}
    order, refs = [], {}
    for i, instr in enumerate(body):
        match = re.fullmatch(r"mov\s+(%\w+),(0x[0-9a-f]+)\(%\w+\)", instr["hint"])
        if not match:
            continue
        key = role[int(match[2], 16)]
        order.append(key)
        if key != "owner":
            require(i > 0 and body[i - 1]["hint"].startswith("lea")
                    and body[i - 1]["hint"].split()[1].endswith("(%rip)," + match[1]),
                    "expected a PC-relative function address before the store")
            refs[key] = body[i - 1]
    require(len(order) == 3 and set(order) == set(SCALAR), "expected three different job stores")
    return tuple(order), refs["first"], refs["last"]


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
    order = None
    vector = None
    if direct:
        order, work, done = stores(body, first["win"])
        mutex = refs[-1]
        method = "immediate"
    else:
        done, work, mutex = refs
        vector = body[-2]["offset"]
        require(body[-2]["hint"].startswith("movups"), "expected a packed store before the lock")
        require(work["hint"].startswith("movq"), "missing function pointer load")
        owner = next(z for z in body if z["hint"].startswith("mov "))
        method = "before" if work["offset"] < owner["offset"] else "after"
    return dict(first=first, vector=vector, work=work, done=done, mutex=mutex, method=method, order=order,
                offsets={z["offset"] for z in body}, call=body[-1])


def schedule(p):
    order = p["order"]
    if not order or order == SCALAR:
        return "", "Method::" + p["method"]
    put = dict(owner="q.link(win)", first="q.work(win, x)", last="q.done(win, y)")
    writes = ", ".join(put[name] for name in order)
    return f"""
    fn writes(q: Held, win: Bool, x, y: Linear) → List<Effect::Put> {{ [{writes}] }}

    theorem reordered(q: Held, win: Bool, x, y: Linear): Effect::Same(writes(q, win, x, y), q.order(win, x, y)) {{
        match win {{
            false => by c_stores,
            true => by c_stores,
        }}
    }}
""", "Method::direct(Schedule::mk(writes, reordered))"


def descriptor(row, p):
    win = p["first"]["win"]
    if p["method"] == "immediate":
        node, mutex = ("extra.rsi" if win else "saved.rbx"), "addr"
    else:
        node, mutex = ("extra.rdi", "extra.rsi") if win else ("saved.r12", "saved.rbp")
    proof, method = schedule(p)
    return front.descriptor(row, p["first"]) + proof + f"""
    fn middle → Middle {{
        Middle::mk({method}, {front.relative(p['work'])}, {front.relative(p['done'])},
            {front.relative(p['mutex'])}, {front.edge(row, p['call'], 'uv_mutex_lock')},
            λ addr saved extra => Ticket::mk(prefix.saved(saved, extra).request, {node}, {mutex}))
    }}
"""


def packed(p):
    at = p["vector"]
    first = ["h.read", "h.room.owner"]
    if p["method"] == "after":
        first.reverse()
    first.append("Routine::Checkpoint::mk(Refl(), Staged::mk(Refl(), Refl(), Refl(), Refl(), Refl(), "
                 "Refl(), h.up, Refl(), Refl()))")
    last = ["r.store(h)", "r.push(h)", "h.next.destination",
            "Locking::mk(Returning::Enter::mk(Refl(), r.stack, r.bytes, r.up), r.first, r.ticket, r.stable)"]
    return f"""
    theorem vector_path: Routine::Segment(lines, features, prefix.once.next, [{at}],
        λ own pc z => Continue(own, prefix, middle, pc, z), Routine::Checkpoint({at}, Staged(prefix, middle)))
    {{
        λ own pc z h us => {pair(first)}
    }}

    theorem publish_path: Routine::Next(lines, features, {at}, [middle.lock.delta],
        λ own pc z => Continue(own, prefix, middle, pc, z), Staged(prefix, middle), Locking(prefix, middle))
    {{
        λ own pc z w h r us => {front.via("middle.lock.delta", pair(last))}
    }}

    theorem publish: middle.Runs(prefix, features, lines) {{
        λ own pc z program h => Routine::across(vector_path, publish_path, own, pc, z, program, h.here, h)
    }}
"""


def path(p):
    if p["vector"] is not None:
        return packed(p)
    steps = ["h.room." + x for x in p["order"]]
    steps += ["Rights::writing(_, 8, h.next.slot)", "h.next.destination",
              "Locking::mk(Returning::Enter::mk(Refl(), Refl(), Refl(), h.up), by c_relative, Refl(), Refl())"]
    return f"""
    theorem publish_path: Routine::Segment(lines, features, prefix.once.next, [middle.lock.delta],
        λ own pc z => Continue(own, prefix, middle, pc, z), Locking(prefix, middle))
    {{
        λ own pc z h us => {front.via("middle.lock.delta", pair(steps))}
    }}

    theorem publish: middle.Runs(prefix, features, lines) {{
        λ own pc z program h => Routine::continue_at(publish_path, own, pc, z, program, h.here, h)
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
    if any(parts(row)["order"] not in (None, SCALAR) for row in rows.values()):
        sections.append("import examples::c::tactic::stores;\n")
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
