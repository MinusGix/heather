"""Verify the stores common to first and later initialization of libuv's work callback."""

from k1 import require
from owner_linked import SITE, body, checked, object_code, pair, piece


def effects(row, layout):
    """Identify the join after the platform startup and the callback assignment."""
    lines = row["lines"]
    stop = f'0x{layout["callback"]:x}('
    end = next((i for i, z in enumerate(lines) if z["hint"].startswith("mov") and "," + stop in z["hint"]), -1)
    require(end > 0, "missing callback store")
    opening = next((i + 1 for i, z in enumerate(lines[:end]) if z["hint"].startswith("je ")), 0)
    saved = [r["hint"].split("%")[1] for r in lines[:opening] if r["hint"].startswith("push")]
    require(bool(opening) == (row["abi"] == "sysv"), "unexpected initializer guard")
    lines = lines[opening:end + 1]
    limit = lines[-1]["offset"] + len(bytes.fromhex(lines[-1]["bytes"]))
    early = [z for z in lines if z["hint"].startswith("movl")]
    require(early and "$" in early[0]["hint"], "missing type and flags")
    writes = ["Effect::Put::mk(q.handle + bv(88, 64), 4, bv(8, 32))",
              "Effect::Put::mk(q.handle + bv(16, 64), 4, bv(1, 32))"]
    if "0x10(" in early[0]["hint"]:
        writes.reverse()
    writes.append("Effect::Put::mk(q.handle + bv(32, 64), 8, q.parent + bv(16, 64))")
    later = ["Effect::Put::mk(q.handle + bv(40, 64), 8, last)",
             "Effect::Put::mk(last, 8, q.handle + bv(32, 64))",
             "Effect::Put::mk(q.parent + bv(24, 64), 8, q.handle + bv(32, 64))"]
    if row["abi"] == "sysv":
        later.append("Effect::Put::mk(q.handle + bv(80, 64), 8, bv(0, 64))")
        regs = ("r13", "rbx", "r12", "rax") if "r13" in saved else ("rbx", "rsi", "rdx", "rcx")
    else:
        later += ["Effect::Put::mk(q.handle + bv(48, 64), 4, bv(0xffffffff, 32))",
                  "Effect::Put::mk(q.handle + bv(216, 64), 1, bv(0, 8))"]
        regs = ("rcx", "rdx", "r8", "r9" if "0x10(" in lines[1]["hint"] else "rax")
    return lines, limit - lines[0]["offset"], saved, writes, later, regs


def steps(lines, writes, later):
    def permissions(slot, items):
        return [f"q.{slot}." + "right." * i + "left" for i in range(len(items))]

    before = ["Rights::writing(init.values(v).owner(layout), 8, q.pointer)"] + permissions("before", writes)
    post = permissions("rest", later)
    if any(",%eax" in z["hint"] and "0x58(" in z["hint"] for z in lines):
        post.insert(3, "Rights::reading(init.values(v).status(), 4, q.flags(Refl()))")
    post.insert(0, "Rights::reading(init.values(v).queue(), 8, q.queue)")
    return pair([*before, "Refl()"]), pair([*post, "Refl()"])


GEOMETRY = """    theorem post(a, f, last: Linear,
        inst tail: Tactic::Apart(last, 8, embedded(layout, a, f).owner(layout), 8),
    ): Effect::Away(embedded(layout, a, f).link(layout), init.finish(embedded(layout, a, f), last)) {
        by c_away
    }

    theorem geometry: Geometry(init, layout) {
        λ a f => Slots::mk(by c_apart, by c_away, by c_apart, by c_away,
            λ last clear => post(a, f, last, tail := Tactic::Apart::mk(clear)))
    }"""


def stores(name, row, layout, side):
    checked(row)
    lines, limit, _, writes, later, regs = effects(row, layout)
    proof, second = steps(lines, writes, later)
    tail = lines[-1]["offset"] - lines[0]["offset"]
    cut = next(z["offset"] for z in lines if "0x18(" in z["hint"]) - lines[0]["offset"]
    parent, child, cb, cursor = regs
    label = name + side + "Async"
    value = f"Source::Owner::Measured::{name}::layout"
    return f"""{object_code(row, label, expose_bytes=True)}

namespace C::Object::Work::Observed::{name}::{side}::Async {{
{body(row, label)}

{piece(row, label, lines, SITE + ".reg.init")}

    fn layout → Source::Owner::Layout {{ {value} }}

    fn init → Initializer {{
        Initializer::mk(Target::{row["abi"]}, λ v => Args::mk(v.gpr.{parent}, v.gpr.{child}, v.gpr.{cb}),
                        λ q => [{", ".join(writes)}],
                        λ q last => [{", ".join(later)}], {limit})
    }}

{GEOMETRY}

    fn state(v, w: View) → View {{
        let a := init.values(v);
        w with {{ rip = v.rip + bv({cut}, 64),
            mem = init.mid(layout, v), gpr = w.gpr with {{
                rsp = v.gpr.rsp, {parent} = a.parent, {child} = a.handle,
                {cb} = a.callback, {cursor} = a.handle + bv(32, 64) }} }}
    }}

    fn at_queue(v, w: View) → Sort {{ w = state(v, w) }}

    theorem first(own: Rights, v: View, p: Program(own, v.rip, code), q: Access(init, layout, own, v)):
        Eventually(own, at_queue(v), v)
    {{
        Program::run(own := own, base := v.rip, lines := code, p, [{cut}],
            at_queue(v), 0, v, Linear::plus_zero(v.rip).symm, λ us => {proof})
    }}

    fn inserted(v, w: View) → View {{
        let a := init.values(v);
        w with {{ rip = v.rip + bv({tail}, 64),
            mem = init.insert(layout, v), gpr = w.gpr with {{
                rsp = v.gpr.rsp, {child} = a.handle, {cb} = a.callback }} }}
    }}

    fn at_save(v, w: View) → Sort {{ w = inserted(v, w) }}

    theorem update(own: Rights, v: View, p: Program(own, v.rip, code), q: Access(init, layout, own, v),
        w: View, h: at_queue(v, w)):
        Eventually(own, at_save(v), w)
    {{
        have eq: w = state(v, w) := h;
        rw(eq);
        Program::run(own := own, base := v.rip, lines := code, p, [{tail}],
            at_save(v), {cut}, state(v, w), Refl(), λ us => {second})
    }}

    theorem save(own: Rights, v: View, p: Program(own, v.rip, code), q: Access(init, layout, own, v),
        w: View, h: at_save(v, w)):
        Eventually(own, Written(init, layout, v), w)
    {{
        have eq: w = inserted(v, w) := h;
        rw(eq);
        Program::run(own := own, base := v.rip, lines := code, p, [{limit}],
            Written(init, layout, v), {tail}, inserted(v, w), Refl(), λ us =>
                (Rights::writing(init.values(v).saved(layout), 8, q.callback), Written::mk(Refl(), Refl(), Refl())))
    }}

    theorem writes: init.Runs(layout, code) {{
        λ own v p q => Eventually::then(own := own, P := at_save(v), Q := Written(init, layout, v), v := v,
            Eventually::then(own := own, P := at_queue(v), Q := at_save(v), v := v,
                first(own, v, p, q), update(own, v, p, q)), save(own, v, p, q))
    }}
}}
"""
