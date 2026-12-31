"""Generate startup proofs for two observed Linux x86-64 instruction schedules.

Disassembly hints select candidate boundaries. The kernel checks the paths
through the entire decoded body, including transfers to the error handlers.
"""

from k1 import require
from owner_delivery import locate
from owner_linked import SITE, pair
from owner_stores import effects


def edge(row, name):
    pos = locate(row, name)
    fields = row["relocation"]["fields"]
    rows = [(i, r) for i, r in enumerate(fields) if r["at"] == row["start"] + pos]
    require(len(rows) == 1, f"expected a single relocation for {name}")
    index, field = rows[0]
    values = [v for v in row["relocation"]["values"] if v["name"] == name
              and v["symbol"] == field["symbol"] and v["via"] == field["via"]]
    require(len(values) == 1 and field["via"] == "plt", f"uncertain reference to {name}")
    dest = values[0]["address"]
    delta = (dest - row["linked"]["address"]) % 2**64
    return f"Reloc::Edge::mk({pos + 4}, {delta}, {dest}, {field['symbol']}, {index})"


def branch(line):
    data = bytes.fromhex(line["bytes"])
    require(len(data) in (2, 6), "expected a short or near conditional jump")
    n = 1 if len(data) == 2 else 4
    return line["offset"] + len(data) + int.from_bytes(data[-n:], "little", signed=True)


def linux(name, row, layout, side):
    _, _, saved, _, _, _ = effects(row, layout)
    lines = row["lines"]
    signs = [i for i, z in enumerate(lines) if z["hint"].startswith("js ")]
    guards = [z for z in lines if z["hint"].startswith("je ")]
    require(len(signs) == 2 and guards and signs[0] + 1 < len(lines), "unexpected startup branches")
    error, close = (branch(lines[i]) for i in signs)
    opened = branch(guards[0])
    request = lines[signs[0] + 1]["offset"]

    spills = ", ".join("v.gpr." + r for r in saved)
    gcc = "r13" in saved
    names = ("r13", "rbx", "r12") if gcc else ("rbx", "r15", "r14")
    kept = ", ".join("s." + r for r in names)
    held = "r13 = v.gpr.rdi, rbx = v.gpr.rsi, r12 = v.gpr.rdx" if gcc else "rbx = v.gpr.rdi"
    regs = ", ".join(r + " = w.gpr." + r for r in names)
    pushes = ["q.writes." + "right." * i + "left" for i in range(len(saved))]
    pushes += ["Rights::reading(Linux::input(v).watcher(), 4, q.read)",
               "λ equal => Inl(⟨q.closed(equal), Refl()⟩)",
               "λ different => Inr(⟨q.opened(different), Linux::Join::mk(Refl(), Refl(), Refl(), q.last)⟩)"]
    params = "own: Rights, v: View, p: Program(own, v.rip, code), q: Linux::Room(watch, own, v)"
    return f"""
namespace C::Object::Work::Observed::{name}::{side}::Start {{
    fn body → Reloc::Body {{ Async::body }}

    fn code → Code {{ body.lines }}

    fn part → Reloc::Piece {{ body.whole(Async::part.entry) }}

    theorem whole: Reloc::Whole(body, {SITE}.reg.init, part) {{
        Reloc::Whole::mk(Async::inside.decoded, Refl(), Refl(), Refl())
    }}

    fn block → Block {{ Block::mk(body, Async::part, Async::init) }}

    fn watch → Linux::Watch {{
        Linux::Watch::mk(part, λ v => [{spills}], λ s => Args::mk({kept}),
            {edge(row, "eventfd")}, {edge(row, "uv__io_init_start")}, {error}, {close})
    }}

    theorem event: Reloc::Named(body, part, watch.event, b"eventfd") {{
        Reloc::Named::mk(Refl(), Refl(), Reloc::Call::mk(Refl(), Reloc::Reference::mk(Refl(), Refl(), Refl())), Refl())
    }}

    theorem io: Reloc::Named(body, part, watch.io, b"uv__io_init_start") {{
        Reloc::Named::mk(Refl(), Refl(), Reloc::Call::mk(Refl(), Reloc::Reference::mk(Refl(), Refl(), Refl())), Refl())
    }}

    fn fresh(v, u: View) → View {{
        u with {{ rip = v.rip + bv({opened}, 64), mem = watch.stack(v).mem,
            gpr = u.gpr with {{ rsp = watch.slot(v), rdi = v.gpr.rdi, rsi = v.gpr.rsi, rdx = v.gpr.rdx, {held} }},
            flags = u.flags with {{ df = v.flags.df }} }}
    }}

    fn either(v,u:View) → Sort {{
        (Linux::Fresh(v) ∧ u = fresh(v,u)) ∨ (¬Linux::Fresh(v) ∧ Linux::Join(watch, block,v,u))
    }}

    theorem branch({params}): Eventually(own, either(v), v) {{
        Program::run(own := own, base := v.rip, lines := code, p, [block.part.offset, {opened}],
            either(v), 0, v, Linear::plus_zero(v.rip).symm, λ us => {pair(pushes)})
    }}

    theorem create({params}, u:View, test: Linux::Fresh(v)):
        Eventually(own, Linux::Dispatch(watch, block, v),fresh(v,u))
    {{
        Program::run(own := own, base := v.rip, lines := code, p, [watch.event.origin()],
            Linux::Dispatch(watch, block, v), {opened}, fresh(v,u), Refl(),
            λ us => Inl(⟨test, Returning::Sending::mk(Refl(), Refl(), Linux::Event::mk(
                Returning::Enter::mk(Refl(), Refl(), Refl(), q.up), Refl(), Bits::cleared(v.gpr.rdi), Refl()))⟩))
    }}

    theorem start({params}): Eventually(own, Linux::Dispatch(watch, block, v), v) {{
        Eventually::then(own:=own, P:=either(v), Q:=Linux::Dispatch(watch,block,v), v:=v,
            branch(own,v,p,q), λ u g => match g {{
                Inl(h) => Eventually::along(h.right.symm, create(own,v,p,q,u,h.left)),
                Inr(h) => Eventually::now(u,Inr(h)),
            }})
    }}

    fn good(v,w,u:View) → View {{
        u with {{ rip = v.rip + bv({request},64), mem = w.mem,
            gpr = u.gpr with {{ rsp = w.gpr.rsp, rax = w.gpr.rax, {regs} }},
            flags = u.flags with {{ df = w.flags.df }} }}
    }}

    fn passed(v,w,u:View) → Sort {{
        Linux::Failed(watch.error,v,w,u) ∨ (Linux::result(w).sign_bit() = false ∧ u = good(v,w,u))
    }}

    theorem errno({params}, w:View, h: Linux::Back(watch, watch.event, v, w)):
        Eventually(own, passed(v,w), w)
    {{
        Program::run(own := own, base := v.rip, lines := code, p, [watch.error, {request}],
            passed(v,w), watch.event.next, w, h.pc, λ us =>
                (λ neg => Inl(Linux::Failed::mk(Refl(), c_sign(neg), Refl())), λ ok => Inr(⟨c_sign(ok),Refl()⟩)))
    }}

    theorem begin_io({params}, w:View, h: Linux::Back(watch, watch.event, v, w),
        u: View, ok: Linux::result(w).sign_bit()=false):
        Eventually(own, Linux::Request(watch,v,w),good(v,w,u))
    {{
        have parent := cong_fn(λ (a: Args) => a.parent, h.saved);
        Program::run(own := own, base := v.rip, lines := code, p, [watch.io.origin()],
            Linux::Request(watch, v, w), {request}, good(v,w,u), Refl(), λ us =>
                Inr(Returning::Sending::mk(Refl(),h.sp,Linux::Io::mk(Returning::Enter::mk(Refl(),
                        cong_fn(Returning::down, h.sp),
                        cong_fn(λ t => w.mem.write(8, Returning::down(t), watch.io.resume(v.rip)), h.sp), h.up),
                        h.saved, ok, parent, cong_fn(λ x => x + bv(456,64), parent), Refl(), Refl(), Refl()))))
    }}

    theorem next({params}, w:View, h: Linux::Back(watch, watch.event, v, w)):
        Eventually(own, Linux::Request(watch, v, w), w)
    {{
        Eventually::then(own:=own, P:=passed(v,w), Q:=Linux::Request(watch,v,w), v:=w,
            errno(own,v,p,q,w,h), λ u g => match g {{
                Inl(bad) => Eventually::now(u,Inl(bad)),
                Inr(ok) => Eventually::along(ok.right.symm, begin_io(own,v,p,q,w,h,u,ok.left)),
            }})
    }}

    theorem finish({params}, w: View, h: Linux::Back(watch, watch.io, v, w)):
        Eventually(own, Linux::Check(watch, block, v, w), w)
    {{
        let a := watch.keep(w.saved());
        have granted := q.write;
        rw(Linux::writer, -h.saved) in granted;
        have right: own.Writes(Range::mk(a.parent + bv(512,64),4)) := granted;
        have tail: Linux::input(v).last(w.mem.write(4,a.parent+bv(512,64),bv(0xffffffff,32))) =
            Linux::input(v).last(v.mem) := {{
            have intact: w.mem.write(4,a.parent+bv(512,64),bv(0xffffffff,32)).Agree(w.mem,Linux::input(v).tail()) := {{
                rw(-h.saved);
                by c_frame
            }};
            Bytewise::same_word(_,_,64,8,Linux::input(v).queue(),intact).trans(h.tail)
        }};
        Program::run(own := own, base := v.rip, lines := code, p, [watch.close, block.part.offset],
            Linux::Check(watch, block, v, w), watch.io.next, w, h.pc, λ us =>
                (λ neg => Inl(Linux::Failed::mk(Refl(), c_sign(neg), Refl())),
                 λ ok => (Rights::writing(a.parent+bv(512,64),4,right),
                    Inr(⟨c_sign(ok),Linux::Join::mk(Refl(),h.sp,h.saved,tail)⟩))))
    }}

    theorem steps: Linux::Steps(watch, block) {{ Linux::Steps::mk(start, next, finish) }}

    theorem proven: Linux::Proven(watch, block, {SITE}) {{
        Linux::Proven::mk(whole, Refl(), Refl(), Refl(), event, io, steps)
    }}
}}
"""
