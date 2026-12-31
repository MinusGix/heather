"""Proof obligations for the conditional branches before a table access."""

from check import literal
from dispatch_terms import update, decision
from dispatch_source import entries_term
from k1 import require
from scalar_proof import IMPORTS as SCALAR

IMPORTS = SCALAR.replace("examples::c::scalar::refine", "examples::c::dispatch::path") + """
import x86::Thread::Eager;
import x86::Thread::Path;
import x86::Thread::Asks;
"""


def jump(w):
    value = w["preset"]
    preset = "Preset::unused" if value is None else f"Preset::literal({value})"
    if w.get("bitset"):
        preset = "Preset::original"
    return f"""Window::mk({w["offset"]}, {w["lo"]}, {w["count"]}, Index::{w["source"]}, {preset})"""


def control(image, row):
    windows = image["windows"]
    direct = [(k, v) for k, v in row["entries"] if not any(w["lo"] <= k < w["lo"] + w["count"] for w in windows)]
    js = ",\n        ".join(jump(w) for w in windows)
    return f"""    fn plan → Plan {{ Plan::mk([
        {js},
    ], {entries_term(direct)}, {row["default"] % 2 ** 32}) }}"""


def program(body):
    names, lines = [], []
    for step in body["lines"]:
        name = f'pc{step["offset"]}'
        value = literal(bytes.fromhex(step["data"]))
        lines.append(f"    fn {name} → AsmLine {{ AsmLine::mk({value}, Frame::line({value}).get(Triv).instr) }}")
        names.append(name)
    words = ",\n        ".join(", ".join(names[i:i+12]) for i in range(0, len(names), 12))
    return "\n".join(lines) + f"""

    fn code → Code {{ [
        {words},
    ] }}"""


def enter(i, w):
    ready = "Refl()" if w["preset"] is not None or w.get("bitset") else "()"
    same = "Same::mk(Refl(), Refl(), Refl(), Refl(), Refl(), Refl(), Refl(), g.up)"
    proof = f"Enter::mk({same}, Refl(), by bv_decide, by bv_decide, by bv_decide, {ready})"
    return "Inr(" * (i + 1) + f"Inl({proof})" + ")" * (i + 1)


def returned():
    return """(Rights::reading(v.gpr.rsp, 8, g.readable), (g.lands, Inl(⟨by bv_decide,
        Returns::mk(Frame::Returned::mk(HasReturned::mk(Refl(), Refl(), Refl(), Refl(), g.up),
            Refl(), Refl(), ⟨Refl(), Refl()⟩), by bv_decide)⟩)))"""


def direct_path(image):
    steps = {row["offset"]: row for row in image["main"]["lines"]}
    stops = {w["offset"]: enter(i, w) for i, w in enumerate(image["windows"])}
    names, proofs = [], []

    def visit(start, before, fuel, guards, live):
        live = live.copy()
        if start in stops:
            return stops[start]
        n = len(names)
        local = f"v{n}"
        state = f"{local}(v, us)" if n else "v"
        names.append(f"    fn {local}(v: View, us: ℕ → Undefined) → View {{ {before} }}")
        at, left = start, fuel
        while True:
            require(left > 0, "cycle before dispatch")
            row = steps[at]
            op = row["op"]
            left -= 1
            if op == "ret":
                proof = returned()
                hs = "".join(f",\n        {name}: {t}" for name, t in guards)
                tags = "".join(", " + key for key, _ in guards)
                for label, goal in [("skip", "plan.Skips(argument(v))"),
                                    ("value", f"accumulator({state}) = plan.value(argument(v))")]:
                    proofs.append(f"""    theorem {label}{n}(v: View, us: ℕ → Undefined{hs}):
        {goal}
    {{ by bv_decide }}""")
                    proof = proof.replace("by bv_decide", f"{label}{n}(v, us{tags})", 1)
                break
            nxt = at + len(bytes.fromhex(row["data"]))
            if op == "jmp":
                at = row["target"]
                state = f"{state}.at(v.rip + bv({at}, 64))"
            elif op.startswith("j"):
                flag = f"test{n}"
                names.append(f"    fn {flag}(x: u32) → Bool {{ {decision(live, op)} }}")
                proofs.append(f"""    theorem bit{n}(v: View, us: ℕ → Undefined):
        {flag}(argument(v)) = condition(pc{at}, {state})
    {{ by bv_decide }}""")
                def branch(tgt, bit):
                    arg = f"h{n}", f"{flag}(argument(v)) = {bit}"
                    return visit(tgt, f"{state}.at(v.rip + bv({tgt}, 64))", left, [*guards, arg], live)
                yes, no = branch(row["target"], "true"), branch(nxt, "false")
                proof = f"(λ b => {{ have h{n} := bit{n}(v, us).trans(b); {yes} }},\n        λ b => {{ have h{n} := bit{n}(v, us).trans(b); {no} }})"
                break
            else:
                update(live, row)
                state = f"after(pc{at}, us({left}), v.rip + bv({nxt}, 64), {state})"
                at = nxt
            if at in stops:
                proof = stops[at]
                break
        args = "".join(f",\n        {name}: {t}" for name, t in guards)
        proofs.append(f"""    theorem path{n}(own: Rights, v: View, us: ℕ → Undefined, g: Called(own, v){args}):
        Path::Asks(own, code, {list(stops)}, v.rip, plan.Stage(v), {fuel}, us, [], {start}, code.from({start}),
            State::of({local+"(v, us)" if n else "v"}))
    {{
        {proof}
    }}""")
        return f"path{n}(own, v, us, g" + "".join(", " + key for key, _ in guards) + ")"

    first = visit(0, "v", len(steps), [], {"ecx": "x", "eax": "x"})
    proofs.append(f"""    theorem dispatch: (own: Rights) → (v: View) → Program(own, v.rip, code) → Called(own, v)
        → Eventually(own, plan.Stage(v), v)
    {{
        λ own v pg g => Program::run(own := own, base := v.rip, lines := code, pg, {list(stops)},
            plan.Stage(v), 0, v, Linear::plus_zero(v.rip).symm, λ us => {first})
    }}""")
    return "\n".join(names), proofs
