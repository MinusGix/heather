"""Proofs for a register-only shift and two bit tests."""

from dispatch_paths import jump
from k1 import require


def immediate(line):
    return int(line["text"].split(",")[1], 0)


def result(proof):
    return f"""(Rights::reading(w.gpr.rsp, 8, g.readable), (g.lands, Returns::mk(Frame::Returned::mk(
                HasReturned::mk(Refl(), Refl(), Refl(), Refl(), g.up), Refl(), Refl(), ⟨Refl(), Refl()⟩),
                {proof})))"""


def masks(w, body):
    steps = {line["offset"]: line for line in body["lines"]}
    tail = [s for k, s in steps.items() if k >= w["offset"]]
    require([r["op"] for r in tail[:11]] ==
            ["mov", "shl", "test", "jne", "and", "jne", "cmp", "mov", "mov", "cmove", "ret"],
            "expected two bit tests and a conditional move")
    _, _, at, jump1, mid, jump2, end = [r["offset"] for r in tail[:7]]
    a, b, match, equal, other = map(immediate, [tail[i] for i in (2, 4, 6, 7, 8)])
    left, right = [immediate(steps[steps[addr]["target"]]) for addr in (jump1, jump2)]
    n = len(steps)
    test = lambda m: f"! beq(BitsTest::low(w) & {m}, bv(0, 32))"
    clauses = [f"""    fn group → Window {{ {jump(w)} }}

    fn bits(x, y: u32) → u32 {{
        if ! (y & {a}).eq_bit(0) {{ {left} }}
        else {{ if ! (y & {b}).eq_bit(0) {{ {right} }}
            else {{ if x.eq_bit({match}) {{ {equal} }} else {{ {other} }} }}
        }}
    }}

    fn expected(w: View) → u32 {{ bits(accumulator(w), BitsTest::low(w)) }}

    theorem first(w: View, yes: {test(a)} = true): {left} = expected(w) {{ by bv_decide }}

    theorem second(w: View, no: {test(a)} = false, yes: {test(b)} = true):
        {right} = expected(w)
    {{ by bv_decide }}

    fn later(pc: Linear, w: View, us: ℕ → Undefined) → View {{
        after(pc{at}, us({n-1}), pc + bv({jump1}, 64), w).at(pc + bv({mid}, 64))
    }}

    fn final(pc: Linear, w: View, us: ℕ → Undefined) → View {{
        after(pc{mid}, us({n-3}), pc + bv({jump2}, 64), later(pc, w, us)).at(pc + bv({end}, 64))
    }}

    theorem last(own: Rights, pc: Linear, w: View, g: Called(own, w), us: ℕ → Undefined,
        no: {test(a)} = false, no2: {test(b)} = false):
        Path::Asks(own, code, [], pc, Returns(w, expected(w)), {n-4}, us, [], {end}, code.from({end}),
            State::of(final(pc, w, us)))
    {{
        {result("by bv_decide")}
    }}

    theorem second_half(own: Rights, pc: Linear, w: View, g: Called(own, w), us: ℕ → Undefined,
        no: {test(a)} = false):
        Path::Asks(own, code, [], pc, Returns(w, expected(w)), {n-2}, us, [], {mid}, code.from({mid}),
            State::of(later(pc, w, us)))
    {{
        (λ yes2 => {result("second(w, no, yes2)")},
            λ no2 => last(own, pc, w, g, us, no, no2))
    }}

    theorem answer: BitsTest::Tests(code, {at}, bits) {{
        λ own pc w g us => (λ yes => {result("first(w, yes)")},
            λ no => second_half(own, pc, w, g, us, no))
    }}"""]
    for i in range(w["count"]):
        x, y = w["lo"] + i, 1 << i
        clauses.append(f"""    theorem shifted{i}(own: Rights, pc: Linear, w: View, g: Called(own, w)):
        Program::Leads(own, pc, code, [{at}], BitsTest::Shifted(w, pc, {at}, {x}, {y}), {w["offset"]},
            BitsTest::set(w, {x}, {i}))
    {{
        λ us => BitsTest::Shifted::mk(Same::mk(Refl(), Refl(), Refl(), Refl(),
            Refl(), Refl(), Refl(), g.up), Refl(), Refl(), Refl())
    }}

    theorem shift{i}: BitsTest::Pattern(code, reference, group, {i}) {{
        BitsTest::assemble(code, reference, group, {at}, bits, {i}, {x}, {y},
            shifted{i}, answer, Refl(), Refl())
    }}""")
    args = "".join(f"(shift{i}, " for i in range(w["count"])) + "()" + ")" * w["count"]
    clauses.append(f"""    theorem shifts: BitsTest::Cases(code, reference, group, group.count, 0) {{
        {args}
    }}""")
    return "namespace Mask {\n" + "\n\n".join(clauses) + "\n}"
