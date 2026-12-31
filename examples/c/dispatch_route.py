"""Prove the bypass and tail-call paths of the second linked function."""

from dispatch_paths import program
from dispatch_exits import decoding
from k1 import require


def route(image):
    body = image["caller"]
    steps = {s["offset"]: s for s in body["lines"]}
    relative = image["main"]["pc"] - body["pc"]
    require(relative < 0, "expected a backward jump to the first function")

    def path(at, depth=0):
        require(depth <= len(steps), "unexpected cycle in caller")
        if at == relative:
            return """(lands, Inr(Forward::mk(
                Same::mk(Refl(), Refl(), Refl(), Refl(), Refl(), Refl(), Refl(), g.up), Refl(), Refl(),
                λ y => by bv_decide)))"""
        line = steps[at]
        if line["op"] == "ret":
            return """(Rights::reading(v.gpr.rsp, 8, g.readable), (g.lands, Inl(Intercept::mk(
                Frame::Returned::mk(HasReturned::mk(Refl(), Refl(), Refl(), Refl(), g.up),
                    Refl(), Refl(), ⟨Refl(), Refl()⟩), λ y => by bv_decide))))"""
        if line["op"] == "jmp":
            return path(line["target"], depth + 1)
        after = path(at + len(bytes.fromhex(line["data"])), depth + 1)
        if line["op"].startswith("j"):
            return f"(λ yes{at} => {path(line['target'], depth + 1)},\n            λ no{at} => {after})"
        return after

    return f"""namespace Write {{
{program(body)}

{decoding(body)}

    fn distance → ℕ {{ {relative % 2 ** 64} }}

    theorem forwards: Route(code, Source::Dispatch::Cases::caller, distance) {{
        λ own v pg g lands => Program::run(own := own, base := v.rip, lines := code, pg, [distance],
            PathTo(Source::Dispatch::Cases::caller, distance, v), 0, v, Linear::plus_zero(v.rip).symm, λ us =>
            {path(0)})
    }}
}}"""
