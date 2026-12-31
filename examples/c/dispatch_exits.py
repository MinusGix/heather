"""Certify all encoded instruction chunks and shared return destinations."""

from k1 import require


def option(word):
    return "None" if word is None else f"Some({word})"


def decoding(body, size=12):
    clauses = []
    chunks, mode = [], None
    for step in body["lines"]:
        direct = step["op"] == "nop" and "cs " in step["text"]
        if direct != mode or len(chunks[-1]) >= size:
            chunks.append([])
            mode = direct
        chunks[-1].append(step)
    features = "[Feature::cmov]" if any(l["op"].startswith("cmov") for l in body["lines"]) else "[]"
    clauses.append(f"    fn features → List<Feature> {{ {features} }}")
    following, proof = "[]", "()"
    for n, chunk in reversed(list(enumerate(chunks))):
        part = f"group{n}"
        names = ", ".join("pc" + str(step["offset"]) for step in chunk)
        cert = f"Code::encoded(features, {part}, Refl())"
        if "cs " in chunk[0]["text"]:
            cert = f"""Code::right_with(features, {part},
            Code::decoded({part}, Refl(), λ _ _ => Refl(), λ _ _ => Refl()))"""
        clauses.append(f"""    fn {part} → Code {{ [{names}] }}

    theorem dec{n}: Code::RightWith(features, {part}) {{
        {cert}
    }}""")
        proof = f"join(features, {part}, {following}, dec{n},\n            {proof})"
        following = f"({part} ++ {following})"
    clauses.append(f"""    theorem decoded: Code::RightWith(features, code) {{
        {proof}
    }}""")
    return "\n\n".join(clauses)


def exits(image):
    ends, proofs = {}, []
    for w in image["windows"]:
        for pc, value in w.get("exits", []):
            require(ends.setdefault(pc, value) == value, "inconsistent shared return")
    for pc, value in sorted(ends.items()):
        term = option(value)
        proofs.append(f"""    theorem exit{pc}: Exit(code, {pc}, {term}) {{
        Exit::mk(λ own base pg => Program::lands(own := own, base := base, lines := code, pg, {pc}, ()),
            λ own base w pg g here => Program::run(own := own, base := base, lines := code, pg, [],
                Returns(w, output({term}, w)), {pc}, w, here, λ us =>
                (Rights::reading(w.gpr.rsp, 8, g.readable), (g.lands, Returns::mk(Frame::Returned::mk(
                    HasReturned::mk(Refl(), Refl(), Refl(), Refl(), g.up), Refl(), Refl(), ⟨Refl(), Refl()⟩),
                    Refl())))))
    }}""")
    return "\n\n".join(proofs)
