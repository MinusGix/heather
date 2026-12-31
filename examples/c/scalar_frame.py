"""Check scalar responses and one optional x86-64 stack spill in a linked observer."""

import itertools
from copy import deepcopy

from check import literal
from k1 import require
from scalar_proof import IMPORTS, function, part, preamble


def saving(unit, f, i):
    """Propose saving the caller's pre-call stack pointer below its return PC."""
    return f"""{preamble(unit, f, i)}

    fn word(v: View) → Linear {{ Slot::base(v) + bv(16, 64) }}

    theorem caller(v: View): word(v) = v.gpr.rsp + bv(8, 64) {{ by bv_decide }}

    fn effect → Effect {{ Effect::save(word) }}

    theorem run: (own: Rights) → (v: View) → Program(own, v.rip, code) → Called(own, v) →
        effect.granted(own, v) → Eventually(own, Reply(abi, v, input, effect), v)
    {{
        λ own v pg g room => Program::run(own := own, base := v.rip, lines := code, pg, [],
            Reply(abi, v, input, effect), 0, v, Linear::plus_zero(v.rip).symm, λ us =>
                (Rights::writing(Slot::base(v), 8, room),
                    (Rights::reading(Slot::release(v), 8, Slot::read(v, g)),
                        (Slot::lands(v, word(v), g),
                            Reply::by_value(parsed, HasReturned::mk(Slot::saved(v, word(v)),
                                cong_fn(λ a => a + bv(8, 64), Slot::up(v)), Refl(), Refl(), g.up),
                                Refl(), Refl(), (), λ safe => by bv_decide)))))
    }}

    theorem accepted: Body(abi, object, input, definition, features, code, effect) {{
        Body::mk(parsed, present, decoded, run)
    }}
}}"""


def entry(unit):
    return unit["functions"][0]["theorem"].removesuffix("::accepted")


def provider(unit, subject):
    """Transfer the same original C contract, independently of each frame effect."""
    i, name = unit["entry"], entry(unit)
    save = unit["saves"]
    effect = name + "::effect" if save else "Effect::keep"
    body = name + "::accepted" + ("" if save else ".body")
    return f"""namespace C::Object::Scalar::Provider{i} {{
    theorem source: Refines({subject}::input, {subject}::definition, {name}::input, {name}::definition) {{
        Refines::mk({subject}::parsed, {name}::parsed, Refl(), Refl(),
            λ x y => Preserves::mk(λ ok => by bv_decide, λ ok => by bv_decide))
    }}

    theorem body: Body(Target::sysv, Unit{i}::object, {subject}::input, {subject}::definition,
        {name}::features, {name}::code, {effect})
    {{
        {body}.supplies(source)
    }}
}}"""


def observer(n, row, unit, subject):
    site, = row["sites"]
    require(site["pc"] == row["start"] + 13 and site["instruction"].startswith("e8"), "unexpected call site")
    displacement = int.from_bytes(bytes.fromhex(site["instruction"])[1:], "little", signed=True) % 2 ** 64
    name, i = entry(unit), unit["entry"]
    save = unit["saves"]
    effect = name + "::effect" if save else "Effect::keep"
    good = name + "::caller" if save else "()"
    row.update(theorem=f"Observe{n}::runs", saves=save, features=name + "::features")
    return f"""namespace C::Object::Scalar::Observe{n} {{
    fn where_ → Probe::Location {{
        Probe::Location::mk({row["start"]}, {site["dest"]}, {displacement},
            {literal(bytes.fromhex(row["observer"]))}, {literal(bytes.fromhex(site["body"]))})
    }}

    theorem linked: Probe::Linked(where_, {subject}::input, Unit{i}::object, {subject}::definition,
        {name}::features, {name}::code, {effect})
    {{
        Probe::Linked::mk(Provider{i}::body, {good},
            Code::encoded([], Probe::code(where_.displacement), Refl()), Refl(), Refl(), Refl())
    }}

    theorem placed: Probe::Placed(where_) {{
        Probe::Placed::mk(Refl(), Refl(), le_of_leb(Refl()))
    }}

    theorem runs: Probe::Runs(where_, {name}::features, {subject}::input, {str(save).lower()}) {{
        Probe::measured(linked, placed)
    }}
}}"""


def proof(units, images):
    parts = ["import examples::c::scalar::probe::compare;", IMPORTS]
    parts.extend(part(u, saving if u["saves"] else function) for u in units)
    subject = entry(units[0])
    by_name = {u["entry"]: u for u in units}
    parts.extend(provider(u, subject) for u in units)
    parts.extend(observer(n, row, by_name[row["unit"]], subject) for n, row in enumerate(images))
    plain, saves = ([i for i, r in enumerate(images) if r["saves"] == k] for k in (False, True))
    pairs = []
    for n, (i, j) in enumerate(itertools.product(plain, saves)):
        parts.append(f"""namespace C::Object::Scalar::Pair{n} {{
    theorem differs: Probe::Difference(Observe{i}::where_, Observe{j}::where_,
        {images[i]["features"]}, {images[j]["features"]}, {subject}::input, {subject}::definition)
    {{
        Probe::compare({subject}::total, Observe{i}::runs, Observe{j}::runs)
    }}
}}""")
        pairs.append(dict(plain=i, spill=j, theorem=f"Pair{n}::differs"))
    require(pairs, "need both effects")
    return "\n\n".join(parts) + "\n", pairs


def controls(out, units, images):
    """Keep the callee proof valid. Break the claimed connection at the observation."""
    from field_checks import refuses

    u, other = (unit for unit in units if unit["saves"])
    row = next(r for r in images if r["unit"] == u["entry"])
    parts = ["import examples::c::scalar::probe::compare;", IMPORTS, part(u, saving)]
    subject = entry(u)
    parts.append(provider(u, subject))
    trials = {}
    moved = deepcopy(row)
    moved["sites"][0]["dest"] += 1
    trials["moved"] = moved
    changed = deepcopy(row)
    changed["sites"][0]["body"] = "".join(other["functions"][0]["machine"]["lines"])
    require(changed["sites"][0]["body"] != row["sites"][0]["body"], "expected two distinct CompCert bodies")
    trials["other_body"] = changed
    # A load from the return slot would read the inner continuation.
    old = "488b5424f0"
    require(row["observer"].count(old) == 1, "expected the observer's load")
    trials["other_word"] = dict(row, observer=row["observer"].replace(old, "488b5424f8"))
    for index, (name, r) in enumerate(trials.items()):
        text = observer(index, r, u, subject).split("    theorem placed:", 1)[0]
        parts.append(text.replace("theorem linked:", f"theorem {name}:") + "}\n")
    refuses(out / "controls.hthr", "\n\n".join(parts), tuple(trials))
    return list(trials)
