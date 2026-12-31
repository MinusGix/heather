"""Separate the effect of a source edit from the effect of swapping the actual bytes."""

import itertools

from k1 import require
from scalar_link import site
from scalar_pairs import exchange, placed
from scalar_proof import proposal


def name(u):
    return u["functions"][0]["theorem"].removesuffix("::accepted")


def source(i, a, b):
    old, new = name(a), name(b)
    return f"""namespace C::Object::Scalar::Edit{i} {{
    theorem lost: Counterexample({old}::input, {new}::input, 0x80000000, 0) {{
        Counterexample::mk(0x80000000, Refl(), Refl())
    }}

    theorem before(y: u32): {old}::input.evaluate(0x80000000, y) = Some(0x80000000) {{ Refl() }}

    theorem after(y: u32): {new}::input.evaluate(0x80000000, y) = None {{ Refl() }}

    theorem refuted(step: Refines({old}::input, {old}::definition, {new}::input, {new}::definition)): Empty {{
        lost.refutes(step)
    }}
}}"""


def same_object(i, old, new, wrap):
    a, b, c = map(name, (old, new, wrap))
    return f"""namespace C::Object::Scalar::Build{i} {{
    theorem identical: Unit{old["entry"]}::object = Unit{new["entry"]}::object {{ Refl() }}

    theorem selected: {a}::code.bytes() = {c}::code.bytes() {{ Refl() }}

    theorem spelling: {b}::input.body = {c}::input.body {{ Refl() }}

    theorem domain(x, y: u32):
        {b}::definition.evaluate({b}::input.mode, x, y).defined = ! x.eq_bit(0x80000000)
    {{
        by bv_decide
    }}
}}"""


def swap(i, step, a, b, old):
    text = name(old) + "::input"
    return f"""namespace C::Object::Scalar::Swap{i} {{
    theorem checked: Distinction({text}, {step["new"]}::input,
        Route{a}::invocation, Route{b}::invocation, 0x80000000, 0)
    {{
        distinction(Route{a}::linked, Route{b}::linked, Route{a}::placed, Route{b}::placed,
            Refl(), Refl(), Edit{step["index"]}::lost)
    }}

    theorem minimum(c: Context, y: u32, w: View,
        result: Route{b}::invocation.outcome({text}, c, 0x80000000, y, w)
    ): answer(w) = 0x80000000 {{
        result.value(0x80000000, Edit{step["index"]}::before(y))
    }}
}}"""


def statements(units, images):
    """All compiler pairs. The two source directions have different answers."""
    old, edited, wrapped = ([u for u in units if u["group"] == group] for group in ("original", "edited", "wrap"))
    pairs = [*itertools.product(edited, old), *itertools.product(wrapped, old), *itertools.product(old, wrapped)]
    inputs = [(l["functions"][0], r["functions"][0]) for l, r in pairs]
    terms = ["import examples::c::scalar::reuse;", proposal(units, inputs)]
    sites = [s for row in images for s in row["sites"]]
    indices = {name(u): [] for u in units}
    for i, s in enumerate(sites):
        terms.extend([site(i, s), placed(i, s)])
        require(s["transfer"] == "call", "expected a normal call in this client")
        indices[s["theorem"].removesuffix("::accepted")].append(i)
    require(all(indices.values()), "missing call to the selected function")
    for i, group in enumerate(zip(old, edited, wrapped, strict=True)):
        terms.append(same_object(i, *group))
    failed, moved, identical = [], [], []
    for j, (u, v) in enumerate(itertools.product(old, edited)):
        step = dict(old=name(u), new=name(v), index=j, theorem=f"Edit{j}::refuted")
        failed.append(step)
        terms.append(source(j, u, v))
        for a, b in itertools.product(indices[name(u)], indices[name(v)]):
            i = len(identical)
            terms.append(swap(i, step, a, b, u))
            identical.append(dict(before=a, after=b, edit=j, theorem=f"Swap{i}::checked"))
    for j, (u, v) in enumerate(pairs):
        if u["group"] != "original":
            continue
        for a, b in itertools.product(indices[name(u)], indices[name(v)]):
            i = len(moved)
            terms.append(exchange(i, a, b, j, inputs[j][0], sites[b]))
            moved.append(dict(before=a, after=b, change=j, theorem=f"Exchange{i}::keeps"))
    claims = dict(source_refuted=failed, preserved_by_code=identical, preserved_by_source=moved,
                  included=[dict(before=name(u), after=name(v), theorem=f"Change{j}::included")
                            for j, (u, v) in enumerate(pairs)])
    return "\n\n".join(terms) + "\n", claims
