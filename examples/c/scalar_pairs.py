"""Instantiate both calls of a source replacement at their measured addresses."""

import itertools
import json

from k1 import require
from read import sha256


def placed(i, site):
    scope = site["theorem"].removesuffix("::accepted")
    unit = scope.split("::")[0]
    kind = "call" if site["instruction"].startswith("e8") else "tail"
    site["transfer"] = kind
    run = "reaches" if kind == "call" else "Scalar::returns"
    site["runs"] = f"C::Object::Scalar::Route{i}::returns"
    return f"""namespace C::Object::Scalar::Route{i} {{
    fn invocation → Invocation {{ Invocation::mk({unit}::abi, {scope}::features, site, Transfer::{kind}) }}

    theorem placed: Placed(site) {{
        Placed::mk(Refl(), Refl(), le_of_leb(Refl()), le_of_leb(Refl()))
    }}

    theorem returns: invocation.Runs({scope}::input) {{ {run}(linked, placed) }}
}}"""


def exchange(i, a, b, j, original, after):
    name = original["theorem"].removesuffix("::accepted")
    example = (f"Partial::example({name}::partial)" if "witnesses" in original else
               f"Total::example({name}::total)")
    run = "reaches" if after["transfer"] == "call" else "Scalar::returns"
    return f"""namespace C::Object::Scalar::Exchange{i} {{
    theorem keeps: Replacement({name}::input, Route{a}::invocation, Route{b}::invocation) {{
        replace(Route{a}::invocation, Route{b}::invocation, Refl(), {example}, Route{a}::returns,
            {run}(Route{b}::linked.replace(Change{j}::included), Route{b}::placed))
    }}
}}"""


def restricted(i, a, b, j, old, new):
    x, y = (name.removesuffix("::accepted") for name in (old, new))
    return f"""namespace C::Object::Scalar::Exchange{i} {{
    theorem keeps: Restricted({x}::input, {y}::input, Gate::input,
        Route{a}::invocation, Route{b}::invocation)
    {{
        restrict(Change{j}::included, Route{a}::invocation, Route{b}::invocation, Refl(),
            Route{a}::returns, Route{b}::returns)
    }}
}}"""


def compare(folder, receipt, sites):
    """A proof for each direction and each pair of matching direct calls."""
    data = (folder / "receipt.json").read_bytes()
    require(sha256(data) == receipt, "scalar receipt changed before the linked comparison")
    record = json.loads(data)
    definitions = {f["theorem"]: f for u in record["units"] for f in u["functions"]}
    indices = {theorem: [] for theorem in definitions}
    terms = []
    for i, s in enumerate(sites):
        indices[s["theorem"]].append(i)
        terms.append(placed(i, s))
    require(all(indices.values()), "include at least one image of each unit for the linked comparison")
    pairs = []
    for j, row in enumerate(record["replacements"]):
        require(row["theorem"] == f"C::Object::Scalar::Change{j}::supplies", "different replacement theorem")
        old, new = row["before"], row["after"]
        for a, b in itertools.product(indices[old], indices[new]):
            i = len(pairs)
            if "condition" in record:
                terms.append(restricted(i, a, b, j, old, new))
            else:
                terms.append(exchange(i, a, b, j, definitions[old], sites[b]))
            pairs.append(dict(before=sites[a]["linked"], after=sites[b]["linked"], change=row["theorem"],
                              theorem=f"C::Object::Scalar::Exchange{i}::keeps"))
    return terms, pairs, record.get("condition")
