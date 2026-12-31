"""Quote both libuv definitions, the allocator, linked function bytes and load equations."""

from itertools import combinations

from check import literal
from grow_proof import fields, inputs, proposal
from grow_proof import pair as gcc_pair
from resize import tag


def provider(row):
    args = ", ".join(map(str, [row["call"], *row["other"]]))
    return f"""{proposal(row)}

    fn external → Banks::Grow::External {{
        Banks::Grow::External::mk(plan, {args})
    }}

    fn provider → Banks::Grow::Provider {{
        Banks::Grow::Provider::mk(Banks::Grow::Copy::{row["version"]}, {hex(row["target"])},
            {literal(bytes.fromhex(row["provider"]))})
    }}"""


def linked(row):
    return f"""{fields(row)}

{provider(row)}

    theorem resolved: Banks::Grow::Resolved(external, q, provider) {{
        ⟨Refl(), Code::encoded([Feature::cmov], external.clang(), Refl()),
            Refl(), Refl(), Refl(), Refl(), Refl(), Refl(), Refl(), Refl(), Refl(), Refl(), Refl()⟩
    }}"""


def pair(row, data):
    lib, cc = row["library"], row["compiler"]
    a = "Resize::Library::" + tag(data["inputs"][lib]["library"])
    b = "Provider_" + cc + "::Expanded::banks"
    args = f"{a}, {b}, external, route, q, provider"
    return f"""namespace C::Store::Dynamic::Bank::Machine::Grow::Nested::From_{lib}_{row["version"]} {{
{linked(row)}

    theorem checked: Verified({args}) {{
        ⟨certify({a}, {b}, Provider_{cc}::parsed, {a}_proof), wrapper, resolved⟩
    }}

    theorem client: Example::ResizeCall::Linked({args}) {{
        ⟨checked, ⟨Refl(), Refl(), Refl(), Refl(), Refl(), Refl(), Refl(), Refl(), Refl(), Refl()⟩,
            Refl(), Refl(), Refl()⟩
    }}
}}"""


def compare(rows):
    claims = ["namespace C::Store::Dynamic::Bank::Machine::Example::ResizeCall::Comparison {"]
    choices = []
    for row in rows:
        name = row["library"]
        if row["compiler"] == "gcc":
            case, prefix, method = name + "_inline", "Grow::From_" + name, "inlined"
            extra = "[]"
        else:
            case = name + "_" + row["version"]
            prefix, method = "Grow::Nested::From_" + case, "separate"
            extra = f"extra({prefix}::provider)"
        options = f"{prefix}::q, {extra}"
        claims.append(f"""    theorem {case}: Contract({options}) {{
        {method}({prefix}::client, Refl())
    }}""")
        choices.append((case, options))
    for (a, x), (b, y) in combinations(choices, 2):
        claims.append(f"""    theorem {a}_and_{b}: Equivalent({x}, {y}) {{
        ⟨{a}, {b}⟩
    }}""")
    return "\n\n".join(claims) + "\n}"


def proof(folder, data, original, rows):
    parts = ["import examples::c::nested::replace;", *inputs(folder, data, ["gcc", "clang"])]
    parts.extend(gcc_pair(r, data) for r in original)
    parts.extend(pair(r, data) for r in rows)
    parts.append(compare(original + rows))
    return "\n\n".join(parts) + "\n"
