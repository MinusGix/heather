"""Certify each observed error-name arm and require coverage of the parsed switch."""

from check import literal
from errname_link import group
from errname_path import fragment, operation, transfer
from k1 import require

HEADER = """import self::routes;
import examples::c::errname::case;
import std::data::list::hlist;
import x86::Thread::Decoded;
"""


def decoded(code):
    return f"Fragment::Checked::mk(Refl(), Code::decoded({code}, Refl(), λ _ _ => Refl(), λ _ _ => Refl()))"


def arm(index, row):
    edge = row["branch"]
    text = literal(row["label"].encode("ascii"))
    return f"""    namespace Arm{index} {{
        fn path → Arm {{
            Arm::mk({fragment(row["head"])}, {str(row["moves"]).lower()}, {row["rel"]},
                {fragment(row["literal"])}, {fragment(edge)}, {operation(edge)}, {fragment(row["setup"])})
        }}

        theorem checked: path.Checked(build, {text}) {{
            Arm::Checked::mk(
                {decoded("head(build, path.restore, path.rel)")},
                Refl(), Refl(), Refl(),
                {transfer("path.jump")},
                {decoded("setup(build, path.restore)")})
        }}
    }}"""


def shared(i, measured):
    parts = [f"""namespace C::Object::ErrName::Caller{i} {{
    fn build → Build {{ Build::{measured['build']} }}"""]
    parts.extend(arm(k, a) for k, a in enumerate(measured["arms"]))
    parts.append("}")
    return "\n\n".join(parts)


def case(i, k, a):
    arm_name = f"ErrName::Caller{i}::Arm{k}"
    site = f'Site{a["site"]}'
    key = a["key"] % 2**32
    text = literal(a["label"].encode("ascii"))
    return f"""    fn row{k} → ErrName::Case {{
        ErrName::Case::mk({key}, {text}, {arm_name}::path, {site}::invocation)
    }}

    theorem entry{k}: ErrName::Case::Checked(caller, pair, row{k}) {{
        ErrName::Case::Checked::mk({arm_name}::checked, {site}::returns, Refl())
    }}"""


def tuple_term(terms):
    return "".join(f"({t}, " for t in terms) + "()" + ")" * len(terms)


def linked(item, provider):
    rows = item["paths"]["arms"]
    parts = [f"namespace {group(item, provider)} {{"]
    parts.extend(case(item["caller"], k, a) for k, a in enumerate(rows))
    entries = ", ".join(f"row{k}" for k in range(len(rows)))
    proofs = tuple_term([f"entry{k}" for k in range(len(rows))])
    parts.append(f"""    fn rows → List<ErrName::Case> {{ [{entries}] }}

    theorem covered: ErrName::Cases(caller, pair, rows) {{
        ErrName::Cases::mk(Refl(), {proofs})
    }}
}}""")
    return "\n\n".join(parts)


def proposal(links, providers):
    parts = [HEADER]
    seen = {}
    for item in links:
        if item["version"] == "forward":
            i, path = item["caller"], item["paths"]
            if i in seen:
                require(seen[i] == path, "caller intervals changed with the provider")
            else:
                seen[i] = path
                parts.append(shared(i, path))
            parts.append(linked(item, providers[item["copy"]]))
    require(set(seen) == set(range(len(providers))), "incomplete set of callers")
    return "\n\n".join(parts) + "\n"
