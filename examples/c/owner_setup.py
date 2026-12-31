"""Specialize the registration, notification and lock proofs to one pair of links."""

import lift_code
from owner_delivery import delivery
from owner_linked import SITE, comparison, imports, prefix
from owner_linux import linux
from owner_stores import stores


def assembly(p, version):
    rows = p["programs"][version]
    side = "Before" if version == "original" else "After"
    name = p["name"]
    layout = f"Source::Owner::Measured::{name}::layout"
    row = rows["async_init"]
    sysv = row["abi"] == "sysv"
    parts = [prefix(name, rows["pool"], version), delivery(name, rows["loop"], side),
             stores(name, row, p["layout"], side)]
    if sysv:
        parts.append(linux(name, row, p["layout"], side))
        block = "Start::block"
        platform = "Platform::linux(Start::watch, rules)"
        path = "Platform::Checked::linux(Start::watch, rules, Start::proven)"
    else:
        block = "Block::mk(Async::body, Async::part, Async::init)"
        platform = "Platform::windows"
        path = "Platform::Checked::windows(Windows::mk(Refl(), Refl(), λ _ => Refl()))"
    takes = "(rules: Linux::Policy)" if sysv else ""
    uses = "(rules)" if sysv else ""
    parts.append(f"""
namespace C::Object::Work::Observed::{name}::{side} {{
    fn chain{takes} → Chain {{ Chain::mk(Parent::sender, {block}, {platform}, instance) }}

    theorem assembly{takes}: Assembly(chain{uses}, {SITE}, {layout}) {{
        Assembly::mk(Parent::delivery,
            Verified::mk(Async::inside, Refl(), Refl(), Async::geometry, Async::writes),
            {path}, Refl(), Refl(), Refl(), Refl())
    }}
}}
""")
    return "\n".join(parts)


def link(p):
    name = p["name"]
    source = f"Source::Owner::Measured::{name}"
    sysv = p["programs"]["original"]["async_init"]["abi"] == "sysv"
    args = "(first, second: Linux::Policy)" if sysv else ""
    a, b = ("(first)", "(second)") if sysv else ("", "")
    return f"""
namespace C::Object::Work::Observed::{name} {{
    theorem study{args}: Comparison({source}::source, {SITE}, {source}::measured,
        {source}::layout, Before::chain{a}, After::chain{b})
    {{
        Comparison::mk(Before::assembly{a}, After::assembly{b}, versions)
    }}
}}
"""


def headers(pairs):
    rows = [r[key] for p in pairs for r in p["programs"].values() for key in ("async_init", "loop")]
    text = imports(pairs)
    body = text.index("namespace ")
    heads = (text[:body] + lift_code.imports(rows) + """import examples::c::owner::handoff;
import examples::c::tactic::effects;
import x86::Thread::Act;
import x86::Thread::Calls;
import x86::Thread::Compare;
import x86::Thread::Rules;
""").splitlines()
    return "\n".join(dict.fromkeys(h for h in heads if h.startswith("import "))) + "\n\n" + text[body:]


def proposal(pairs):
    parts = [headers(pairs)]
    for p in pairs:
        parts.extend(assembly(p, k) for k in ("original", "changed"))
        parts.extend((comparison(p), link(p)))
    return "\n".join(parts)
