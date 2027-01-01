"""One linked source certificate per uv_queue_work implementation and proposed store order."""

import finish_assembly as assembly
from finish_assembly import object_module
from k1 import require
import post_source
import submit_edits as edits


def propose(items):
    item, = items.values()
    result = [edits.IMPORTS, post_source.propose(items), edits.NAMESPACE]
    for name, text in edits.changes(item["parts"]["enqueue"]).items():
        result.append(edits.trial(name, text, "same"))
        result.append("        theorem checked: Edit(Expanded::enqueue, code) { Edit::mk(parsed, same) }\n    }\n")
    return "".join(result) + "}\n"


def spec(build, name):
    if name == "original":
        base = "Source::Submit::Observed::" + build
        proof = f"Source::Submit::Edit::mk({base}::inner, λ e => Store::Writes::Equivalent::same(_))"
        return base + "::source.enqueue", "Source::Submit::publish", proof
    base = "Source::Submit::Edits::" + name
    return base + "::Expanded::enqueue", base + "::code", base + "::checked"


def machine(name, build, rows):
    chunks = ["import examples::c::tactic::stores;\nimport examples::c::post::revision;\n",
              assembly.machine(name, build, rows)]
    for label in rows:
        text, code, proof = spec(build, label)
        chunks.append(f"""
namespace C::Object::Submit::Observed::{name}::{label} {{
    theorem certificate: Revision(pool, leave, cond, {text}, {code}) {{
        Revision::mk(decision, exit, {proof})
    }}
}}
""")
    return "\n".join(chunks)


def received(order):
    """Give the caller the actual sequence of scalar stores or the packed read order."""
    if order["order"]:
        return list(order["order"])
    require(order["method"] in ("before", "after"), "unexpected publication pattern")
    return ["packed", "read_" + order["method"]]
