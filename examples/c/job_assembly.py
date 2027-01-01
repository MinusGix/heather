"""One object, address table and source input for public submission and both local handlers."""

from pathlib import Path

import finish_assembly as submit
import lift_code
import notify_assembly as done
from pool_links import function
import worker_assembly as work


def handlers(row):
    return function(row, "uv__queue_work", "local"), function(row, "uv__queue_done", "local")


def object_module(name, rows):
    units = {side: [row, *handlers(row)] for side, row in rows.items()}
    parts = [lift_code.imports([r for group in units.values() for r in group])]
    for side, group in units.items():
        label = "Submission" + name + side
        parts.append(lift_code.unit(label, Path(group[0]["file"]).read_bytes(), group, expose_bytes=True))
    return "\n".join(parts) + "\n"


EXTRA = """import examples::c::job::bundle;
import examples::c::tactic::jump;
import examples::c::tactic::notify;
import examples::c::tactic::completion;
"""


def machine(name, build, rows):
    parts = [EXTRA, submit.machine(name, build, rows)]
    src = f"Source::Submit::Observed::{build}"
    for side, row in rows.items():
        label = "Submission" + name + side
        worker, notify = handlers(row)
        root = f"Submit::Observed::{name}::{side}"
        w = f"Submit::Working::{name}::{side}"
        d = f"Notify::Finishing::{name}::{side}"
        parts.append(work.definition(worker, label, "C::Object::" + w, src + "::source", src + "::parsed"))
        parts.append(done.definition(notify, label, "C::Object::" + d, src + "::source.completion()",
                                     src + "::parsed.completion"))
        parts.append(f"""
namespace C::Object::Job::Observed::{name}::{side} {{
    theorem links: Handlers({root}::pool, {w}::body, {d}::body) {{
        Handlers::mk({w}::verified, {d}::verified, by c_same_section, by c_same_section, Refl(), Refl())
    }}

    theorem checked: Checked({root}::pool, {root}::leave, {root}::cond, {w}::body, {d}::body) {{
        Checked::mk({root}::decision, {root}::exit, links)
    }}
}}
""")
    return "\n".join(parts)
