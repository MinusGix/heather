"""Package the worker source with both placed handlers and the public entry."""

import job_assembly
from job_assembly import object_module


def machine(name, build, rows):
    parts = ["import examples::c::job::bound;\n", job_assembly.machine(name, build, rows)]
    x = f"Source::Worker::Observed::{build}"
    for side in rows:
        submit = f"Submit::Observed::{name}::{side}"
        work = f"Submit::Working::{name}::{side}"
        done = f"Notify::Finishing::{name}::{side}"
        parts.append(f"""
namespace C::Object::Job::Observed::{name}::{side} {{
    fn connected → Bound({submit}::pool, {submit}::leave, {submit}::cond, {work}::body, {done}::body) {{
        Bound::mk(checked, PoolWorker::mk({x}::input, {x}::api, Refl(), {x}::verified))
    }}

    theorem schedules: Source::Worker::Monitor::Schedules({x}::input.load({x}::win)) {{
        connected.schedules
    }}

    theorem exact_post: {x}::input.shared.post = {submit}::pool.inner.post {{
        connected.pool.exact_post
    }}
}}
""")
    return "\n".join(parts)
