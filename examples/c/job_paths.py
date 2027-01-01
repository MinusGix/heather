#!/usr/bin/env python3
"""Check the source worker against the same submission and handler inputs on both sides of each link."""

from functools import partial

from field_checks import refuses
import job_links
import job_paths_assembly
from k1 import require
from pool_links import PoolFunction
import threadpool_inputs
import threadpool_source


def controls(folder, name, build, rows):
    # The worker does not read the text of post. A worker proof alone
    # cannot bind it to those exact bytes. Try a different helper.
    src = f"Source::Worker::Observed::{build}"
    parts = [f"""import self::linked;
import self::post;
import examples::c::job::bound;
import std::core::option;
import std::core::bool;
import std::data::list::list;

namespace C::Object::Job::Observed::{name} {{
    fn x → Source::Worker::Input {{ {src}::input }}
    fn changed → Source::Worker::Input {{
        x.replace_post(x.shared.post ++ b" ")
    }}
    theorem worker_unchanged: Source::Worker::Verified(changed, {src}::win, {src}::api) {{
        {src}::verified.other_post(x.shared.post ++ b" ")
    }}
"""]
    tests = []
    for side in rows:
        target = f"Submit::Observed::{name}::{side}::pool"
        for key, expression in [
            ("post", f"changed.shared = {target}.inner"),
            ("abi", f"{src}::win = Bool::not({target}.entry.prefix.win())"),
            ("queue", f"x.shared.tail = {target}.inner.empty"),
        ]:
            label = f"different_{key}_{side}"
            tests.append(label)
            parts.append(f"    theorem {label}: {expression} {{ Refl() }}")
    parts.append("}")
    errors = refuses(folder / "negative.hthr", "\n".join(parts) + "\n", tests)
    require(all("Refl()" in msg for msg in errors), errors)
    print("  rejected", len(tests), "wrong post, ABI and queue claims", flush=True)
    return tests


def roots(name, rows):
    return [*job_links.path_roots(name, rows), "C::Object::Job::Bound::schedules",
            "C::Object::Job::PoolWorker::exact_post", "C::Object::Job::Bound::select", "C::Object::Job::Selection::launch",
            "C::Source::Worker::Heap::Access::enclosing", "C::Source::Links::Queue::Selected::unique"]


paths = PoolFunction("uv_queue_work", "post", threadpool_inputs.collect,
                     partial(threadpool_source.propose, include_edits=False),
                     job_paths_assembly, controls, binding="external", sites=job_links.sites, path_roots=roots)


if __name__ == "__main__":
    paths.main(__doc__)
