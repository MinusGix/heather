#!/usr/bin/env python3
"""Bind both pointer slots in uv_queue_work to the worker and completion in the same link."""

from field_checks import refuses
import finish_links
import job_assembly as asm
from k1 import require
from pool_links import PoolFunction, report
import post_inputs
import post_source


def sites(rows):
    out = finish_links.sites(rows)
    for side, row in rows.items():
        worker, done = asm.handlers(row)
        more = report(dict(worker=worker, done=done))
        site = out[side]
        for field, item in more.items():
            require(all(item[k] == site[k] for k in ("object", "image", "mapping")), "different image")
            require(site["publish"][field if field == "done" else "work"] == item["entry"],
                    f"slot does not point to {field}")
        site["handlers"] = more
    return out


def controls(folder, name, build, rows):
    """Keep valid function proofs. Try a different link, section origin or slot."""
    parts = [asm.EXTRA, "import self::linked;\n"]
    tests = {}
    for side in rows:
        other = "After" if side == "Before" else "Before"
        parts.append(f"namespace C::Object::Job::Observed::{name}::{side} {{")
        public = f"Submit::Observed::{name}::{side}"
        for code, which, slot, ref, diff in [
            ("Submit::Working", "work", "worker", "slot", "completion"),
            ("Notify::Finishing", "done", "completion", "callback", "worker"),
        ]:
            current = f"{code}::{name}::{side}::body"
            foreign = f"{code}::{name}::{other}::body"
            key = f"wrong_{side}_{which}_"
            for edit, change, message in [
                ("foreign", f"{foreign} with {{ r = {current}.r }}", "symbols are from different objects"),
                ("moved", f"{current} with {{ r = {current}.r with {{ text = {current}.r.text + bv(1, 64) }} }}",
                 "inconsistent placement of this section"),
            ]:
                bad = key + edit
                parts.append(f"""
    fn edit_{bad} → Reloc::Body {{ {change} }}
    theorem {bad}: Reloc::SameSection({public}::body, edit_{bad}) {{ by c_same_section }}""")
                tests[bad] = message
            bad = key + "slot"
            parts.append(f"""
    theorem {bad}: {public}::pool.handlers.{slot} = {public}::pool.handlers.{diff} {{
        rw(links.{ref}); Refl()
    }}""")
            tests[bad] = "Refl()"
        parts.append("}")
    errors = refuses(folder / "negative.hthr", "\n".join(parts) + "\n", list(tests))
    for (key, message), actual in zip(tests.items(), errors, strict=True):
        require(message in actual, f"unexpected rejection at {key} {actual}")
    print("  rejected", len(tests), "changes of object, placement and callback slot", flush=True)
    return list(tests)


def path_roots(name, rows):
    return [f"C::Object::{space}::{name}::{side}::steps"
            for space in ("Submit::Working", "Notify::Finishing") for side in rows]


job = PoolFunction("uv_queue_work", "post", post_inputs.collect, post_source.propose,
                   asm, controls, binding="external", sites=sites, path_roots=path_roots)


if __name__ == "__main__":
    job.main(__doc__)
