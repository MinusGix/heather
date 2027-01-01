#!/usr/bin/env python3
"""Check the entire worker loop and both locks in the units that submit work."""

from field_checks import refuses
from k1 import require
import pool_source
import post_source
import queue_proof
from read import sha256, source_text
import threadpool_edits as edits
import threadpool_objects as objects
import threadpool_inputs as inputs

NS = "namespace C::Source::Worker::Observed {"
METHODS = "init head next add split move insert_head remove".split()


def judgment(name, text):
    arg = "Expanded::edit_" + name
    result = "true" if name in edits.ACCEPTED else "false"
    s = f"""
        {source_text("edit_" + name, text)}
        fn body_{name} → Code {{ Links::checked(read({arg})) }}
        theorem parsed_{name}: read({arg}) = Some(body_{name}) {{
            Links::checked_eq(read({arg}), Refl())
        }}
        theorem result_{name}: Monitor::passes(body_{name}) = {result} {{ Refl() }}
"""
    if name in edits.WITNESSES:
        s += f"""
        theorem edited_{name}: read({arg}) = Some(Monitor::edit_{name}) {{ Refl() }}
        theorem violates_{name}: Monitor::Bad(read({arg})) {{
            Monitor::wrong_{name}({arg}, edited_{name})
        }}
"""
    if name in edits.ACCEPTED:
        s += f"""
        theorem allow_{name}: Monitor::Accepted(read({arg})) {{
            Monitor::certified({arg}, body_{name}, parsed_{name}, result_{name})
        }}
"""
    if name == "renamed":
        s += f"    theorem alpha: read({arg}) = Some(worker) {{ Refl() }}\n"
    return s


def definitions(key, item, *, include_edits=True):
    texts = "\n".join(source_text(k, item["parts"][k]) for k in [*METHODS, *inputs.INPUT])
    methods = ", ".join("Expanded::" + k for k in METHODS)
    args = ", ".join("Expanded::" + k for k in inputs.INPUT)
    variants = edits.changes(item["parts"]["thread"]) if include_edits else {}
    paths = "".join(judgment(k, text) for k, text in variants.items())
    values = [item["report"]["layout"][k] for k in inputs.EXTRA]
    return f"""
    namespace {key} {{
        {texts}

        fn win → Bool {{ Submit::Observed::{key}::win }}
        fn methods → Methods {{ Methods::mk({methods}) }}
        fn input → Input {{
            Input::mk(Posting::Observed::{key}::source, methods, {args}, {values})
        }}

        fn api → Links::Queue::Routines {{ Links::checked(input.routines()) }}

        theorem helpers: Links::Queue::Verified(api) {{
{queue_proof.verification("Links::Queue::")}
        }}

        theorem globals: input.configuration(win) = Some(()) {{ Refl() }}
        theorem queue: input.routines() = Some(api) {{ Links::checked_eq(input.routines(), Refl()) }}
        theorem body: read(input.thread) = Some(worker) {{ Refl() }}

        theorem verified: Verified(input, win, api) {{
            Verified::mk(input.loaded(win, api, globals, queue, body), helpers)
        }}

        theorem safe: ordered(input.load(win)) {{ verified.ordered }}
{paths}
    }}
"""


def propose(items, *, include_edits=True):
    variants = ("import examples::c::threadpool::broken;\nimport examples::c::threadpool::judge;\n"
                if include_edits else "")
    return ("import examples::c::threadpool::checked;\n" + variants
            + post_source.propose(items) + NS + "\n"
            + "\n".join(definitions(key, item, include_edits=include_edits) for key, item in items.items()) + "}\n")


def controls(out, key, item):
    parts = ["import self::thread;\nimport examples::c::threadpool::checked;\n"
             "import examples::c::threadpool::judge;\n"
             "import std::core::option;\nimport std::core::bool;\nimport std::core::logic;\n"
             "import std::data::list::list;", NS, f"    namespace {key} {{"]
    tests = {}
    src = item["parts"]

    def reject(label, expr):
        name = "reject_" + label
        require(name not in tests, f"duplicate rejection at {name}")
        tests[name] = "`Refl()` proves an equality"
        parts.append(f"    theorem {name}: {expr} {{ Refl() }}")

    def source(label, text):
        ident = "change_" + label
        parts.append(source_text(ident, text))
        return "Expanded::" + ident

    # Require all reorders to parse first. A reader failure is never
    # credited as discovering a bad lock order. Conversely, the check
    # must allow edits that preserve this particular property.
    seen = objects.compile_edits(out / key / "edits", item)
    item["report"]["objects"] = seen
    for name, text in edits.changes(src["thread"]).items():
        require(seen[name]["source"] == sha256(text), "wrong compiled edit")
        if name not in edits.ACCEPTED:
            reject(name, f"Monitor::passes(body_{name}) = true")
        if name != "renamed":
            reject("ast_" + name, f"read(Expanded::edit_{name}) = Some(worker)")
    for name, old, new in [
        ("title", b'"libuv-worker"', b'"libuv- worker"'),
        ("shadow", b"void* arg", b"void* mutex"),
        ("duplicate", b"struct uv__queue* q;", b"struct uv__queue* w;"),
        ("end", b"break;", b"break"),
        ("sub", b"idle_threads -= 1;", b"idle_threads - = 1;"),
        ("decrement", b"slow_io_work_running--;", b"slow_io_work_running- -;"),
        ("object", b"w->work(w);", b"w->work(q);"),
        ("owner", b"&w->loop->wq_async", b"&w->loop->wq"),
        ("group", b"uv__queue_empty(&wq) ||", b"uv__queue_empty(&wq) &&"),
        ("guard", b"== &exit_message", b"== &run_slow_work_message"),
        ("step", b"for (;;)", b"for (;is_slow_work;)"),
    ]:
        arg = source(name, edits.replace(src["thread"], old, new))
        reject(name, f"read({arg}) = Some(worker)")
    for field, old, new in [
        ("counters", b"static unsigned int nthreads;", b"static int nthreads;"),
        ("sentinel", b" exit_message;", b" exit_message[2];"),
        ("threshold", b" + 1", b" + 2"),
    ]:
        arg = source(field, edits.replace(src[field], old, new))
        reject(field, f"(input with {{ {field} = {arg} }}).configuration(win) = Some(())")
    for k in inputs.EXTRA:
        values = [item["report"]["layout"][n] + (k == n) for n in inputs.EXTRA]
        reject("layout_" + k, f"(input with {{ values = {values} }}).configuration(win) = Some(())")
    errors = refuses(out / ("negative_" + key + ".hthr"), "\n".join(parts) + "\n    }\n}\n", list(tests))
    for name, msg in zip(tests, errors, strict=True):
        require(tests[name] in msg, f"unexpected check at {name}: {msg}")
    print(key, "compiled", len(seen) - 1, "edits and rejected", len(tests), "claims", flush=True)
    return list(tests)


if __name__ == "__main__":
    pool_source.main(__doc__, "thread", inputs.collect, propose, controls)
