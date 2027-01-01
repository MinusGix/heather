#!/usr/bin/env python3
"""Check the post interaction in the same translation units as uv_queue_work."""

from field_checks import refuses
from k1 import require
import pool_source
import post_inputs as inputs
from read import source_text
import submit_source

NS = "namespace C::Source::Posting::Observed {"


def definitions(name, item):
    chunks = item["parts"]
    texts = "\n".join(source_text(k, chunks[k]) for k in inputs.INPUT)
    args = ", ".join("Expanded::" + k for k in inputs.INPUT)
    values = [item["report"]["layout"][k] for k in inputs.EXTRA]
    src = "Submit::Observed::" + name
    return f"""
    namespace {name} {{
        {texts}

        fn source → Input {{ Input::mk({args}, {values}) }}
        fn helpers → Helpers {{ Links::checked(source.routines()) }}

        theorem parsed: Verified(source, helpers) {{
            Verified::mk(Refl(), λ w env m h => by c_links_post(h),
                λ w env m h => by c_links_test(h, [0]), λ w env m h => by c_links_test(h, [0]))
        }}

        theorem published(
            g: Globals, syms: Submit::Symbols, t: Submit::Task,
            once: Submit::Service, h: Submit::History({src}::source, {src}::win, syms, t),
            reply: h.reply(once), w: Before(h.current), s: State, xs: Links::Queue::Nodes, n: u32,
            lock: Held({src}::win, t, h.post().heap, s.heap),
            local: Private({src}::win, t, s.world),
            room: Access(g, t.node({src}::win), s, xs, n),
        ): Published(source, helpers, g, {src}::win, t, syms, h.post(), w.world, s, xs, n) {{
            parsed.publish(h.run(service := once, reply), w, lock, local, room)
        }}
    }}
"""


def propose(items):
    return ("import examples::c::post::handlers;\n" + submit_source.propose(items) + NS + "\n"
            + "\n".join(definitions(k, item) for k, item in items.items()) + "}\n")


def controls(out, key, item):
    parts = ["import self::post;\nimport examples::c::post::handlers;\nimport std::core::option;\n"
             "import std::data::list::list;", NS, f"    namespace {key} {{"]
    tests = {}
    src = item["parts"]

    def claim(name, expr, proof="Refl()", reason="`Refl()` proves an equality"):
        ident = "wrong_" + name
        require(ident not in tests, f"duplicate check {ident}")
        tests[ident] = reason
        parts.append(f"    theorem {ident}: {expr} {{ {proof} }}")

    def change(name, field, old, new):
        text = src[field].replace(old, new, 1)
        require(text != src[field], f"missing edit at {name}")
        ident = "edited_" + name
        parts.append(source_text(ident, text))
        label = {"globals": "global", "heads": "queues", "insert_tail": "tail"}.get(field, field)
        if label == "post":
            claim(name, f"Control::whole(definition, Expanded::{ident}) = Some(body)")
        elif label in ("empty", "tail"):
            fn = "with_" + name
            parts.append(f"    fn {fn} → Helpers {{ Links::checked("
                         f"(source with {{ {label} = Expanded::{ident} }}).routines()) }}")
            if label == "empty":
                claim(name, f"Links::Queue::tests(Links::Queue::not_empty, {fn}.empty, false)",
                      "λ w env m h => by c_links_test(h, [0])", "could not establish this pointer comparison")
            else:
                claim(name, f"Links::Queue::on(Links::Queue::insert(false), {fn}.insert, [0, 1], Links::Queue::at_tail)",
                      "λ w env m h => by c_links_post(h)", "could not establish final pointer fields")
        else:
            claim(name, f"(source with {{ {label} = Expanded::{ident} }}).read() = Some(Program::mk(helpers, body))")

    for name, old, new in [
        ("shadow", b"enum uv__work_kind kind", b"enum uv__work_kind mutex"),
        ("unlock_first", b"uv_mutex_lock", b"uv_mutex_unlock"),
        ("missing_lock", b"uv_mutex_lock(&mutex);", b""),
        ("comparison", b"==", b"!="),
        ("constant", b"UV__WORK_SLOW_IO", b"UV__WORK_CPU"),
        ("pending", b"&slow_io_pending_wq", b"&wq"),
        ("occupied", b"!uv__queue_empty", b"uv__queue_empty"),
        ("early", b"return;", b""),
        ("marker", b"q = &run_slow_work_message", b"q = &wq"),
        ("target", b"(&wq, q)", b"(&slow_io_pending_wq, q)"),
        ("repeat", b"(&wq, q);", b"(&wq, q); uv__queue_insert_tail(&wq, q);"),
        ("load", b"idle_threads", b"nthreads"),
        ("condition", b"> 0", b">= 0"),
        ("guard", b"if (idle_threads > 0)", b""),
        ("signal", b"uv_cond_signal(&cond);", b""),
        ("argument", b"&cond", b"&mutex"),
        ("release", src["post"], src["post"].rsplit(b"uv_mutex_unlock", 1)[0] + b"}"),
        ("trailing", src["post"], src["post"] + b";"),
    ]:
        change(name, "post", old, new)

    for name, field, old, new in [
        ("signed", "globals", b"unsigned int", b"int"),
        ("volatile", "globals", b"unsigned int", b"volatile unsigned int"),
        ("pointer", "heads", b" wq;", b"* wq;"),
        ("duplicate", "node", b" prev;", b" next;"),
        ("test", "empty", b"q->next", b"q"),
        ("next", "insert_tail", b"q->next = h;", b"q->next = q;"),
        ("previous", "insert_tail", b"q->prev = h->prev;", b"q->prev = h;"),
        ("overwrite", "insert_tail", b"h->prev = q;", b"h->next = q;"),
    ]:
        change(name, field, old, new)

    for k in inputs.EXTRA:
        values = [item["report"]["layout"][name] + (name == k) for name in inputs.EXTRA]
        claim("layout_" + k, f"(source with {{ values = {values} }}).read() = Some(Program::mk(helpers, body))")
    errors = refuses(out / ("negative_" + key + ".hthr"), "\n".join(parts) + "\n    }\n}\n", list(tests))
    for (name, wanted), msg in zip(tests.items(), errors, strict=True):
        require(wanted in msg, f"unexpected rejection at {name} {msg}")
    print(key, "rejected", len(tests), "changes to post, helper bodies, globals and layout", flush=True)
    return list(tests)


if __name__ == "__main__":
    pool_source.main(__doc__, "post", inputs.collect, propose, controls)
