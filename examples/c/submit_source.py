#!/usr/bin/env python3
"""Check submission, worker dispatch and completion against the same compiled inputs."""

from field_checks import refuses
from k1 import require
import assignments
import notify_inputs
import spelling
import submit_inputs as inputs
import pool_source
from read import source_text

INTRO = """import examples::c::submit::history;
import examples::c::tactic::submit;
import std::core::result;
import std::data::list::list;
import std::core::option;

namespace C::Source::Submit::Observed {
"""


def definitions(name, item):
    chunks = item["parts"]
    decls = ", ".join("Expanded::" + k for k in notify_inputs.HEADER)
    win = "true" if name.startswith("windows_") else "false"
    values = [item["report"]["layout"][k] for k in inputs.KEYS]
    texts = "\n".join(source_text(k, chunks[k]) for k in (*inputs.HEADER, "submit", "enqueue", "work", "done"))
    return f"""
    namespace {name} {{
        {texts}

        fn win → Bool {{ {win} }}
        fn decls → Notify::Header {{ Notify::Header::mk({decls}) }}
        fn header → Header {{ Header::mk(decls, Expanded::tags, Expanded::kinds, Expanded::invalid, {values}) }}
        fn source → Input {{ Input::mk(header, Expanded::submit, Expanded::enqueue, Expanded::work, Expanded::done) }}

        theorem measured: header.read() = Some((win, constants(win))) {{ Refl() }}
        theorem outer: ByteText::read(submit(win, constants(win)), source.submit) =
            Some(setup(win, constants(win))) {{ Refl() }}
        {assignments.enqueue(spelling.propose(chunks["enqueue"]))}

        theorem inner: ByteText::read(enqueue, source.enqueue) = Some(publish) {{
            by c_enqueue(parameters, statements, scanned, good := formals)
        }}
        theorem handler: ByteText::read(work(win), source.work) = Some(worker(win)) {{ Refl() }}
        theorem completion: Notify::Verified(source.completion(), win) {{
            Notify::Verified::mk(Refl(), Refl(), Refl())
        }}

        theorem parsed: Verified(source, win) {{
            Verified::mk(measured, outer, inner, handler, completion)
        }}

        theorem program_read: source.read() = Some(program(win)) {{ parsed.read }}

        theorem null_worker(
            syms: Symbols, s: Store::Space, m: Store::Pointers::Heap, l, r, cb: Store::Pointer,
        ): source.enter(syms, s, m, Args::mk(l, r, None, cb))
            = Some(Stage::exit(Return::mk({values[inputs.KEYS.index("invalid")]}, m)))
        {{
            parsed.invalid(syms, s, m, l, r, cb)
        }}

        theorem start(
            syms: Symbols, s: Store::Space, m: Store::Pointers::Heap, t: Task, n: u32, r: Ready(win, s, m, t, n),
        ): source.enter(syms, s, m, t.args()) = Some(Stage::once(t.setup(win, syms, m, n)))
            ∧ Store::Pointers::Scalar(t.setup(win, syms, m, n).heap, Store::offset(t.loop, 32), 4, n + 1)
        {{
            ⟨r.enter(parsed, syms), r.count(syms)⟩
        }}

        theorem publish_job(
            syms: Symbols, s: Store::Space, m: Store::Pointers::Heap, t: Task, n: u32, r: Ready(win, s, m, t, n),
            u: Store::Space, out: Store::Pointers::Heap,
            live: Store::Region(u, t.request, {values[0]}, true),
            kept: Store::Pointers::Preserves(t.setup(win, syms, m, n).heap, out, t.prefix(win), 24),
            service: Service,
            reply: service(syms.guard, syms.init, s, t.setup(win, syms, m, n).heap, u, out),
        ): Runs(source, win, syms, t, service, History::mk(parsed, s, m, n, r, u, out, live, kept)) {{
            History::run(History::mk(parsed, s, m, n, r, u, out, live, kept), service := service, reply)
        }}

        theorem application(
            s: Store::Space, m: Store::Pointers::Heap, bytes: Store::Subobject::Range, w: Store::Address,
            call: Call, ok: Callable(win, s, m, bytes, w, call),
        ): source.dispatch(s, m, bytes, w) = Some(call) {{ ok.invoke(parsed) }}
    }}
"""


def propose(items):
    return INTRO + "\n".join(definitions(k, item) for k, item in items.items()) + "}\n"


def controls(out, key, item):
    parts = ["import self::submit;\n" + INTRO, f"    namespace {key} {{"]
    names = []
    src = item["parts"]

    def check(name, expr):
        names.append(name)
        parts.append(f"    theorem {name}: {expr} {{ Refl() }}\n")

    def change(name, field, old, new, expected):
        text = src[field].replace(old, new, 1)
        require(text != src[field], f"missing mutation for {name}")
        ident = "wrong_" + name
        parts.append(source_text(ident, text))
        check(ident, expected.replace("@", f"Expanded::{ident}"))

    outer = "ByteText::read(submit(win, constants(win)), @) = Some(setup(win, constants(win)))"
    for name, old, new in [
        ("null_test", b"if (work_cb", b"if (after_work_cb"),
        ("guard", b"==", b"!="),
        ("error", b"return UV_EINVAL", b"return 0"),
        ("tag", b"= (UV_WORK)", b"= (UV_FS)"),
        ("loop", b"(loop)->active_reqs", b"(req)->active_reqs"),
        ("count", b"count++", b"count--"),
        ("once", b"while (0)", b"while (1)"),
        ("owner", b"req->loop = loop;", b"req->loop = 0;"),
        ("signature", b"req->work_cb = work_cb", b"req->work_cb = after_work_cb"),
        ("after", b"req->after_work_cb = after_work_cb;", b"req->after_work_cb = 0;"),
        ("second_write", b"req->loop = loop;", b"req->loop = loop; req->loop = loop;"),
        ("job", b"&req->work_req", b"&req->work_cb"),
        ("kind", b"UV__WORK_CPU", b"UV__WORK_SLOW_IO"),
        ("worker", b"uv__queue_work", b"uv__queue_done"),
        ("completion", b"uv__queue_done", b"uv__queue_work"),
        ("success", b"return 0;", b"return UV_EINVAL;"),
        ("extra", src["submit"], src["submit"] + b";"),
    ]:
        change(name, "submit", old, new, outer)
    if key.startswith("windows_"):
        change("io", "submit", b".Internal = 0;", b".Internal = 1;", outer)
        change("omission", "submit", b"(req)->u.io.overlapped.Internal = 0;", b"", outer)
    else:
        change("io", "submit", b"req->loop =", b"req->u.io.overlapped.Internal = 0; req->loop =", outer)
        change("omission", "submit", b"(req)->type = (UV_WORK);", b"", outer)

    inner = "ByteText::read(enqueue, @) = Some(publish)"
    for name, old, new in [
        ("init", b"uv_once(&once, init_once);", b""),
        ("guard_object", b"&once", b"&mutex"),
        ("initializer", b"init_once", b"init_twice"),
        ("job_owner", b"w->loop = loop;", b"w->loop = 0;"),
        ("wrong_type", b"int status", b"unsigned status"),
        ("job_work", b"w->work = work;", b"w->work = done;"),
        ("job_done", b"w->done = done;", b"w->done = 0;"),
        ("node", b"&w->wq", b"&w->loop"),
        ("post", b"post(&w->wq, kind)", b"post(&w->wq, UV__WORK_CPU)"),
        ("short", src["enqueue"], src["enqueue"][:-1]),
    ]:
        change(name, "enqueue", old, new, inner)

    for name, old, new in [
        ("parent", b"(w) -", b"(w) +"),
        ("member", b"work_req", b"loop"),
        ("callee", b"req->work_cb", b"req->after_work_cb"),
        ("argument", b"work_cb(req)", b"work_cb(w)"),
        ("body", src["work"], src["work"] + b";"),
    ]:
        change(name, "work", old, new, "ByteText::read(work(win), @) = Some(worker(win))")

    for name, field, old, new in [
        ("numeric_tag", "tags", b"UV_WORK,", b"UV_TEST, UV_WORK,"),
        ("repeated_tag", "tags", b"UV_FS,", b"UV_WORK,"),
        ("cpu", "kinds", b"UV__WORK_CPU,", b"UV__WORK_EXTRA, UV__WORK_CPU,"),
        ("negative", "invalid", b"UV_EINVAL", b"UV_EINTR"),
    ]:
        change(name, field, old, new, f"(header with {{ {field} = @ }}).read() = Some((win, constants(win)))")
    values = [item["report"]["layout"][k] for k in inputs.KEYS]
    for i, name in enumerate(inputs.EXTRA, start=len(notify_inputs.KEYS)):
        moved = values.copy()
        moved[i] += 1
        check("moved_" + name, f"table(win, constants(win)) = {moved}")
    refuses(out / ("negative_" + key + ".hthr"), "\n".join(parts) + "\n    }\n}\n", names)
    print(key, "rejected", len(names), "changes to the submission, worker, enums and layout", flush=True)
    return names


def roots(items):
    return [f"C::Source::Submit::Observed::{key}::inner" for key in items]


if __name__ == "__main__":
    pool_source.main(__doc__, "submit", inputs.collect, propose, controls, roots=roots)
