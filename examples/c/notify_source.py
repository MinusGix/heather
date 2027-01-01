#!/usr/bin/env python3
"""Prove the expanded libuv completion from its embedded argument through the optional call."""

from field_checks import refuses
from k1 import require
import notify_inputs as inputs
import pool_source
from read import source_text

INTRO = """import examples::c::notify::read;
import std::data::list::list;
import std::core::option;

namespace C::Source::Notify::Observed {
"""


def definitions(name, item):
    chunks = item["parts"]
    decls = ", ".join("Expanded::" + k for k in inputs.HEADER)
    win = "true" if name.startswith("windows_") else "false"
    values = [item["report"]["layout"][k] for k in inputs.KEYS]
    texts = "\n".join(source_text(k, chunks[k]) for k in (*inputs.HEADER, "done"))
    return f"""
    namespace {name} {{
        {texts}

        fn win → Bool {{ {win} }}
        fn source → Input {{ Input::mk(Header::mk({decls}), Expanded::done, {values}) }}

        theorem parsed: Verified(source, win) {{ Verified::mk(Refl(), Refl(), Refl()) }}

        theorem completion(
            s: Store::Space, m: Store::Pointers::Heap, bytes: Store::Subobject::Range,
            w: Store::Address, q: Request, code: u32, r: Ready(fields(win), s, m, bytes, w, q),
        ): source.eval(s, m, bytes, w, code) = Some(q.finish(fields(win), m, code)) {{
            parsed.run(code, r)
        }}
    }}
"""


def propose(items):
    return INTRO + "\n".join(definitions(k, item) for k, item in items.items()) + "}\n"


def controls(out, key, item):
    parts = ["import self::notify;\n" + INTRO, f"    namespace {key} {{"]
    names = []
    src = item["parts"]
    body = src["done"]
    for field, old, new in [
        ("argument", b"(w)", b"(req)"),
        ("direction", b"(w) -", b"(w) +"),
        ("member", b"work_req", b"work_cb"),
        ("increment", b"count--", b"count++"),
        ("separate", b"count--", b"count- -"),
        ("foreign", b"req->loop", b"w->loop"),
        ("repeat", b"while (0)", b"while (1)"),
        ("inverted", b"==", b"!="),
        ("condition", b"if (req->after_work_cb", b"if (req->work_cb"),
        ("wrong_handler", b"after_work_cb(req, err)", b"work_cb(req, err)"),
        ("wrong_first", b"(req, err)", b"(w, err)"),
        ("success_only", b"(req, err)", b"(req, 0)"),
        ("collision", b"int err", b"int w"),
        ("truncated", body, body[:-1]),
        ("extra", body, body + b";"),
    ]:
        data = body.replace(old, new, 1)
        require(data != body, f"no edit for {field}")
        names.append("bad_" + field)
        parts.append(source_text("bad_" + field, data))
        parts.append(f"""
    theorem bad_{field}: ByteText::read(done(win), Expanded::bad_{field}) = Some(fields(win)) {{ Refl() }}
""")
    for field, decl, old, new in [
        ("signed", "active", b"unsigned int", b"int"),
        ("union_type", "active", b"union", b"struct"),
        ("owner", "record", b"uv_loop_t* loop", b"void* loop"),
        ("callback", "record", b"uv_after_work_cb", b"uv_work_cb"),
        ("embedded", "record", b"work_req", b"work_item"),
        ("status", "after", b"int status", b"unsigned status"),
        ("signature", "job", b"int status", b"void* status"),
    ]:
        data = src[decl].replace(old, new, 1)
        require(data != src[decl], f"no edit for {field}")
        names.append("bad_" + field)
        parts.append(source_text("bad_" + field, data))
        parts.append(f"""
    fn changed_{field} → Header {{ source.header with {{ {decl} = Expanded::bad_{field} }} }}
    theorem bad_{field}: changed_{field}.read() = Some(win) {{ Refl() }}
""")
    for i, field in enumerate(inputs.KEYS):
        values = [item["report"]["layout"][k] for k in inputs.KEYS]
        values[i] += 1
        names.append("moved_" + field)
        parts.append(f"""
    theorem moved_{field}: table(win) = {values} {{ Refl() }}
""")
    code = "\n".join(parts) + "\n    }\n}\n"
    refuses(out / ("negative_" + key + ".hthr"), code, names)
    print(key, "rejected", len(names), "changes to the body, types and layout", flush=True)
    return names


if __name__ == "__main__":
    pool_source.main(__doc__, "notify", inputs.collect, propose, controls)
