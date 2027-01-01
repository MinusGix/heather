"""Exercise generated grammar proofs, including errors beyond the lexical layer."""

from field_checks import refuses
from k1 import check, require
from assignments import client

# Parameter names differ from libuv. Each callback prototype has its
# own scope. The two uses of item here are intentional.
ENQUEUE = b"""void uv__work_submit(uv_loop_t *owner, struct uv__work *job, enum uv__work_kind mode,
 void (*run)(struct uv__work *item), void (*finish)(struct uv__work *item, int rc)) {
  uv_once(&once, init_once);
  (job)->loop = (owner);
  job->work = run;
  job->done = finish;
  post(&job->wq, mode);
}"""


def exercise(tmp):
    block = b" (p)->v.f=(x);\np->data = (0);\tp->count--;\n"
    cases = [client(block, name="Fields"), client(ENQUEUE, True, name="Renamed")]
    imports, bodies = [], []
    for source in cases:
        top, body = source.split("namespace ", 1)
        imports.extend(top.splitlines())
        bodies.append("namespace " + body)
    head = "\n".join(dict.fromkeys(imports)) + "\n"
    path = tmp / "loaded.hthr"
    path.write_text(head + "\n".join(bodies))
    check(path, wire=path.with_suffix(".k1"), seconds=300, arena_fuel=3_000_000_000)

    for data in (b"", b"x->y=0", b"x->y=0;;", b"p->m=1;", b"x->y++; f();",
                 b"x.y++;", b"x->y += z;", b"x->f=((z));", b"x->m=fn();"):
        try:
            client(data)
        except RuntimeError:
            continue
        raise ValueError(f"unexpected proposal for {data!r}")

    failures = {}
    for label, old, new, message in [
        ("address", b"&job->wq", b"&job->done", "complete uv__work_submit"),
        ("brace", b"}", b"]", "complete uv__work_submit"),
        ("prototype", b"int rc", b"char rc", "complete uv__work_submit"),
        ("duplicate", b"int rc", b"int item", "shadowed submit parameters"),
        ("shadow", b"mode", b"post", "shadowed submit parameters"),
        ("swap", b"work = run", b"work = finish", "offsets and callback types"),
        ("order", b"job->work = run;\n  job->done = finish;", b"job->done = finish; job->work = run;",
         "offsets and callback types"),
        ("missing", b"job->work = run;", b"", "offsets and callback types"),
    ]:
        require(old in ENQUEUE, label)
        failures[label] = client(ENQUEUE.replace(old, new), True, name="Fail" + label), message

    bad = head
    for label, (source, _) in failures.items():
        body = source.split("namespace ", 1)[1].replace("theorem parsed:", f"theorem {label}:")
        bad += "namespace " + body
    errors = refuses(tmp / "bad_enqueue.hthr", bad, list(failures), marker="c_enqueue")
    for actual, (_, expected) in zip(errors, failures.values(), strict=True):
        require(expected in actual, actual)

    # Change only the grouping hint, leaving the bytes and scan proof intact.
    changed = cases[0].split("    theorem resolve")[0].replace('b"p", true', 'b"p", false') + "}\n"
    refuses(tmp / "bad_group.hthr", changed, "parsed", "do not match the token list", marker="c_read_block")
    return len(failures) + 1
