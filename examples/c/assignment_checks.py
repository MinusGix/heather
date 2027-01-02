"""Exercise generated grammar proofs, including errors beyond the lexical layer."""

import json

from field_checks import refuses
import field_edits
from k1 import HERE, check, require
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


ORDER = """import examples::c::tactic::reorder;
import std::core::option;
import std::data::list::list;

namespace C::Store::Writes::Bad {
    fn clear(p: Address) → Action { set(ptr(p, None)) }
    fn zero(p: Address) → Action { set(word(p, 8, 0)) }
    fn count(p: Address) → Action { bump(offset(p, 4), 4, true) }
    theorem overlap(p: Address): Equivalent([clear(p), count(p)], [count(p), clear(p)]) {
        by c_reorder
    }
    theorem may_alias(p, q: Address): Equivalent([clear(p), zero(q)], [zero(q), clear(p)]) {
        by c_reorder
    }
    theorem depends(p: Address): Equivalent([zero(p), count(p)], [count(p), zero(p)]) {
        by c_reorder
    }
    theorem kinds(p: Address): Equivalent([zero(p), clear(p)], [clear(p), zero(p)]) {
        by c_reorder
    }
    theorem null_word(p: Address): Equivalent([clear(p)], [zero(p)]) {
        by c_reorder
    }
    theorem twice(p: Address): Equivalent([count(p)], [count(p), count(p)]) {
        by c_reorder
    }
    theorem missing(p: Address): Equivalent([clear(p), count(p)], [count(p)]) {
        by c_reorder
    }
    theorem changed_sign(p: Address): Equivalent([count(p)], [bump(offset(p, 4), 4, false)]) {
        by c_reorder
    }
}
"""

def order(tmp):
    overlap = ["overlap", "may_alias", "depends", "kinds"]
    changed = ["null_word", "twice", "missing", "changed_sign"]
    errors = refuses(tmp / "bad_order.hthr", ORDER, overlap + changed, marker="c_reorder")
    reasons = ["possibly overlapping field"] * len(overlap) + ["there is no instance"] * len(changed)
    for actual, expected in zip(errors, reasons, strict=True):
        require(expected in actual, actual)
    return len(errors)


def edits(tmp):
    demo = HERE / "writes"
    left, right = [(demo / f"{side}.inc").read_bytes() for side in ("before", "after")]
    table = (demo / "layout.json").read_bytes()
    extra = json.dumps({
        "objects": {"p": {"size": 24, "fields": {
            "l": {"at": 0, "unsigned": 4}, "r": {"at": 4, "unsigned": 4},
            "sum": {"at": 8, "unsigned": 8}, "handle": {"at": 16, "pointer": "callback"}}}},
        "inputs": {"a": {"unsigned": 4}, "b": {"unsigned": 4}, "n": {"unsigned": 8}, "f": {"pointer": "callback"}},
    })
    original = b"p->l=a; p->r=b; p->sum=n; p->handle=f; p->l++; p->sum--;"
    replacement = b"p->sum=n; p->sum--; p->handle=f; p->l=a; p->l++; p->r=b;"
    example = field_edits.client(left, right, table)
    symbolic = field_edits.client(original, replacement, extra)
    head, ns = example.split("namespace ", 1)
    path = tmp / "edits.hthr"
    path.write_text(head + "namespace " + ns + "\nnamespace " +
                    symbolic.split("namespace ", 1)[1].replace("::Edit {", "::Symbolic {"))
    check(path, wire=path.with_suffix(".k1"), seconds=300, arena_fuel=3_000_000_000)

    # Every table error must stop before code generation.
    for bad in (table.replace(b'"size": 24', b'"size": 24, "size": 0'),
                table.replace(b'"unsigned": 4', b'"unsigned": 1'),
                table.replace(b'"value": 7', b'"value": 4294967296'),
                table.replace(b'"pointer": "callback"', b'"pointer": "callback", "value": 0'),
                table.replace(b'"status"', b'"a..b"')):
        require(table != bad, "changed test fixture")
        try:
            field_edits.layout(bad)
        except RuntimeError:
            continue
        raise ValueError("accepted malformed field table")

    problems = []
    for label, change in [
        ("updated_too_early", replacement.replace(b"p->l=a; p->l++;", b"p->l++; p->l=a;")),
        ("different_variable", replacement.replace(b"p->r=b;", b"p->r=a;")),
        ("wrong_direction", replacement.replace(b"p->sum--;", b"p->sum++;")),
        ("dropped", replacement.replace(b"p->handle=f;", b"")),
    ]:
        src = field_edits.client(original, change, extra).split("namespace ", 1)[1]
        src = src.replace("::Edit {", f"::Edit_{label} {{").replace("theorem preserves(", f"theorem {label}(")
        problems.append((label, "namespace " + src))
    errors = refuses(tmp / "wrong_edits.hthr", head + "\n".join(s for _, s in problems),
                     [label for label, _ in problems], marker="c_equivalent")
    for e, hint in zip(errors, ["possibly overlapping"] + ["there is no instance"] * 3, strict=True):
        require(hint in e, e)
    return len(errors)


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
        body = source.split("namespace ", 1)[1]
        if label in ("duplicate", "shadow"):
            body = body.replace("theorem formals:", f"theorem {label}:").replace("good := formals", f"good := {label}")
        else:
            body = body.replace("theorem parsed:", f"theorem {label}:")
        bad += "namespace " + body
    errors = refuses(tmp / "bad_enqueue.hthr", bad, list(failures), marker="c_enqueue")
    for actual, (_, expected) in zip(errors, failures.values(), strict=True):
        require(expected in actual, actual)

    # Change only the grouping hint, leaving the bytes and scan proof intact.
    changed = cases[0].split("    theorem resolve")[0].replace('b"p", true', 'b"p", false') + "}\n"
    refuses(tmp / "bad_group.hthr", changed, "parsed", "do not match the token list", marker="c_read_block")
    return len(failures) + 1 + order(tmp) + edits(tmp)
