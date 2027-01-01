"""Build executable proofs from individual worker link records."""

from pathlib import Path
import json

from k1 import require
import lift_code
import owner_linked as unit
from read import sha256
import threadpool_exit as exit_path
import threadpool_inputs
import threadpool_relink as bind
import threadpool_source

LABELS = dict(original="Original", signal="Late")


def objects(pair, rows):
    parts = [lift_code.imports(list(rows.values()))]
    for name, row in rows.items():
        parts.append(unit.object_code(row, pair + LABELS[name], expose_bytes=True))
    return "\n".join(parts)


def collect(clients, source, root):
    stamp, builds, variants, old = bind.source(clients.resolve(), source.resolve())
    links = json.loads((root / "receipt.json").read_bytes())
    require(links["status"] == "linked" and links["source"] == stamp and set(links["links"]) == set(old),
            "unverified link inputs")
    # Rebuild the precise proposal in the source receipt before
    # selecting the inputs belonging to a single worker.
    source_record = json.loads((source / "receipt.json").read_bytes())
    items = {}
    for key, report in source_record["builds"].items():
        data = Path(builds[tuple(key.split("_"))]["units"]["pool"]["compile"][-3]).read_bytes()
        spans = threadpool_inputs.select(data)
        require(spans == report["original"]["spans"], "source ranges changed")
        parts = {name: data[a:z] for name, (a, z) in spans.items()}
        require({k: sha256(v) for k, v in parts.items()} == report["fields"], "source fields changed")
        items[key] = dict(parts=parts, report=report)
    require(sha256(threadpool_source.propose(items).encode()) == source_record["proof"]["proposal_sha256"],
            "different worker source proposal")
    groups = {}
    for target, host in builds:
        for compiler in ("gcc", "clang"):
            key = target + "_" + compiler
            pair = target.title() + host.title() + compiler.title()
            folder = root / target / host
            rows = {}
            for tag, path in variants[key].items():
                row = json.loads((folder / (compiler + "-" + tag + ".json")).read_bytes())
                if tag == "original":
                    require(row == bind.original(old[pair], path), "changed original worker")
                require(bind.verify(row, path, target) == links["links"][pair][tag], "different worker")
                rows[tag] = row
            require(set(rows) == set(variants[key]) == set(links["links"][pair]), "wrong counterexamples")
            groups[pair] = (key, {k: rows[k] for k in LABELS}, items[key])
    return groups


def shutdown(row):
    lines = row["lines"]
    ends = [i for i, z in enumerate(lines) if z["hint"].startswith("jmp") and "<uv_" in z["hint"]]
    require(len(ends) == 1, "expected one tail call outside the worker")
    j = ends[0]
    i = max(i for i in range(j) if lines[i]["hint"].startswith("call"))
    return lines[i - 1:i + 1], lines[i + 1:j + 1]


def external(row, image, label, z, name, kind):
    raw = bytes.fromhex(z["bytes"])
    require(len(raw) == 5 and raw[0] == {"call": 232, "tail": 233}[kind], "expected near transfer")
    disp = int.from_bytes(raw[1:], "little", signed=True)
    addr, sym, index = unit.callee(row, image, name, z["offset"] + 1)
    require(row["linked"]["address"] + z["offset"] + 5 + disp == addr, "wrong linked target")
    return f"""
    namespace {kind.title()} {{
        {unit.piece(row, label, [z], 'b"worker"')}
        fn route → Reloc::Route {{ Reloc::Route::mk(body, part, {addr}, {sym}, {index}) }}
        theorem transfer: Reloc::External(route, b"worker", Reloc::Transfer::{kind}, b"{name}", {disp % 2**64}) {{
            by c_external(inside)
        }}
    }}
"""


def machine(pair, name, row):
    label = pair + LABELS[name]
    image = unit.checked(row)
    one, two = shutdown(row)
    first, last = exit_path.services(name)
    return f"""
namespace C::Object::Pool::{label} {{
    {unit.body(row, label)}
    {external(row, image, label, one[-1], first[1], "call")}
    {external(row, image, label, two[-1], last[1], "tail")}
    {exit_path.proof(row, label, name, one, two)}
}}
"""


def agreement(pair, key, name):
    label = pair + LABELS[name]
    ns = "Source::Worker::Observed::" + key
    mon = "Source::Worker::Monitor"
    if name == "original":
        inp = ns + "::input"
        source = f"{mon}::Stopping::mk({ns}::verified.parsed,{ns}::helpers)"
    else:
        edit = f"{ns}::Expanded::edit_signal"
        inp = f"{ns}::input with {{thread={edit}}}"
        source = (f"{mon}::switched(x:={ns}::input,win:={ns}::win,api:={ns}::api,"
                  f"{ns}::globals,{ns}::queue,{ns}::helpers,{edit},{ns}::edited_signal)")
    return f"""
namespace C::Object::Pool::{label} {{
    fn example → Shutdown {{
        Shutdown::mk({inp},{ns}::api,{mon}::Order::{LABELS[name].lower()},body,suffix,path,cond,mutex)
    }}
    theorem stopped: {mon}::Stopping({inp},{ns}::win,{ns}::api,{mon}::Order::{LABELS[name].lower()}) {{
        {source}
    }}

    theorem agrees: Agreement(example) {{ join({inp},{ns}::win,{ns}::api,{mon}::Order::{LABELS[name].lower()},body,suffix,path,cond,mutex,
        stopped,Refl(),Refl(),paired) }}

    theorem order: example.observed() = Some(example.order) {{ agrees.identify }}

    theorem objects_distinct: Excludes(agrees.machine.first,example.last().data)
        ∧ Excludes(agrees.machine.second,example.first().data) {{ agrees.arguments }}
}}
"""


def offsets(rows, section, key):
    x, y = [bytes.fromhex(rows[n][section][key]) for n in LABELS]
    require(len(x) == len(y), "comparison needs two equally long workers")
    return [i for i, (a, b) in enumerate(zip(x, y)) if a != b]


def compare(pair, rows):
    def difference(field, positions):
        x = f"{pair}Original::body.r.{field}"
        y = f"{pair}Late::body.r.{field}"
        if not positions:
            return f"""theorem {field}: {x} = {y} {{ Refl() }}

        theorem no_classifier(
            guess: List<Byte> → Option<Order>,
            a: guess({x}) = Some({pair}Original::example.order),
            b: guess({y}) = Some({pair}Late::example.order),
        ): Empty {{
            ambiguous({pair}Original::example,{pair}Late::example,{field},Refl(),Refl(),guess,a,b)
        }}"""
        return f"""theorem {field}_positions: Patch::Difference({x},{y},{positions[0]},{positions[1:]}) {{
            Patch::Difference::mk(Refl(),Refl())
        }}
        theorem {field}: {x} ≠ {y} {{ {field}_positions.distinct }}"""

    unlinked = offsets(rows, "relocation", "before")
    linked = offsets(rows, "linked", "bytes")
    require(linked, "identical linked bodies")
    return f"""
namespace C::Object::Pool::{pair} {{
    {difference("before", unlinked)}
    {difference("image", linked)}
}}
"""


def modules(pair, key, rows, item):
    paths = "import self::objects;\n" + exit_path.IMPORTS
    paths += "".join(machine(pair, n, r) for n, r in rows.items())
    result = ("import self::paths;\nimport self::source;\n"
              "import examples::c::object::difference;\nimport examples::c::threadpool::identify;\nimport std::core::option;\nimport std::word;\n"
              "import std::data::list::list;\nimport std::core::logic;\n")
    result += "".join(agreement(pair, key, n) for n in rows)
    result += compare(pair, rows)
    return dict(source=threadpool_source.propose({key: item}), objects=objects(pair, rows),
                paths=paths, shutdown=result)
