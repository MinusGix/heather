"""Check edits to record contracts against the same loaded modules."""

import argparse
from itertools import permutations
import json
import os
from pathlib import Path
import re
from statistics import median
import subprocess

from k1 import HERE, ROOT, check, require, verify_replay
from lift_libuv import save
from rapid import EXAMPLES, slice_proof
from read import sha256
from record_text import read
from record_proof import PREFIX


def field_list(width):
    """Describe the expected updates independently of the imported C body."""
    return [
        'store(Store::Writes::word(Store::offset(p, 0), 4, 7))',
        f'counter(Store::offset(p, {width}), {width}, true, x)',
        f'store(Store::Writes::ptr(Store::offset(p, {2 * width}), a.pointer(b"done")))',
        f'store(Store::Writes::ptr(Store::offset(p, {2 * width + 8}), None))',
    ]


def proposal(width, fields):
    key = {8: "LP64", 4: "LLP64"}[width]
    data = ",\n            ".join("Store::Writes::FieldChange::" + f for f in fields)
    return f"""namespace {PREFIX}{key} {{
    fn proposed(a: Args, x: BitVec({8*width})) → Changes {{
        let p := a.base(b"p");
        [
            {data}
        ]
    }}

    theorem effect(a: Args, x: BitVec({8*width})):
        Contract(model, Old::Expanded::file, a, proposed(a, x))
        ∧ Contract(model, New::Expanded::file, a, proposed(a, x))
    {{
        ⟨by c_contract(loads(a).left), by c_contract(loads(a).right)⟩
    }}
}}"""


def source_edits():
    for order in permutations(range(4)):
        name = "order_" + "".join(str(i) for i in order)
        yield name, "\n".join(proposal(w, [field_list(w)[j] for j in order]) for w in (8, 4)), None
    for w in (8, 4):
        fields = field_list(w)
        for i, old, new in ((0, "4, 7", "4, 6"), (1, "true", "false"), (2, '"done"', '"other"'),
                            (3, "None", 'a.pointer(b"done")')):
            bad = fields.copy()
            bad[i] = bad[i].replace(old, new)
            require(bad[i] != fields[i], "empty mutation")
            yield f"changed_{w}_{i}", proposal(w, bad), "there is no instance of"
        yield f"omitted_{w}", proposal(w, fields[:-1]), "there is no instance"
        yield f"repeated_{w}", proposal(w, fields + [fields[0]]), "there is no instance"


def named_proposal(width, fields, root="p"):
    key = {8: "LP64", 4: "LLP64"}[width]
    data = ",\n            ".join(fields)
    return f"""namespace {PREFIX}{key} {{
    fn proposed(a: Args, x: BitVec({8*width})) → Named::Fields {{
        [
            {data}
        ]
    }}

    theorem effect(a: Args, x: BitVec({8*width})):
        Named::Certified(model, Old::Expanded::file, a, b"{root}", proposed(a, x))
        ∧ Named::Certified(model, New::Expanded::file, a, b"{root}", proposed(a, x))
    {{
        revision.both(by c_named(old.signature_of(declared), loads(a).left))
    }}
}}"""


def named_edits():
    fields = [
        '(b"p->status", Named::Change::set(Init::Input::tag(b"state", 7)))',
        '(b"p->active.count", Named::Change::adjust(model.long_bytes(), true, x))',
        '(b"p->notify", Named::Change::set(Init::Input::pointer(b"void(void)", a.pointer(b"done"))))',
        '(b"p->data", Named::Change::set(Init::Input::pointer(b"void", None)))',
    ]
    for order in permutations(range(4)):
        name = "order_" + "".join(str(i) for i in order)
        updates = [fields[j] for j in order]
        yield name, "\n".join(named_proposal(w, updates) for w in (8, 4)), None
    for w in (8, 4):
        for label, i, old, new in (
                ("spelling", 0, "status", "state"), ("tag", 0, 'b"state"', 'b"flags"'),
                ("enum", 0, ", 7", ", 6"), ("counter", 1, "true", "false"),
                ("prefix", 1, "active.count", "count"), ("suffix", 1, "active.count", "active.count++"),
                ("callback", 2, '"done"', '"other"'), ("type", 2, "void(void)", "void"),
                ("clear", 3, "None", 'a.pointer(b"done")')):
            bad = fields.copy()
            bad[i] = bad[i].replace(old, new)
            require(bad[i] != fields[i], "empty mutation")
            yield f"{label}_{w}", named_proposal(w, bad), "there is no instance of"
        yield f"omitted_{w}", named_proposal(w, fields[:1] + fields[2:]), "there is no instance"
        yield f"repeated_{w}", named_proposal(w, fields + [fields[0]]), "there is no instance"
        yield f"root_{w}", named_proposal(w, fields, "done"), "there is no instance"


CALLS = ("before", "after")
INSPECTIONS = ("inspect_before", "inspect_after")


def object_edits(client, labels=CALLS):
    scopes = client.read_text().split("\nnamespace ")[1:]
    require(scopes, "no objects")
    for k, scope in enumerate(scopes):
        require(scope.rstrip().endswith("}"), "incomplete object module")
        prologue, *proofs = scope.rstrip()[:-1].split("\n    theorem ")
        key = prologue.partition(" {")[0]
        require(key.endswith(f"::Object{k}"), key)
        for label, proof in zip(labels, proofs, strict=True):
            require(re.split(r"[:(]", proof, 1)[0] == label, label)
            body = f"namespace {prologue}\n    theorem {proof.rstrip()}\n}}"
            yield f"object{k}_{label}", body, None
    for k, scope in enumerate(scopes):
        def change(name, pattern, repl, marker):
            body, n = re.subn(pattern, repl, scope, count=1)
            require(n == 1 and scope != body, pattern)
            return f"object{k}_{name}", "namespace " + body, marker
        yield change("start", r"(::object, )(\d+),", lambda m: m[1] + str(int(m[2]) + 1) + ",", "type mismatch")
        yield change("extent", r"(::object, \d+, )(\d+),", lambda m: m[1] + str(int(m[2]) - 1) + ",", "type mismatch")
        if "by c_dispatch(" in scope:
            yield change("old", r"c_dispatch\(old_file,", "c_dispatch(new_file,", "type mismatch")
            yield change("root", r'a, b"p", ', 'a, b"data", ', "type mismatch")
            yield change("no_events", r"observed\.events\(v\)", "[]", "type mismatch")
            yield change("fields", r"(?:description|Request::fields)\(model, a(?:, x)?\)", "[]", "type mismatch")
            if "describes(a)" in scope:
                yield change("wrong_input", r"describes\(a\)", "reordered(a)", "type mismatch")
            else:
                yield change("wrong_input", r"activate_before\(a, x\)", "activate_after(a, x)", "type mismatch")
            continue
        yield change("old", "old_file", "new_file", "type mismatch")
        yield change("arg", r"Option::some_inj\(done\)", "p", "type mismatch")
        yield change("uninit", "⟨init, Triv⟩", "⟨Triv, Triv⟩", "type mismatch")
        if "inspect_before" in labels:
            model = scope.partition(" {")[0].split("::")[-2]
            offset = {"LP64": 8, "LLP64": 4}[model]
            yield change("moved", r"target\.first\(v\)", "target.first(v) + bv(1, 64)",
                         f"`c_inspect` refuses this: machine reads outside the named counters at offset {offset}\n")
            yield change("no_events", r"observed\.events\(v\)", "[]", "type mismatch")
            yield change("wrong_input", r"activate_before\(a, x\), observed", "activate_after(a, x), observed",
                         "type mismatch")


def verify(folder):
    report = json.loads((folder / "report.json").read_text())
    client = folder / "client.hthr"
    require(report["entry"] == client.name and set(report["models"]) == {"lp64", "llp64"},
            "expected a record client on both data models")
    inputs = report["client"]["inputs"]
    objects = report["objects"]
    source = HERE / "record"
    packet = inputs["client"]["sha256"] == sha256((source / "packet.inc").read_bytes())
    require(report["inputs"]["before"] != report["inputs"]["after"], "identical benchmark inputs")
    order = {}
    for k in ("before", "after"):
        path = (source / "packet" if packet else source) / f"{k}.c"
        data = path.read_bytes()
        require(report["inputs"][k] == sha256(data), k)
        order[k] = read(data).paths
    require(order["before"] != order["after"] == order["before"][::-1],
            "expected the benchmark to reverse the field order")
    named = packet or inputs["client"]["sha256"] == sha256((source / "activate.inc").read_bytes())
    labels = CALLS
    if named and objects and inputs["client_2"]["sha256"] == sha256((source / "dispatch_imports.inc").read_bytes()):
        files = dict(client="packet.inc" if packet else "activate.inc", client_2="dispatch_imports.inc",
                     each_object="packet_call.inc" if packet else "activate_dispatch.inc")
    elif named:
        require(not packet, "expected the compiled packet example")
        files = {"client": "activate.inc"}
        if objects:
            files.update(client_2="activate_imports.inc", each_object="activate_call.inc")
            if "each_object_2" in inputs:
                files.update(client_2="inspect_imports.inc", each_object_2="activate_inspect.inc")
                labels += INSPECTIONS
    else:
        files = {"client": "client.inc", "each_object": "request.inc"} if objects else {"client": "contract.inc"}
    require(set(inputs) == set(files), "wrong client")
    for key, name in files.items():
        require(inputs[key]["sha256"] == sha256((HERE / "record" / name).read_bytes()), name)
    roots = []
    for i, obj in enumerate(objects):
        require(obj["label"] == f"Object{i}"
                and sha256(Path(obj["path"]).read_bytes()) == obj["symbol"]["object_sha256"], obj["label"])
        roots.extend(f'{PREFIX}{obj["model"].upper()}::Object{i}::{p}' for p in labels)
    if not objects:
        roots = ([PREFIX + m + "::activate_" + part for m in ("LP64", "LLP64") for part in ("before", "after")]
                 if named else [PREFIX + n for n in ("linux", "windows")])
    generated = report["generated"]
    expected = {"comparison.hthr", client.name}
    if objects:
        expected.add("objects.hthr")
        if named:
            expected.add("claims1.hthr")
    require(set(generated) == expected, "wrong modules")
    for name, digest in generated.items():
        require(sha256((folder / name).read_bytes()) == digest, f"changed {name}")
    entries = verify_replay(folder, "client", dict(report["full"], sha256=generated[client.name],
                                                   wire_sha256=report["wire_sha256"]))
    replay = report["replay"]
    proof = folder / "client" / "proof.k1"
    require(set(roots) == set(report["client"]["roots"]) <= set(replay["roots"])
            and sha256(proof.read_bytes()) == replay["sha256"], "wrong client proof")
    for mode in ("arena", "ref"):
        r = replay[mode]
        require(r["mode"] == mode and r["entries"] == replay["arena"]["entries"] > 0
                and not (r["axioms"] or r["unfinished"] or r["dependent"]), f"incomplete {mode} replay")
    return client, report, entries, named, labels


def edit(out, client, entries, cases, slots):
    """Time successful edits after warm-up. Export only the final repair."""
    head = client.read_text().split("\nnamespace ")[0]
    paths = []
    for name, body, marker in cases:
        p = out / (name + ".hthr")
        p.write_text(f"{head}\n{body}\n")
        paths.append((p, marker))
    good = [(p, m) for p, m in paths if not m]
    bad = [(p, m) for p, m in paths if m]
    require(good and bad, "need edits and negative controls")
    requests = [good[-1], *good, *bad, (client, None)]
    dest = out / "export"
    run = subprocess.run(["scripts/capped", EXAMPLES / "proof_edit", client, "--out", dest, "--only", client],
                         input="".join(f"{p}\n" for p, _ in requests), text=True, capture_output=True,
                         env={**os.environ, "CPU_SECONDS": "1800"})
    (out / "errors.txt").write_text(run.stderr)
    require(run.returncode == 1 and run.stderr.endswith(f"{len(bad)} buffers rejected\n"),
            f"unexpected status {run.returncode}, see {out / 'errors.txt'}")
    first, *lines = run.stdout.splitlines()
    state, shared, elapsed = first.split("\t")
    require(state == "ready" and int(shared) > 0, first)
    rows = []
    for i, ((p, marker), line) in enumerate(zip(requests, lines, strict=True), 1):
        row = dict(name=p.stem, sha256=sha256(p.read_bytes()))
        columns = line.split("\t")
        if marker:
            require(columns == ["rejected", str(i)] and f"{p}: {marker}" in run.stderr,
                    f"unexpected rejection of {p}, see {out / 'errors.txt'}")
            row.update(rejected=marker)
        else:
            count = entries - int(shared) if p == client else slots
            require(columns[:3] == ["checked", str(i), str(count)] and len(columns) == 4, line)
            row.update(slots=count, microseconds=int(columns[3]))
        rows.append(row)
    repair = dest / f"{len(requests)}.k1"
    require(list(dest.iterdir()) == [repair] and repair.read_bytes() == client.with_suffix(".k1").read_bytes(),
            "the repaired proof differs from a standalone check")
    times = sorted(r["microseconds"] for r in rows[1:1 + len(good)])
    print(f"{len(times)} edits, median {median(times)/1000:.3f} ms. "
          f"Rejected {len(bad)}. Final export identical.", flush=True)
    return dict(imports=int(shared), startup_us=int(elapsed), warmup=rows[0], edits=rows[1:-1],
                median_us=median(times), repair=rows[-1], wire_sha256=sha256(repair.read_bytes()))


def replay_orders(out, client, cases):
    """Combine the exact edited declarations, keeping the orders in distinct namespaces."""
    head = client.read_text().split("\nnamespace ")[0]
    (out / "comparison.hthr").write_bytes((client.parent / "comparison.hthr").read_bytes())
    parts = [head]
    roots = []
    for name, body, marker in cases:
        if not marker:
            for model in ("LP64", "LLP64"):
                key = PREFIX + model
                require(body.count("namespace " + key + " {") == 1, name)
                body = body.replace("namespace " + key + " {", f"namespace {key}::{name} {{")
                roots.append(f"{key}::{name}::effect")
            parts.append(body)
    proof = out / "orders.hthr"
    wire = proof.with_suffix(".k1")
    proof.write_text("\n".join(parts) + "\n")
    full = check(proof, wire=wire, seconds=900, arena_fuel=3_000_000_000)
    replay = slice_proof(proof, wire, roots, allow_partial=False, ref_fuel=250_000_000)
    return dict(full=full, replay=replay, wire_sha256=sha256(wire.read_bytes()))


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("folder", type=Path, help="output of record_edits.py with an activate or packet client")
    cli.add_argument("--out", required=True, type=Path, help="fresh directory in the checkout")
    try:
        args = cli.parse_args()
        out = args.out
        require(Path.cwd() == ROOT and out.resolve().is_relative_to(ROOT) and not out.exists(),
                "run at the checkout root with a fresh output directory")
        client, report, entries, named, labels = verify(args.folder)
        objects = bool(report["objects"])
        source = named_edits if named else source_edits
        cases = list(object_edits(client, labels) if objects else source())
        out.mkdir()
        result = edit(out, client, entries, cases, 3 if objects else 4)
        result["named"] = named
        if objects:
            for label in labels:
                times = [r["microseconds"] for r in result["edits"]
                         if re.fullmatch(r"object\d+_" + label, r["name"])]
                require(len(times) == len(report["objects"]), label)
                result.setdefault("by_theorem", {})[label] = median(times)
        if not objects:
            result["orders"] = replay_orders(out, client, cases)
        require(verify(args.folder)[1] == report, "inputs changed")
        save(out / "report.json", result)
    except (OSError, RuntimeError, KeyError, ValueError, IndexError, subprocess.SubprocessError) as exc:
        cli.exit(1, f"{exc}\n")


if __name__ == "__main__":
    main()
