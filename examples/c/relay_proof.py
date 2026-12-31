#!/usr/bin/env python3
"""Propose contracts for real one-pointer libuv wrappers. Replay every claim."""

import argparse
from pathlib import Path
import subprocess

from check import literal
from field_checks import refuses
from k1 import ROOT, require, verify_replay
import lift_code
from lift_libuv import save
from owner import prove
from owner_delivery import locate
from owner_linked import body
from owner_linux import edge
from read import sha256, source_text
import relay_inputs

LOCK = "uv_mutex_lock"
OBSERVED = "C::Object::Forward::Observed"
IMPORTS = """import examples::c::tactic::guard;
import examples::c::relay::equivalent;
import x86::Thread::Steps::{ Eventually };
import x86::Thread::View::{ View };
"""


def imports(rows):
    lines = (IMPORTS + lift_code.imports(rows)).splitlines()
    return "\n".join(dict.fromkeys(s for s in lines if s.startswith("import "))) + "\n"


def source(data, name, f):
    raw = data[slice(*f["span"])]
    require(sha256(raw) == f["sha256"], f"definition changed for {name}")
    guard = 'Some(b"abort")' if f["guard"] else "None"
    return f"""{source_text("input", raw)}

    fn definition → Source::Relay::Definition {{
        Source::Relay::Definition::mk(b"{name}", b"{f['tag']}", b"{f['arg']}", b"{f['call']}", {guard})
    }}"""


def whole(row, label, name):
    entry = row["linked"]["address"]
    claim = f"Lift::{label}::{lift_code.symbol(row)}::checked"
    return f"""{body(row, label)}

    fn part → Reloc::Piece {{ body.whole({entry}) }}

    theorem program: Reloc::Whole(body, {name}, part) {{ by c_whole({claim}) }}"""


def jump(row, f):
    windows = row["target"] == "windows"
    name = ("__imp_" if windows else "") + f["call"]
    pos = locate(row, name)
    (index, ref), = [(i, r) for i, r in enumerate(row["relocation"]["fields"]) if r["at"] == row["start"] + pos]
    value, = [v for v in row["relocation"]["values"] if v["symbol"] == ref["symbol"]
              and v["via"] == ref["via"] and v["name"] == name]
    disp = int.from_bytes(bytes.fromhex(row["lines"][0]["bytes"])[-4:], "little", signed=True) % 2**64
    return "slot" if windows else "near", value["address"], ref["symbol"], index, disp


def tail(label, namespace, row, data, f):
    mode, dest, sym, index, disp = jump(row, f)
    return f"""
namespace {namespace} {{
{source(data, row["name"], f)}

{whole(row, label, "definition.id")}

    fn route → Reloc::Route {{ Reloc::Route::mk(body, part, {dest}, {sym}, {index}) }}

    theorem transfer: Tail(route, Mode::{mode}, Expanded::input, definition) {{ by c_tail(program, {disp}) }}
}}
"""


def obj(label, rows):
    return lift_code.unit(label, Path(rows[0]["file"]).read_bytes(), rows, expose_bytes=True)


def simple(key, data, run):
    edit = run["edit"]
    if edit:
        data = relay_inputs.remove_guard(data)
        functions, subjects = {LOCK: edit["function"]}, edit["rows"]
    else:
        functions, subjects = run["source"]["functions"], run["rows"]
    rows = []
    for name in functions:
        row, = subjects[name]
        rows.append(row)
    label = "Tail_" + key
    parts = [imports(rows), obj(label, rows)]
    for r in rows:
        parts.append(tail(label, OBSERVED + "::" + key + "::" + r["name"], r, data, functions[r["name"]]))
    return "\n".join(parts)

def guarded(label, namespace, rows, data, f):
    require(f["guard"] and len(rows) in (1, 2), "expected a checked status")
    primary, handler = rows[0], rows[-1]
    name = primary["name"]
    cold = ""
    second = ""
    if len(rows) > 1:
        require(handler["name"] == name + ".cold", "unexpected cold symbol")
        cold = f"""
    namespace Cold {{
{whole(handler, label, f'b"{handler["name"]}"')}
    }}
"""
        second = "Cold::"
    lines = primary["lines"]
    choice = "push" if lines[0]["bytes"] == "50" else "adjust"
    branch = bytes.fromhex(lines[3]["bytes"])
    width = 1 if len(branch) == 2 else 4
    disp = int.from_bytes(branch[-width:], "little", signed=True) % 2**64
    return f"""
namespace {namespace} {{
{source(data, name, f)}

{whole(primary, label, "definition.id")}
{cold}
    fn layout → Check {{
        Check::mk(Site::mk(body, part, {edge(primary, f['call'])}),
            Site::mk({second}body, {second}part, {edge(handler, 'abort')}),
            Reserve::{choice}, Test::mk({lines[2]['offset']}, {literal(branch)}, {disp}), {str(bool(cold)).lower()})
    }}

    theorem transfer: Guard(layout, Expanded::input, definition, b"abort") {{
        by c_guard(program, {second}program, by c_call(definition.call), by c_call(b"abort"))
    }}
}}
"""


def guards(key, data, run, names=None):
    functions, subjects = run["source"]["functions"], run["rows"]
    if names is None:
        names = list(functions)
    rows = [row for name in names for row in subjects[name]]
    label = "Guard_" + key
    parts = [imports(rows), obj(label, rows)]
    for name in names:
        parts.append(guarded(label, OBSERVED + "::" + key + "::" + name, subjects[name], data, functions[name]))
    return "\n".join(parts)

def pair(key):
    ignore = f"{key}_ignored::{LOCK}"
    return f"""
namespace {OBSERVED}::{key}::{LOCK} {{
    theorem replacement<A,S>(q: Source::Relay::Context<A,S>, typed: q.Integer(definition.call)):
        Source::Relay::Same(q, Expanded::input, {OBSERVED}::{ignore}::Expanded::input, definition)
            ↔ q.Succeeds(definition.call)
    {{
        Source::Relay::both(q, Expanded::input, {OBSERVED}::{ignore}::Expanded::input, definition,
            b"abort", transfer.parsed, {OBSERVED}::{ignore}::transfer.parsed, transfer.guarded, typed)
    }}
}}
"""


def joint(key, data, run):
    if not run["edit"]:
        return simple(key, data, run)
    main, ignore = guards(key, data, run), simple(key + "_ignored", data, run)
    head = []
    body = []
    for module in (main, ignore):
        start = module.index("namespace ")
        head.extend(s for s in module[:start].splitlines() if s.startswith("import "))
        body.append(module[start:])
    return "\n".join(dict.fromkeys(head)) + "\n\n" + "\n".join([*body, pair(key)])

def controls(dest, key, data, run):
    """Keep the valid evidence in scope. Each extra goal must fail at its own proof."""
    # A symbol-name mismatch can reduce only during the kernel gate on
    # large objects. Require the error in that exact proof either way.
    names = []
    expected = []
    claims = []

    def reject(name, statement, proof, message):
        names.append(name)
        expected.append(message)
        claims.append(f"    theorem {name}: {statement} {{ {proof} }}")

    win = not run["edit"]
    if win:
        selected = {**run, "source": {**run["source"], "functions": {LOCK: run["source"]["functions"][LOCK]}}}
        text = simple(key, data, selected)
    else:
        text = guards(key, data, run, [LOCK]) + "\n"
        extra = simple(key + "_ignored", data, run)
        text += extra[extra.index("namespace "):]
    if not win:
        claims.append(f"namespace {OBSERVED}::{key}::{LOCK} {{")
        rows = run["rows"][LOCK]
        second = "Cold::" if len(rows) == 2 else ""
        proof = f'by c_guard(program, {second}program, by c_call(definition.call), by c_call(b"abort"))'
        reject("bad_input", 'Guard(layout, Expanded::input ++ b" ;", definition, b"abort")',
               proof, "C text does not parse")
        reject("wrong_arg", 'Guard(layout, b"void uv_mutex_lock(uv_mutex_t* m) { if (pthread_mutex_lock(n)) abort(); }", definition, b"abort")',
               proof, "C text does not parse")
        for site, name in (("main", "pthread_mutex_unlock"), ("error", "exit")):
            target = f"layout.{site}"
            reject("bad_" + site, f'Reloc::Named({target}.body, {target}.p, {target}.e, b"{name}")',
                   f'by c_call(b"{name}")', f'c_call(b"{name}")')
        claims.append("    fn missing → Reloc::Edge { layout.main.e with { index = 2000 } }")
        reject("bad_index", 'Reloc::Named(body, part, missing, definition.call)',
               "by c_call(definition.call)", "call relocation differs")
        changed = bytearray.fromhex(rows[0]["lines"][3]["bytes"])
        changed[1 if len(changed) == 6 else 0] ^= 1
        claims.append(f"""    fn inverted → Check {{
        layout with {{ branch = layout.branch with {{ branch = {literal(changed)} }} }}
    }}""")
        reject("bad_condition", 'Guard(inverted, Expanded::input, definition, b"abort")', proof,
               "expected TEST EAX")
        claims.append("}")

    subject = run if win else run["edit"]
    row, = subject["rows"][LOCK]
    f = run["source"]["functions"][LOCK] if win else subject["function"]
    mode, _, _, _, disp = jump(row, f)
    ns = key if win else key + "_ignored"
    claims.append(f"namespace {OBSERVED}::{ns}::{LOCK} {{")
    proof = f"by c_tail(program, {disp})"
    reject("spurious_check", f'Tail(route, Mode::{mode}, Expanded::input ++ b"abort();", definition)',
           proof, "expected this C wrapper")
    claims.append("    fn missing_tail → Reloc::Route { route with { index = 2000 } }")
    reject("bad_field", f"Tail(missing_tail, Mode::{mode}, Expanded::input, definition)", proof,
           "tail relocation differs")
    wrong = "EnterCriticalSection" if win else "pthread_mutex_unlock"
    symbol = f'b"{wrong}"'
    reject("wrong_target",
           f"Reloc::Reference(body, {symbol}, Reloc::call_use(body.abi), {3 if win else 1}, route.dest, route.sym, route.index)",
           "Reloc::Reference::mk(Refl(), Refl(), Refl())", "Refl()")
    reject("bad_source_name", f'Tail(route, Mode::{mode}, b"void other(int* x) {{ f(x); }}", definition)',
           proof, "expected this C wrapper")
    claims.append("}")
    refuses(dest / f"negative_{key}.hthr", text + "\n\n".join(claims) + "\n", names, *dict.fromkeys(expected), marker="c_tail")
    print(key, "rejected", len(names), "altered claims", flush=True)
    return names

def report(run):
    def entry(rows, f):
        return dict(f, intervals=[dict(name=r["name"], address=r["linked"]["address"],
                    bytes="".join(l["bytes"] for l in r["lines"]), sha256=r["bytes_sha256"],
                    symbols=r["relocation"]["values"]) for r in rows])

    src = run["source"]
    result = dict(source=src["input"], object=src["object_sha256"], image=run["image_sha256"],
                  link_map=run["map_sha256"], observations=run["observations"],
                  wrappers={name: entry(run["rows"][name], f) for name, f in src["functions"].items()})
    edit = run["edit"]
    if edit:
        result["ignored"] = dict(source=edit["input"], object=edit["object_sha256"], image=edit["image_sha256"],
                                 link_map=edit["map_sha256"], observations=edit["observations"],
                                 function=entry(edit["rows"][LOCK], edit["function"]))
    return result


def run(args):
    fingerprint, jobs = relay_inputs.collect(args.experiment)
    args.out.mkdir()
    receipt = dict(status="checking", experiment_sha256=fingerprint, links={})
    path = args.out / "receipt.json"
    for key, data, link in jobs:
        print(key, len(link["rows"]), "wrappers", flush=True)
        result = report(link)
        result["proof"] = prove(args.out, key, joint(key, data, link))
        if args.controls:
            result["negative"] = controls(args.out, key, data, link)
        receipt["links"][key] = result
        save(path, receipt)
    require(relay_inputs.collect(args.experiment)[0] == fingerprint, "experiment changed during proofs")
    for key, record in receipt["links"].items():
        verify_replay(args.out, key, record["proof"])
    receipt["status"] = "checked"
    save(path, receipt)
    print("Checked", path, flush=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("experiment", type=Path, help="a trusted relay_inputs.py output directory")
    cli.add_argument("--out", type=Path, required=True, help="a new directory under the checkout")
    cli.add_argument("--controls", action="store_true", help="also require rejection of altered claims")
    args = cli.parse_args()
    args.out = args.out.resolve()
    if Path.cwd() != ROOT or not args.out.is_relative_to(ROOT) or args.out.exists():
        cli.error("run at the checkout root with a fresh output directory")
    try:
        run(args)
    except (KeyError, OSError, RuntimeError, ValueError, subprocess.SubprocessError) as e:
        cli.error(str(e))


if __name__ == "__main__":
    main()
