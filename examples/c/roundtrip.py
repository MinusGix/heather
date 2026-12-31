"""Connect each linked timer caller to its pair of object certificates.

Keep the exact C expansion, both extracted symbol bodies, and the
linked caller with both direct branches. A proved service statement
specializes the return and argument registers to each concrete ABI.
"""

from copy import deepcopy
import json
from pathlib import Path

from field_checks import refuses
from k1 import check, heather, require, verify_replay
from read import sha256, source_text
from relay import section

CALLER = "set_and_get"
WRITE = "uv_timer_set_repeat"
READ = "uv_timer_get_repeat"

IMPORTS = """import self::updates;
import examples::c::roundtrip::run;
import x86::Thread::Steps::{ Eventually };
import x86::Thread::View::{ View };
import x86::Thread::Encoded;
import x86::Thread::Fetch;
import x86::Thread::Image;
import x86::Thread::Shows;
"""


def members(updates):
    result = {}
    for build in updates["builds"].values():
        for unit in build["units"]:
            for index, store in enumerate(unit["assignments"]):
                if store["name"] != WRITE:
                    continue
                getter, = (g for g in store["getters"] if g["function"] == READ)
                key = unit["id"]
                require(key not in result and store["width"] == "wide" and "literal" not in store,
                        "expected an assignment of the wide argument")
                result[key] = dict(path="Object::Frame::" + key, base=store["theorem"].rsplit("::", 1)[0],
                                   index=index, store=store["measurement"]["values"], getter=getter["attempt"]["values"],
                                   item=getter["theorem"].rsplit("::", 1)[0])
    return result


def body(client, info):
    source = info["wrappers"][client["caller"]]
    raw = Path(source["source"]).read_bytes()
    expanded = raw[slice(*source["span"])]
    require(sha256(raw) == source["files"][source["source"]]
            and sha256(expanded) == source["body_sha256"], "caller expansion changed")
    file = Path(client["image"]).read_bytes()
    require(sha256(file) == client["sha256"], "linked image changed")
    for key in ("start", "inner", "outer"):
        row = client[key]
        expected = bytes.fromhex(row["bytes"])
        offset = row["offset"]
        require(offset >= 0 and file[offset:offset + len(expected)] == expected and expected, "linked bytes changed")
    return expanded


def claim(row, expanded, pair, units, *, service=True):
    name = "_".join(row[k] for k in ("caller", "writer", "reader"))
    a, b = units[pair["writer"]], units[pair["reader"]]
    base, left, right = a["base"], a["path"], b["path"]
    form, first, last = row["form"], row["call"], row["jump"]
    result = f"""namespace C::Roundtrip::Calls::{name} {{
{source_text("body", expanded)}

    fn plan → Plan {{
        Plan::mk(Form::{form}, {first}, {last}, Relay::Caller::mk(b"{CALLER}", Expanded::body),
            b"{WRITE}", b"{READ}", {base}::spec.record, {base}::spec.field,
            Source::Update::Width::wide, {base}::slot, {base}::input, {b['item']}::input,
            {left}::Entry{a['index']}::code)
    }}

    fn image → Relay::Link {{
        Relay::Link::mk(
            {section(row["start"])},
            {section(row["inner"])},
            {section(row["outer"])})
    }}

    theorem checked: Evidence(plan, image, {left}::object, {right}::object, {a["store"]}, {b["getter"]}) {{
        Evidence::mk({pair["theorem"]}, Refl(), (),
            Code::encoded([], code(Form::{form}, {first}, {last}), Refl()),
            Refl(), Refl(), Refl(), Refl(), Refl())
    }}"""
    if service:
        reg = "rsi" if form == "sysv" else "rdx"
        result += f"""

    theorem service(
        own: Rights, sound: Rights::Sound(own), v: View, bias: Linear,
        linked: Relay::Loaded(image, own, bias, v), h: Input(plan, own, v),
    ): Eventually(own, λ w => w.gpr.rax = v.gpr.{reg} ∧ Answer(plan, own, v, h, w), v) {{
        Eventually::weaken(checked.run(own, sound, v, bias, linked, h),
            λ w done => ⟨done.result.trans(h.given.symm), done⟩)
    }}"""
    return result + "\n}\n"


def negative(out, row, expanded, pair, units):
    """Keep the positive object proofs. Change one observation at a time."""
    def wrong(label, edited, source):
        require(edited != row or source != expanded, "unchanged test input")
        text = IMPORTS + "\n" + claim(edited, source, pair, units, service=False)
        refuses(out / (label + ".hthr"), text, "checked", marker="Refl()")

    wrong("argument", row, expanded.replace(b", value);", b", 0);"))
    other = deepcopy(row)
    other["outer"]["address"] += 1
    wrong("destination", other, expanded)
    edit = deepcopy(row)
    # Change one bit in the MOV that should put the saved pointer back
    # in the first argument register. Leave both targets untouched.
    start = bytearray.fromhex(edit["start"]["bytes"])
    start[(9 if edit["form"] == "sysv" else 13) + 2] ^= 8
    edit["start"]["bytes"] = start.hex()
    wrong("register", edit, expanded)
    print("Rejected a zero argument, a shifted getter and a changed register", flush=True)


def prove(out, report, controls):
    receipt = Path(report["receipt"])
    raw = receipt.read_bytes()
    require(sha256(raw) == report["receipt_sha256"], "the updates receipt changed")
    updates = json.loads(raw)
    verify_replay(receipt.parent, "updates", updates["proof"])
    path = out / "calls.hthr"
    previous = receipt.with_name("updates.hthr").read_bytes()
    require(sha256(previous) == updates["proof"]["sha256"], "the updates proof changed")
    path.with_name("updates.hthr").write_bytes(previous)
    units = members(updates)
    claims, results = [IMPORTS], {}
    for row in report["clients"]:
        pair, = (p for p in updates["pairs"] if p["theorem"] == row["theorem"])
        require(row["inner"]["function"] == pair["setter"] == WRITE
                and row["outer"]["function"] == pair["getter"] == READ
                and row["start"]["function"] == CALLER, "wrong caller or callees")
        source = body(row, report)
        claims.append(claim(row, source, pair, units))
        name = "_".join(row[k] for k in ("caller", "writer", "reader"))
        require(name not in results, "duplicate combination")
        results[name] = "C::Roundtrip::Calls::" + name + "::service"
    require(len(results) == 8, "expected eight callers")
    path.write_text("\n".join(claims))
    heather("fmt", "--write", "--quiet", path, seconds=600)
    wire = path.with_suffix(".k1")
    result = check(path, wire=wire, seconds=1800, arena_fuel=3_000_000_000)
    if controls:
        negative(out, row, source, pair, units)
    return dict(**result, services=results, sha256=sha256(path.read_bytes()), wire_sha256=sha256(wire.read_bytes()),
                updates_sha256=sha256(previous))
