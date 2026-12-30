"""Check direct calls to the getter objects in enums.py.

Use trusted source and build directories. The external drivers supply the
expanded text and enum type probes. GNU objdump supplies the linked ranges.
The proofs check those text and byte selections, including the resolved
destination, against the complete getter object and both instruction paths.
"""

import argparse
import json
from pathlib import Path
import subprocess
import sys

from enum_interface import CALLERS, GETTER, load
from audit import symbols
import fields
import follow
from k1 import HERE, ROOT, check
from linked_image import Image
from read import Unsupported, sha256, source_text
import relay
from object_tables import leaf


def audit(dest, key, request, target):
    if "inventory" in request:
        return Path(request["inventory"])
    path = dest / key
    flags = (["--gcc-info", "--check-clang"] if key == "gcc" else
             ["--build-warnings"] if target == "mingw" else [])
    subprocess.run([sys.executable, HERE / "audit.py", request["database"], *flags,
                    "--prove-fields", "--out", path], check=True)
    return path / "inventory.json"


def framed(folder, request, key):
    """Bind CompCert's measured layout and stack-using getter to this object."""
    src, obj = Path(request["expanded"]), Path(request["object"])
    source, data = src.read_bytes(), obj.read_bytes()
    if (sha256(source) != request["input_sha256"] or
            sha256((folder / "ccomp-layout.i").read_bytes()) != request["probe_sha256"] or
            sha256((folder / "ccomp-layout.o").read_bytes()) != request["measurement_sha256"]):
        raise Unsupported("changed CompCert source or measurement")
    _, record = relay.read(src, GETTER)
    fn = {"function": GETTER, "symbol": symbols(obj)[GETTER], "definition": record["interval"]}
    (_, _, info), = fields.candidates({"definitions": [fn]}, source)
    if (info["record"], info["field"], info["result"]) != ("uv_handle_t", "type", "uv_handle_type"):
        raise Unsupported("the getter does not select the measured field")
    values = fn["attempt"]["values"] = request["values"]
    item = f"{key}::member"
    term = f"""
namespace C::{item} {{
{fields.declarations(fn, info, source)}

    fn getter → Field::Getter {{ Field::Getter::mk(input, spec, selected) }}

{leaf(GETTER, fn["symbol"]["offset"], "EnumTest::framed_code(selected.offset).bytes()")}

    theorem length_checked: instructions.len() = 21 {{ Refl() }}

    theorem checked: EnumTest::Verified(EnumTest::Provider::framed, getter, object, abi, {values}) {{
        EnumTest::Verified::mk(Refl(), Refl(), ⟨Refl(), Refl()⟩, present,
            Code::encoded([], EnumTest::framed_code(selected.offset), Refl()))
    }}
}}
"""
    entry = {**request, "object_sha256": sha256(data), "profile": "linux", "code_bytes": 21,
             "definition": record, "provider": "framed"}
    return fields.bodies("linux", data, [term], key), f"{item}::getter", item, entry


def pattern(target, compiler, short, cast):
    """Propose the observed family, size and offset after CALL. All three are checked in Heather."""
    if compiler == "ccomp" and target == "linux" and not short:
        return "compcert", 44, 26
    windows = target == "mingw"
    base = 8 if windows else 0
    abi = "Object::Target::" + ("windows" if windows else "sysv")
    if compiler == "gcc":
        cmp = (("byte_less" if cast else "byte_greater") if short else
               ("greater" if cast else "below"))
        form, size = f"gcc({abi}, EnumTest::Gcc::{cmp})", (21 if short else 18)
    elif compiler in ("clang", "clang_msvc", "clang_gnu", "clang_cl"):
        signed = compiler in ("clang_msvc", "clang_cl") or cast
        cmp = "byte_less" if short else ("greater" if signed else "higher")
        form, size = f"clang({abi}, EnumTest::Clang::{cmp})", (20 if short else 19)
    else:
        raise Unsupported(f"unsupported {compiler} profile on {target}")
    return form, size + base, 12 if windows else 8


def observe(image, target, compiler, short, name, entry):
    form, size, after = pattern(target, compiler, short, name == CALLERS[1])
    caller = relay.code(image, name, size)
    call = int.from_bytes(bytes.fromhex(caller["bytes"])[after - 4:after], "little", signed=True)
    if call < 0:
        raise Unsupported("this rule requires a forward call")
    callee = relay.code(image, GETTER, entry["code_bytes"])
    return {**image.identity(), "caller": caller, "getter": callee, "form": form, "call": call}


def terms(namespace, parts, name, kind, info, inner, proof):
    _, getter, item, entry = proof
    provider = entry.get("provider", "direct")
    signed = str(entry["values"][5] == 1).lower()
    certificate = f"{item}::checked"
    if provider == "direct":
        certificate = f"EnumTest::direct_getter(f := plan.getter, {certificate})"
    if kind not in ("signed_int", "unsigned_int", "unsigned_char"):
        raise Unsupported(f"unrecognized enum type {kind}")
    unsigned = kind == "unsigned_int" and name != CALLERS[1]
    example = int(not unsigned)
    return f"""
namespace C::{namespace} {{
{source_text("caller", parts[name])}
{source_text("tags", parts["enumeration"])}
{source_text("record", parts["declaration"])}
{source_text("prototype", parts["prototype"])}

    fn plan → EnumTest::Plan {{
        EnumTest::Plan::mk(EnumTest::Client::mk(b"{name}", Expanded::caller, {str(name == CALLERS[1]).lower()}),
            EnumTest::Header::mk(Expanded::tags, Expanded::record, Expanded::prototype),
            EnumTest::Compatible::{kind}, EnumTest::Form::{info["form"]}, {info["call"]},
            EnumTest::Provider::{provider}, {getter}, {signed})
    }}

    fn link → EnumTest::Link {{
        EnumTest::Link::mk(
            {relay.section(info["caller"])},
            {relay.section(info["getter"])})
    }}

    theorem linked: EnumTest::Evidence(plan, link, {inner}::object, {entry["values"]}) {{
        EnumTest::Evidence::mk({certificate}, Refl(), Refl(), Refl(), ⟨Refl(), Refl()⟩,
            Code::encoded([], plan.form.code(plan.call), Refl()), Refl(), Refl(), Refl())
    }}

    theorem tag: plan.header.value(plan.getter, plan.profile, b"UV_TIMER") = Some(13) {{ Refl() }}

    theorem constant: plan.header.compare_constant(plan.getter, plan.profile, b"UV_TIMER", 4294967295) = Some(1) {{
        rw(EnumTest::Header::compare_constant, tag);
        Refl()
    }}

    theorem example: plan.named(b"UV_TIMER", 4294967295) = Some({example}) {{ Refl() }}

    theorem runs: EnumTest::Example::Checks(plan, link, {str(unsigned).lower()}) {{
        EnumTest::Example::check(linked, ⟨Refl(), Refl(), Refl()⟩, ⟨Refl(), Refl()⟩)
    }}

    theorem timer: EnumTest::Example::Test(plan, link, 13, 4294967295, {example}) {{
        runs(13, 4294967295)
    }}
}}
"""


def add_group(folder, dest, code, rows, short):
    manifest = json.loads((folder / "inputs.json").read_bytes())
    hashes = json.loads((folder / "hashes.json").read_bytes())
    target = manifest["target"]
    getters = set(manifest["getters"])
    if target not in ("mingw", "linux") or getters not in ({"gcc", "clang"}, {"gcc", "clang", "ccomp"}):
        raise Unsupported(f"unexpected target or getter set in {folder}")
    allowed = [getters]
    if not short and target == "mingw":
        allowed.append(getters | {"clang_gnu", "clang_msvc", "clang_cl"})
    if set(manifest["callers"]) not in allowed:
        raise Unsupported(f"unexpected caller set in {folder}")
    inputs = {compiler: load(profile) for compiler, profile in manifest["callers"].items()}
    suffix = ".exe" if target == "mingw" else ""
    for tag, request in manifest["getters"].items():
        key = folder.name + "_" + tag
        if tag == "ccomp":
            proof = framed(folder, request, key)
        else:
            path = audit(dest, tag, request, target)
            proof = follow.load(path, GETTER, key)
        entry = proof[3]
        obj = Path(request["object"])
        if (entry["profile"] != target or hashes[str(obj)] != entry["object_sha256"]
                or sha256(obj.read_bytes()) != entry["object_sha256"]):
            raise Unsupported(f"getter object or target changed for {tag}")
        code.append(proof[0])
        group, selected = [], {}
        for compiler, profile in manifest["callers"].items():
            image = Image(folder / f"{compiler}-{tag}{suffix}", target)
            if hashes[str(image.path)] != sha256(image.payload):
                raise Unsupported(f"linked bytes changed in {image.path}")
            probe = folder / f"{compiler}-types"
            if (sha256(probe.with_suffix(".i").read_bytes()) != profile["probe_sha256"]
                    or sha256(probe.with_suffix(".o").read_bytes()) != profile["object_sha256"]):
                raise Unsupported(f"stale caller type probe {probe}")
            parts, source = inputs[compiler]
            for name in CALLERS:
                obs = observe(image, target, compiler, short, name, entry)
                ns = f"EnumCase{len(rows)}"
                code.append(terms(ns, parts, name, profile["profile"], obs, key, proof))
                rows.append({"mode": folder.name, "compiler": compiler, "getter": tag, "source": source, "name": name,
                             "measurement": profile, "entry": entry, "link": obs, "certificate": f"C::{ns}::linked",
                             "execution": f"C::{ns}::runs", "timer": f"C::{ns}::timer"})
                group.append(ns)
                selected[compiler, name] = ns
        for i, other in enumerate(group[1:], start=1):
            client = group[i % len(CALLERS)]
            code.append(f"""
theorem C::{other}::common: C::{other}::plan.getter = C::{group[0]}::plan.getter {{ Refl() }}
theorem C::{other}::header: C::{other}::plan.header = C::{group[0]}::plan.header {{ Refl() }}
""")
            if client != other:
                code.append(f"""
theorem C::{other}::source: C::{other}::plan.client = C::{client}::plan.client {{ Refl() }}
""")

        if ("clang_msvc", "above") in selected:
            a, b = [selected[k, "above"] for k in ("clang_gnu", "clang_msvc")]
            c, d = [selected[k, "above_as_int"] for k in ("clang_gnu", "clang_msvc")]
            code.append(f"""
namespace C::{key} {{
    theorem change: EnumTest::Example::Change({a}::plan, {a}::link, {b}::plan, {b}::link) {{
        ⟨Refl(), Refl(), Refl(), Refl(), Refl(), Refl(), Refl(), Refl(), {a}::runs, {b}::runs⟩
    }}

    theorem same_cast: {c}::link = {d}::link {{ Refl() }}
}}
""")


def verify(cases, out):
    out.mkdir(parents=True)
    code = ["import examples::c::enums::contrast;\n", follow.IMPORTS]
    rows = []
    for mode in ("default", "short"):
        add_group(cases / mode, out / mode, code, rows, mode == "short")
    src, wire = out / "clients.hthr", out / "clients.k1"
    src.write_text("".join(code))
    result = check(src, wire=wire, seconds=1200, arena_fuel=3_000_000_000)
    receipt = {"verification": result, "source_sha256": sha256(src.read_bytes()), "wire_sha256": sha256(wire.read_bytes()),
               "contract": "C::EnumTest::Evidence::run", "comparison": "C::EnumTest::same_register",
               "example": "C::EnumTest::Example::Checks", "clients": rows}
    (out / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(f"Checked {len(rows)} linked clients. See C::EnumTest::same_register.", flush=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("cases", type=Path, help="completed enums.py output")
    cli.add_argument("--out", type=Path, required=True, help="new proof directory")
    opt = cli.parse_args()
    if Path.cwd() != ROOT:
        cli.error("run from the Heather repository root")
    try:
        verify(opt.cases.resolve(), opt.out.resolve())
    except (OSError, ValueError, RuntimeError, KeyError, subprocess.CalledProcessError) as exc:
        cli.error(str(exc))


if __name__ == "__main__":
    main()
