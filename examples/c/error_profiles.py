#!/usr/bin/env python3
"""Compare the two target-specific libuv error functions at actual call sites."""

import argparse
import json
from pathlib import Path
import subprocess

import dispatch
from dispatch_source import MAIN
from k1 import ROOT, check, heather, require, verify_replay
from read import sha256
from scalar_link import load, observe

HEADER = """import examples::c::dispatch::profiles;
import self::comparison;
import self::gcc_object;
import self::clang_object;
import self::linux_calls;
import std::tactic::bv_decide;
import std::data::list::list;

namespace C::Object::Dispatch::Profiles {"""


def sites(root):
    units, source = load(root / "scalar")
    folder = root / "integer_calls"
    record = json.loads((folder / "calls.json").read_bytes())
    require(record["receipt_sha256"] == source, "Linux calls from a different audit")
    verify_replay(folder, "calls", record["proof"])
    result = []
    index = 0
    for r in record["images"]:
        unit = units[r["unit"]]
        require(unit["abi"] == "sysv", "expected Linux images")
        image = observe(unit, Path(r["image"]))
        require(image["sha256"] == r["sha256"], "different Linux executable")
        for actual, saved in zip(image["sites"], r["sites"], strict=True):
            route = f"C::Object::Scalar::Route{index}"
            require(dict(actual, linked=route + "::linked") == saved, "different Linux call")
            if actual["name"] == MAIN:
                entry = "Scalar::" + actual["theorem"].removesuffix("::accepted")
                result.append(dict(route=route.removeprefix("C::Object::"), entry=entry, pc=actual["pc"],
                                   image=r["sha256"], unit=r["unit"], client=r["client"]))
            index += 1
    require(len(set(s["entry"] for s in result)) == 2, "expected both Linux providers")
    return result


def windows(label):
    src = f"Source::Dispatch::{label}"
    return f"""    theorem on{label}: Targets({src}::file, 4094) {{
        targets(4094, {src}::parsed, Refl(), Refl())
    }}

    theorem changes{label}: Wrappers({src}::file, 109, 232) {{
        wrappers(109, 232, 4294963249, {src}::parsed, Refl(), Refl(), Refl())
    }}"""


def generate(rows, client):
    parts = [HEADER, windows("Gcc"), windows("Clang")]
    entries = {}
    pairs = []
    for i, linux in enumerate(rows):
        s, r = linux["entry"], linux["route"]
        if s not in entries:
            law = f"onLinux{i}"
            entries[s] = law
            parts.append(f"""    theorem {law}: Unix({s}::input) {{
        unix({s}::total, λ x y => by bv_decide)
    }}""")
        parts.append(f"""    theorem live{i}: Linux::Runs({s}::input, {r}::site, {s}::features) {{
        Linux::reaches({r}::linked, Scalar::Placed::mk(Refl(), Refl(), le_of_leb(Refl()), le_of_leb(Refl())))
    }}""")
        for image, side in zip(client["images"], ("before", "after"), strict=True):
            for j, call in enumerate(image["sites"]):
                if call["name"] != MAIN:
                    continue
                label = image["label"]
                test = f"check{len(pairs)}"
                invoke = f"{side}{j}"
                pairs.append(dict(linux=i, windows=label, site=j, theorem="C::Object::Dispatch::Profiles::" + test))
                parts.append(f"""    theorem {test}: Agreement({s}::input, {r}::site, {s}::features, {invoke}, 4094) {{
        agreement({invoke}, {entries[s]}, on{label}, live{i}, {label}::Client::returns{j})
    }}""")
    require(pairs, "no common call sites")
    return "\n\n".join(parts) + "\n}\n", pairs


def prove(out, linux, win, client, rows):
    name = client["name"]
    folder = out / name
    folder.mkdir()
    for key, expected in client["proof"]["modules"].items():
        file = key + ".hthr"
        data = (win / name / file).read_bytes()
        require(sha256(data) == expected, "different Windows proof")
        (folder / file).write_bytes(data)
    calls = (linux / "integer_calls/calls.hthr").read_bytes()
    (folder / "linux_calls.hthr").write_bytes(calls)
    text, pairs = generate(rows, client)
    path, wire = folder / "difference.hthr", folder / "difference.k1"
    path.write_text(text)
    heather("fmt", "--write", "--quiet", path)
    proof = check(path, wire=wire, seconds=2400, arena_fuel=3_000_000_000)
    proof.update(certificate_sha256=sha256(path.read_bytes()), wire_sha256=sha256(wire.read_bytes()),
                 modules={p.stem: sha256(p.read_bytes()) for p in folder.glob("*.hthr")})
    verify_replay(folder, "difference", proof)
    print(name, len(pairs), "pairs of Linux and Windows sites")
    return dict(name=name, pairs=pairs, proof=proof)


def checked(path, linux, win):
    """Require the profile proof to contain those same per-target certificates."""
    rows = sites(linux)
    record = json.loads(path.read_bytes())
    data = win.read_bytes()
    require(record["linux"] == rows and record["windows_sha256"] == sha256(data), "different target evidence")
    report = json.loads(data)
    total = 0
    proofs = {}
    for client, result in zip(report["clients"], record["results"], strict=True):
        name = client["name"]
        folder = path.parent / name
        proof = result["proof"]
        proofs[name] = verify_replay(folder, "difference", proof)
        same = dict(client["proof"]["modules"], difference=proof["certificate_sha256"],
                    linux_calls=sha256((linux / "integer_calls/calls.hthr").read_bytes()))
        require(name == result["name"] and same == proof["modules"] == dispatch.saved(folder, same),
                "comparison did not use the same proofs")
        _, pairs = generate(rows, client)
        require(pairs == result["pairs"], "different pairs of calls")
        total += len(pairs)
    require(total > 0, "no comparisons")
    return report, total, proofs


def compare(linux, windows, out):
    require(Path.cwd() == ROOT, "run in the Heather checkout")
    rows = sites(linux)
    win = windows / "dispatch"
    data = (win / "dispatch.json").read_bytes()
    record = json.loads(data)
    dispatch.checked(win, record)
    out.mkdir(parents=True)
    results = [prove(out, linux, win, c, rows) for c in record["clients"]]
    summary = dict(linux=rows, windows_sha256=sha256(data), results=results)
    path = out / "profiles.json"
    path.write_text(json.dumps(summary, indent=2) + "\n")
    _, total, _ = checked(path, linux, win / "dispatch.json")
    print(total, "pairs agree exactly for nonpositive words and 4094")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("linux", type=Path, help="Linux directory with scalar and integer_calls proofs")
    cli.add_argument("windows", type=Path, help="Windows directory with dispatch proofs")
    cli.add_argument("--out", required=True, type=Path)
    opt = cli.parse_args()
    try:
        compare(opt.linux, opt.windows, opt.out)
    except (KeyError, ValueError, RuntimeError, OSError, subprocess.SubprocessError) as exc:
        cli.error(str(exc))


if __name__ == "__main__":
    main()
