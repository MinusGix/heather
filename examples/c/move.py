#!/usr/bin/env python3
"""Compare the libuv IPv6 suffix shift with three edits in fresh expanded inputs."""

import argparse
import json
from pathlib import Path

from field_checks import refuses
from k1 import ROOT, check, heather, require, verify_replay
import move_code
import move_links
from move_clients import run_builds, select
from read import sha256, source_text


IMPORTS = """import examples::c::move::segments;
import examples::c::object::linked;
import examples::c::move::witness;
import std::core::option;
import std::data::list::list;
import std::data::list::mem;
import std::data::list::window;
import x86::Thread::Image;
import x86::Thread::Fetch;
import x86::Thread::View::{ View };
import x86::Thread::Steps::{ Eventually };
"""
PLANS = {"loop": "loop", **{k: "move(Source::Shift::Length::" + k + ")" for k in ("gap", "count", "shorter")}}


def fragments(row):
    sections = {}
    for label, item in row["versions"].items():
        data = Path(item["expansion"]).read_bytes()
        require(sha256(data) == item["input_sha256"] and select(data) == item["ranges"], "stale expanded input")
        for field, span in item["ranges"].items():
            name = label if field == "suffix" else field
            actual = data[slice(*span)]
            require(sections.setdefault(name, actual) == actual, f"{name} changed across editions")
    return sections


def declarations(parts, names):
    text = [source_text(k, parts[k]) for k in ["declaration", "initialize", *names]]
    for label in names:
        text.append(f"""    fn {label}_text → Source::Shift::Input {{
        Source::Shift::Input::mk(Expanded::declaration, Expanded::initialize, Expanded::{label})
    }}

    theorem {label}_parsed: {label}_text.read() = Some(Source::Shift::Plan::{PLANS[label]}) {{ Refl() }}""")
    return "\n\n".join(text)


def proposal(rows):
    text = [IMPORTS]
    for i, row in enumerate(rows):
        parts = fragments(row)
        text.append(f"namespace C::Store::Shift::Build{i} {{")
        text.append(declarations(parts, PLANS))
        text.append("""    fn group → Fragments { Fragments::mk(loop_text, gap_text, count_text, shorter_text) }

    theorem checked: Read(group) { Read::mk(loop_parsed, gap_parsed, count_parsed, shorter_parsed) }

    theorem result(
        { space: Space }, { base: Address }, { a, g, n: ℕ }, { mem: Cells },
        e: Entry(space, base, a, g, n, mem),
    ): Comparison(group, space, offset(base, a), g, n, mem) {
        compare(checked, e)
    }

    theorem example: ¬Same(compare(checked, Witness::entry).out, compare(checked, Witness::entry).count) {
        Witness::erased(checked)
    }
""")
        text.append(move_code.theorem(row))
        text.append("}\n")
    return "\n\n".join(text)


def prove(out, rows):
    proposed = proposal(rows)
    path = out / "shift.hthr"
    wire = path.with_suffix(".k1")
    path.write_text(proposed)
    heather("fmt", "--write", "--quiet", path, seconds=300)
    checked = check(path, wire=wire, seconds=900, arena_fuel=3_000_000_000)
    for i, row in enumerate(rows):
        row["theorem"] = f"C::Store::Shift::Build{i}::result"
        row["window"]["theorem"] = f"C::Store::Shift::Build{i}::run"
        row["window"]["guarded"] = f"C::Store::Shift::Build{i}::guarded"
        for item in row["links"]:
            item["theorem"] = f"C::Store::Shift::Build{i}::with_{item['caller']}"
    return {**checked, "proposal_sha256": sha256(proposed.encode()), "sha256": sha256(path.read_bytes()),
            "wire_sha256": sha256(wire.read_bytes())}


def controls(out, row):
    out.mkdir()
    terms = fragments(row)
    tests = [
        ("array", "loop", "declaration", b"unsigned char", b"unsigned short"),
        ("literal", "loop", "initialize", b"'\\0'", b"'\\ 0'"),
        ("bound", "loop", "loop", b"i <= n", b"i < n"),
        ("source", "loop", "loop", b"n - i", b"i - n"),
        ("destination", "loop", "loop", b"endp[- i]", b"endp[i]"),
        ("transfer", "gap", "gap", b"memmove", b"memcpy"),
        ("clearing", "gap", "gap", b"(endp - tp)", b"(n)"),
        ("shorter", "shorter", "shorter", b"n < endp", b"n > endp"),
    ]
    for key, label, field, before, after in tests:
        changed = {**terms, field: terms[field].replace(before, after, 1)}
        require(changed != terms, f"no {key} control in this input")
        text = IMPORTS + "namespace C::Store::Shift::Control {\n" + declarations(changed, [label]) + "\n}\n"
        refuses(out / (key + ".hthr"), text, label + "_parsed")
    print("Rejected", len(tests), "changes to the C input", flush=True)
    return [case[0] for case in tests]


def run(cfg):
    cfg.out.mkdir(parents=True)
    path = cfg.out / "receipt.json"
    report = {"status": "unchecked"}

    def save():
        path.write_text(json.dumps(report, indent=2) + "\n")

    save()
    run_builds(cfg, report)
    save()
    rows = report["providers"]
    require(len({row["source_sha256"] for row in rows}) == 1, "compilers used different source files")
    for row in rows:
        row["window"] = move_code.locate(row)
        row["links"] = move_links.collect(row, move_code.member(row), report["clients"])
    report["proof"] = prove(cfg.out, rows)
    if cfg.controls:
        report["refused"] = controls(cfg.out / "controls", rows[0])
        report["refused"] += move_code.negative(cfg.out / "controls", rows, IMPORTS)
    require(sha256(proposal(rows).encode()) == report["proof"]["proposal_sha256"], "proposal changed")
    verify_replay(cfg.out, "shift", report["proof"])
    report["status"] = "checked"
    save()
    print(len(report["clients"]), "links,", sum(c["calls"] for c in report["clients"]), "calls,",
          sum(c["changes"] for c in report["clients"]), "differences with count", flush=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("libuv", type=Path, help="trusted source tree")
    cli.add_argument("build", type=Path, help="matching libuv.py --prove output")
    cli.add_argument("--out", type=Path, required=True, help="new directory")
    cli.add_argument("--windows", action="store_true", help="use Windows builds and run under Wine")
    cli.add_argument("--sysroot", type=Path, help="MinGW sysroot for Windows Clang")
    cli.add_argument("--controls", action="store_true", help="also require rejection of source and object changes")
    cfg = cli.parse_args()
    cfg.out = cfg.out.resolve()
    cfg.build = cfg.build.resolve()
    if cfg.out.exists() or not cfg.out.is_relative_to(ROOT):
        cli.error("use a new output directory under the Heather checkout")
    if cfg.windows != bool(cfg.sysroot):
        cli.error("pass --windows and --sysroot together")
    run(cfg)


if __name__ == "__main__":
    main()
