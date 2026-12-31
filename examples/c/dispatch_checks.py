"""Require a successful control for each altered claim, then one precise failure."""

from copy import deepcopy
from pathlib import Path

from dispatch_proof import IMPORTS
from field_checks import refuses
from k1 import check, require

HEADER = IMPORTS + """import examples::c::dispatch::relink;
import self::gcc_object;
import self::clang_object;
import self::comparison;

namespace C::Object::Dispatch {
"""


def claims(images):
    gcc, clang = images
    w = gcc["image"]["windows"][0]
    word = w["slots"][0] % 2**32
    grid = "Gcc::Array0::table"
    prefix = "Rel32::table(Gcc::Input::object, Gcc::Input::data, Gcc::Input::place, "
    pos = gcc["sites"][0]["within"]
    call = "Gcc::Client::call0"
    dest = gcc["sites"][0]["dest"]
    preset = next(i for i, t in enumerate(clang["image"]["windows"]) if t.get("preset") is not None)
    return {
        "override": ("evaluate(Source::Dispatch::Cases::program, Function::write, 109) = {}",
                     2**32 - 4047, 2**32 - 4095),
        "mask": ("Gcc::Mask::bits(1101, {}) = hit(Gcc::reference, 1101)", 2, 0),
        "preset": (f"Clang::Array{preset}::table.window.expected(10013) = Some({{}})",
                   2**32 - 4092, 2**32 - 4094),
        "word": (prefix + f"Grid::mk({grid}.window, {grid}.table, [{{}}])) = Some(true)", word, word + 1),
        "tail": ("bv(Clang::writeBody.pc, 64) + bv(Clang::Write::distance + {}, 64)"
                 " = bv(Clang::generalBody.pc, 64)", 0, 1),
        "symbol": (f"Rel32::request(clientObject, {pos}) = Some(Source::Dispatch::Cases::{{}}.id)",
                   "main", "caller"),
        "address": (f"Rel32::relocated({call}.pc, {{}}) = Some({call}.instruction)", dest, dest + 1),
        "stack": ("Gcc::Client::mapped.ends_by({}) = true", "Scalar::Space::stack.low", "Gcc::generalBody.pc"),
    }


def control_text(cases, index):
    items = [f"    theorem check_{name}: {pair[0].format(pair[index])} {{ Refl() }}"
             for name, pair in cases.items()]
    return HEADER + "\n\n".join(items) + "\n}\n"


def receipts(out, record, validate):
    """A replay of yesterday's proof must not certify different observations today."""
    mismatches = [
        (("builds", 0, "archive_sha256"), "changed Windows library"),
        (("builds", 0, "switch", "default"), "changed Windows switch selection"),
        (("clients", 0, "images", 0, "link", "rows"), "different table or relocation"),
        (("clients", 0, "images", 0, "sites", 0, "theorem"), "different client site or theorem"),
        (("clients", 0, "proof", "modules", "inputs"), "different dispatch obligations"),
        (("clients", 0, "proof", "wire_sha256"), "replayed file changed"),
    ]
    for path, expected in mismatches:
        test = deepcopy(record)
        item = test
        for field in path[:-1]:
            item = item[field]
        item[path[-1]] = None
        try:
            validate(out, test)
        except RuntimeError as exc:
            require(expected in str(exc), f"unexpected failure for {path}: {exc}")
        else:
            raise RuntimeError(f"receipt accepted with a different {path}")
    print("Rejected", len(mismatches), "stale receipts")
    return [path for path, _ in mismatches]


def controls(out, record):
    folder = Path(out) / "gcc"
    cases = claims(record["clients"][0]["images"])
    ok = folder / "controls.hthr"
    bad = folder / "rejected.hthr"
    require(not ok.exists() and not bad.exists(), "expected fresh dispatch controls")
    ok.write_text(control_text(cases, 1))
    check(ok, seconds=600)
    try:
        refuses(bad, control_text(cases, 2), tuple("check_" + k for k in cases))
    finally:
        if bad.exists():
            bad.replace(out / "rejected.txt")
    print("Rejected", ", ".join(cases))
    return list(cases)
