"""Read the linked uv__free wrapper and connect both external calls to the imported C."""

from check import literal
from k1 import require
from read import invoke, sha256


def declaration(folder, row):
    data = (folder / "unit.i").read_bytes()
    require(sha256(data) == row["expansion_sha256"], "changed expansion")
    name = row["getter"].encode()
    lines = [line for line in data.splitlines() if name in line and b"extern int *" in line and b"(void)" in line]
    require(len(lines) == 1, "expected a unique errno declaration")
    line, = lines
    if row["profile"] == "linux":
        require(name == b"__errno_location" and b"__attribute__ ((__const__))" in line, "missing Linux const getter")
    else:
        require(name == b"_errno" and b"__dllimport__" in line and b"__const__" not in line, "unexpected _errno")
    return line.decode("ascii")


def lookup(image, windows):
    if not windows:
        return image.address("__errno_location@plt")
    table = invoke(["nm", "--defined-only", "-P", image.path]).splitlines()
    hits = [int(c[2], 16) for line in table if (c := line.split())[:2] == [b"__imp__errno", b"I"]]
    require(len(hits) == 1, "expected the unique _errno import slot")
    address, = hits
    sections = [flags for lo, hi, _, flags in image.sections if lo <= address and address + 8 <= hi]
    require(len(sections) == 1 and {b"ALLOC", b"LOAD", b"DATA"} <= sections[0], "unexpected _errno import section")
    return address


def measure(folder, row, image):
    windows = row["profile"] == "mingw"
    gcc = row["driver"] == "gcc"
    require(row["profile"] in ("linux", "mingw") and row["driver"] in ("gcc", "clang"), "unsupported build")
    require(image.identity()["sha256"] == row["binary"]["sha256"], "unexpected client")
    entry = image.address("uv__free")
    offset, data = image.block(entry, 42 if windows else 35 if gcc else 34, b"CODE")
    getter = lookup(image, windows)
    # Each offset is the first byte after the RIP-relative operand.
    # The Heather decoder checks the instruction boundaries and bytes.
    get = (14 if gcc else 17) if windows else 12
    call = 30 if windows else 27 if gcc else 26
    delta = int.from_bytes(data[get - 4:get], "little", signed=True)
    release = int.from_bytes(data[call - 4:call], "little", signed=True)
    require(entry + get + delta == getter, "wrong errno getter")
    require(entry + call + release == row["address"] + 24, "wrong free callback slot")
    return {"entry": entry, "offset": offset, "bytes": data.hex(), "getter": getter,
            "delta": delta, "relative": release, "declaration": declaration(folder, row),
            "handler": image.address("release")}


def certificate(key, row, *, edited=False):
    original = key
    free = row["free"]
    kind = row["driver"] + ("_win" if row["profile"] == "mingw" else "")
    if edited:
        kind += "_once" if row["profile"] == "mingw" else "_again"
        key += "_edited"
    code = literal(bytes.fromhex(free["bytes"]))
    form, site = f"{key}_form", f"{key}_site"
    args = f"Resize::Library::{original}, {form}, {site}"
    bound = "le_of_leb(Refl())"
    apart = f"Range::apart(_, _, {bound}, {bound})"
    clear = f"⟨{apart}, {apart}⟩"
    placed = f"⟨Refl(), Refl(), {clear}, {clear},\n            {apart}, {apart}, {apart}, {bound}, {bound}⟩"
    return [
        f"    fn {form} → Form {{ Form::mk(Build::{kind}, {free['delta'] % 2**64:#x}, "
        f"{free['relative'] % 2**64:#x}) }}",
        f"    fn {site} → Site {{ Site::mk({free['entry']:#x}, {free['getter']:#x}, {row['address']:#x}, {code}) }}",
        f"    theorem {key}_match: Match({form}, {site}) {{\n"
        f"        ⟨Refl(), Code::decoded({form}.code(), Refl(), λ _ _ => Refl(), λ _ _ => Refl()), Refl(), Refl()⟩\n    }}",
        f"    theorem {key}_restore: Certificate({args}) {{\n"
        f"        issue({args}, Resize::Library::{original}_proof, Refl(), {key}_match)\n    }}",
        f"    fn {key}_load → Example::Load {{ Example::Load::mk({form}, {site}, bv({free['handler']:#x}, 64)) }}",
        f"    theorem {key}_entry: Example::Test({key}_load) {{\n"
        f"        Example::exercise(Resize::Library::{original}, {key}_load, {key}_restore,\n            {placed})\n    }}",
    ]
