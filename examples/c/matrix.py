"""Compare two audit inventories for one target or render the zlib build matrix."""

import argparse
from collections import Counter, defaultdict
import csv
from itertools import combinations
import json
from pathlib import Path
import re

from read import invoke, sha256


def measure(unit, *, coff=False):
    """Compare the unrelocated symbol ranges. A measurement gives no proof."""
    if unit["profile"] != "linux" and not coff:
        return
    path = Path(unit["object"])
    data = path.read_bytes()
    if sha256(data) != unit["object_sha256"]:
        raise ValueError(f"object changed since inventory: {path}")
    if unit["profile"] == "mingw":
        import coff_ranges
        return coff_ranges.measure(unit, data)
    dump = invoke(["readelf", "-W", "-S", "-s", path]).decode()
    # Section-relative symbol values apply to these relocatable objects.
    # Require executable sections with a zero address and cross-check nm.
    sections = {}
    functions = {}
    for line in dump.splitlines():
        section = re.match(r"^\s*\[\s*(\d+)\]\s+(.*)", line)
        if section:
            parts = section[2].split()
            if len(parts) == 10 and parts[1] == "PROGBITS" and "X" in parts[6] and int(parts[2], 16) == 0:
                sections[section[1]] = (parts[0], int(parts[3], 16), int(parts[4], 16))
        else:
            parts = line.split()
            if len(parts) == 8 and parts[3] == "FUNC" and parts[6] in sections:
                functions[parts[7]] = (parts[6], int(parts[1], 16), int(parts[2], 0))
    for fn in unit["definitions"]:
        symbol = fn["symbol"]
        if symbol is None:
            continue
        if fn["function"] not in functions:
            # A text symbol without a matching FUNC range supplies a
            # name, not an extent. Never borrow the next symbol's start.
            continue
        index, start, size = functions[fn["function"]]
        name, offset, length = sections[index]
        if size == 0 and not symbol["size"]:
            continue
        if ((start, size) != (symbol["offset"], symbol["size"])
                or start + size > length or offset + length > len(data)):
            raise ValueError(f"unexpected symbol range for {fn['function']} in {path}")
        pos = offset + start
        symbol.update(section=name, file_offset=pos, basis="ELF", raw_sha256=sha256(data[pos:pos + size]))


def classify(a, b):
    if not a or not b:
        return "left" if a else "right" if b else "neither"
    if "raw_sha256" not in a:
        return "no_left_range" if "raw_sha256" in b else "neither_range"
    if "raw_sha256" not in b:
        return "no_right_range"
    if a["size"] != b["size"]:
        return "different_size"
    return "same" if a["raw_sha256"] == b["raw_sha256"] else "different_bytes"


def differences(rows, left, right):
    counts = Counter()
    for row in rows.values():
        if left not in row or right not in row:
            continue
        counts[classify(row[left]["symbol"], row[right]["symbol"])] += 1
    return [counts[k] for k in ("same", "different_bytes", "different_size", "left", "right", "neither")]


def cell(fn, labels):
    if fn is None:
        return "absent"
    if fn["symbol"] is None:
        return "—"
    symbol = fn["symbol"]
    size = str(symbol["size"] or "yes") + labels.get(symbol.get("raw_sha256"), "")
    if "certificate" not in fn:
        return size
    label = "jump" if fn["certificate"]["kind"] == "resolved jump" else "body"
    return f"**{label}**" if size == "yes" else f"**{label} {size}**"


def observation(fn):
    if fn.get("certificate", {}).get("kind") == "literal body":
        return "Proved the returned pointer and terminated string after relocation"
    if fn.get("certificate", {}).get("kind") == "record body":
        if fn["function"] == "gzbuffer":
            return "Proved the status and the four-byte write on success. Failure leaves memory unchanged"
        if fn["function"] == "gztell64":
            return "Proved for a null or valid handle and a defined signed sum when evaluated"
        return "Proved for a null or valid state handle"
    if "certificate" in fn:
        return "Proved under the call conditions"
    if "mode" in fn:
        return "Candidate for the " + fn["mode"] + " reader"
    if "outside" not in fn:
        return "Graph only"
    reason = re.sub(r"^byte \d+ \((\w+)\): ", r"\1 ", fn["outside"])
    for form, place in (("FunctionDecl", "result"), ("ParmVarDecl", "parameter"),
                        ("VarDecl", "local"), ("FieldDecl", "field")):
        reason = reason.replace(form + " expected an unsigned integer, found ", place + " ")
    return reason.replace("|", "\\|").replace("\n", " ")


def compare(units):
    groups = {}
    rows = defaultdict(dict)
    for u in units:
        group = u["group"]
        groups[group] = (u["build"]["version"], u["std"])
        for fn in u["definitions"]:
            row = rows[Path(u["source"]).name, fn["function"]]
            if group in row:
                raise ValueError("duplicate definition in a build variant")
            row[group] = fn

    builds = [group.removesuffix(" shared") for group in groups if group.endswith(" shared")]

    def label(group):
        build, *kind = group.split()
        name = {"clang_interposition": "Clang SI", "clang": "Clang", "mingw": "MinGW"}.get(build)
        if not name:
            version = groups[build + " shared"][0]
            major = re.search(r"\b(\d+)\.\d+\.\d+\b", version)
            name = "GCC " + major[1] if major else build
        return " ".join([name, *kind])

    def where(names):
        if set(names) == {g for g in groups if not g.startswith("mingw ")}:
            return "Linux"
        if set(names) == {"mingw static", "mingw shared"}:
            return "MinGW"
        return ", ".join(map(label, names))

    total = sum(len(row) for row in rows.values())
    checked = sum("certificate" in fn for row in rows.values() for fn in row.values())
    proved = sum(any("certificate" in fn for fn in row.values()) for row in rows.values())
    lines = [
        "# Which zlib 1.3.2 functions were checked?", "",
        f"Heather checked **{checked:,} of {total:,}** build-specific cases, covering",
        f"**{proved} of {len(rows)}** distinct file and function pairs. Each row starts with",
        "a C definition in a library translation unit. Each column gives the",
        "**shared / static** pair. Sizes refer to the unlinked object. A single value means the same",
        "observation for both compilations.", "",
        "- **body** means the checked instructions at this symbol meet the source contract.",
        "- **jump** also assumes a resolved slot containing the address of the checked callee.",
        "- For `zlibVersion` the proof checks the relocation and the linked instruction",
        "  and string bytes observed in the shared library or statically linked caller.",
        "- A number gives the ELF symbol size in bytes. Letters after equal sizes",
        "  distinguish different bytes in that row. *yes* means a COFF symbol exists",
        "  without a size field. Neither observation alone establishes correctness.",
        "- An em dash means no text symbol had this name. *absent* means that build",
        "  didn't have this C definition. Neither indicates a compiler error.",
        "- The last column gives the first reason the importer stopped. A type in quotes",
        "  needs support beyond the current unsigned fragment. More obstacles may follow.", "",
        "The proof assumes correct preprocessing, the declared type environment, the",
        "specified calling convention, loaded bytes and execution rights. Each proof",
        "covers every input allowed by its call contract. Three functions share",
        "a record reader and a separate layout probe. Only read mode requires",
        "`past` for `gzeof`. For `gztell64` both modes require `past` and `pos`.",
        "When `past` is zero, `skip` must be initialized and `pos + skip` must fit",
        "a signed 64-bit integer. `gzbuffer` needs a readable size in both modes,",
        "and write access to `want` only if the request succeeds.",
        "There is no claim about the rest of zlib, the loader or general compiler correctness.", "",
        "## Builds", "",
        "CMake Release on x86-64. Each driver builds both the shared and static target.",
    ]
    if "clang_interposition shared" in groups:
        lines.append("Clang SI adds `-fsemantic-interposition`.")
    lines.append("")
    for group, (version, std) in groups.items():
        if group.endswith(" shared"):
            lines.append(f"- {label(group).removesuffix(' shared')} used `{version}` in `{std}` mode.")
    lines.extend(["", "Regenerate with `examples/c/zlib_audit.py`. The accompanying local",
                  "`inventory.json` records the commands, hashes, ranges and full diagnostics.",
                  "", "## How often does the compiler change the bytes?", "",
                  "Each row compares shared Linux builds on the definitions both contain.",
                  "The first three counts require a same-named symbol on both sides.",
                  "The other counts show where a symbol of that name exists. We compare",
                  "SHA-256 digests of raw ELF symbol ranges **before relocation**. Equal",
                  "bytes can still refer to different data or callees. Different bytes",
                  "can implement the same contract. The proof columns below are independent",
                  "of this comparison.", "",
                  "| Left | Right | Same bytes | Same size, different bytes | Different sizes | Left only | Right only | Neither |",
                  "| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |"])
    for a, b in combinations([build for build in builds if build != "mingw"], 2):
        counts = differences(rows, a + " shared", b + " shared")
        lines.append("| " + " | ".join([label(a), label(b), *map(str, counts)]) + " |")
    lines.extend(["", "## By definition", ""])
    columns = ["File", "Definition", *map(label, builds), "Proof or first obstacle"]
    lines.append("| " + " | ".join(columns) + " |")
    lines.append("| " + " | ".join(["---"] * len(columns)) + " |")
    for (unit, name), row in sorted(rows.items()):
        notes = defaultdict(list)
        for group, fn in row.items():
            notes[observation(fn)].append(group)
        why = next(iter(notes)) if len(notes) == 1 else ". ".join(
            f"{note} ({where(names)})" for note, names in notes.items())
        sizes = defaultdict(dict)
        for fn in row.values():
            symbol = fn["symbol"]
            if symbol and "raw_sha256" in symbol:
                sizes[symbol["size"]][symbol["raw_sha256"]] = None
        labels = {digest: chr(ord("a") + i) for values in sizes.values() if len(values) > 1
                  for i, digest in enumerate(values)}
        cells = []
        for build in builds:
            shared, static = (cell(row.get(build + kind), labels) for kind in (" shared", " static"))
            cells.append(shared if shared == static else shared + " / " + static)
        fields = [unit, f"`{name}`", *cells, why]
        lines.append("| " + " | ".join(fields) + " |")
    return "\n".join(lines) + "\n"


def indexed(units, group=None):
    """Join different compilers by path and spelling only within the same source revision."""
    groups = {u["group"] for u in units}
    if (group is None and len(groups) != 1) or (group is not None and group not in groups):
        raise ValueError(f"choose one build group from {sorted(groups)}")
    result = {}
    for u in units:
        if group is not None and u["group"] != group:
            continue
        key = u["source"]
        if u.get("profile") not in ("linux", "mingw") or "unparsed" in u or "unavailable" in u:
            raise ValueError(f"expected a parsed Linux or MinGW build with objects, see inventory entry {u['entry']}")
        if key in result:
            raise ValueError(f"multiple commands for {key} in the same build group")
        measure(u, coff=True)
        if sha256(Path(key).read_bytes()) != u["source_sha256"]:
            raise ValueError(f"source changed since inventory: {key}")
        definitions = {fn["function"]: fn for fn in u["definitions"]}
        if len(definitions) != len(u["definitions"]):
            raise ValueError(f"duplicate function in {key}")
        result[key] = u, definitions
    return result


def paired(left, right, dest):
    """Report unpaired definitions separately. Equal object bytes can have different relocations."""
    from audit import status

    profiles = {u["profile"] for side in (left, right) for u, _ in side.values()}
    if len(profiles) != 1:
        raise ValueError("compare two builds for the same target")

    keys = ["status", "basis", "size", "raw_sha256", "isolated_definition_sha256"]

    def case(fn):
        if fn is None:
            return [""] * len(keys)
        sym = fn.get("symbol") or {}
        return [status(fn), sym.get("basis"), sym.get("size") if "basis" in sym else None,
                sym.get("raw_sha256"), fn.get("attempt", {}).get("definition_sha256")]

    table = [["source", "function", "symbol_comparison", *["left_" + k for k in keys], *["right_" + k for k in keys]]]
    counts = Counter()
    for source in sorted(left.keys() | right.keys()):
        a, fns = left.get(source, (None, {}))
        b, other = right.get(source, (None, {}))
        if a and b and a["source_sha256"] != b["source_sha256"]:
            raise ValueError(f"different source revisions for {source}")
        for name in sorted(fns.keys() | other.keys()):
            f, g = fns.get(name), other.get(name)
            if f is None or g is None:
                kind = "no_left_definition" if f is None else "no_right_definition"
            else:
                kind = classify(f["symbol"], g["symbol"])
            table.append([source, name, kind, *case(f), *case(g)])
            counts[kind] += 1
    with dest.open("x", newline="") as fp:
        csv.writer(fp).writerows(table)
    return counts


def main():
    cli = argparse.ArgumentParser(description="Compare unrelocated bytes of two Linux or two MinGW builds. "
                                  "Use trusted audit.py inventories with the original objects still on disk.")
    for side in ("left", "right"):
        cli.add_argument(side, type=Path, help="inventory.json")
        cli.add_argument("--" + side + "-group", help="select a build if an inventory has several")
    cli.add_argument("--out", type=Path, required=True, help="new CSV file")
    opt = cli.parse_args()
    try:
        left = indexed(json.loads(opt.left.read_bytes()), opt.left_group)
        right = indexed(json.loads(opt.right.read_bytes()), opt.right_group)
        print(json.dumps(paired(left, right, opt.out), sort_keys=True))
    except (ValueError, OSError) as exc:
        cli.error(str(exc))


if __name__ == "__main__":
    main()
