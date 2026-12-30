"""Make the per-definition comparison from the checked zlib build inventory."""

from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
import re

from read import invoke, sha256


def measure(unit):
    """Compare the unrelocated symbol ranges. A measurement gives no proof."""
    if unit["profile"] != "linux":
        return
    path = Path(unit["object"])
    data = path.read_bytes()
    if sha256(data) != unit["object_sha256"]:
        raise ValueError(f"object changed since inventory: {path}")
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
        index, start, size = functions[fn["function"]]
        name, offset, length = sections[index]
        if ((start, size) != (symbol["offset"], symbol["size"]) or size <= 0
                or start + size > length or offset + length > len(data)):
            raise ValueError(f"unexpected symbol range for {fn['function']} in {path}")
        pos = offset + start
        symbol.update(section=name, file_offset=pos, raw_sha256=sha256(data[pos:pos + size]))


def differences(rows, left, right):
    counts = Counter()
    for row in rows.values():
        if left not in row or right not in row:
            continue
        a, b = row[left]["symbol"], row[right]["symbol"]
        if not a or not b:
            counts["left" if a else "right" if b else "neither"] += 1
        elif a["size"] != b["size"]:
            counts["different_size"] += 1
        elif a["raw_sha256"] == b["raw_sha256"]:
            counts["same"] += 1
        else:
            counts["different_bytes"] += 1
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
        "**shared / static** pair before linking. A single value means the same",
        "observation for both compilations.", "",
        "- **body** means the checked instructions at this symbol meet the source contract.",
        "- **jump** also assumes a resolved slot containing the address of the checked callee.",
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
