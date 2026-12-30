"""Make the per-definition comparison from the checked zlib build inventory."""

from collections import defaultdict
from pathlib import Path
import re


def cell(fn):
    if fn is None:
        return "absent"
    if fn["symbol"] is None:
        return "—"
    size = str(fn["symbol"]["size"] or "yes")
    if "certificate" not in fn:
        return size
    label = "jump" if fn["certificate"]["kind"] == "resolved jump" else "body"
    return f"**{label}**" if size == "yes" else f"**{label} {size}**"


def observation(fn):
    if fn.get("certificate", {}).get("kind") == "record body":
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

    def label(group):
        return group.replace("clang_interposition", "Clang SI").replace("clang", "Clang").replace(
            "gcc", "GCC").replace("mingw", "MinGW")

    total = sum(len(row) for row in rows.values())
    checked = sum("certificate" in fn for row in rows.values() for fn in row.values())
    proved = sum(any("certificate" in fn for fn in row.values()) for row in rows.values())
    lines = [
        "# Which zlib 1.3.2 functions were checked?", "",
        f"Heather checked **{checked} of {total}** build-specific cases, covering",
        f"**{proved} of {len(rows)}** distinct file and function pairs. Each row starts with",
        "a C definition in a library translation unit. Columns refer to the objects",
        "used for each target, before archiving or linking.", "",
        "- **body** means the checked instructions at this symbol meet the source contract.",
        "- **jump** also assumes a resolved slot containing the address of the checked callee.",
        "- A number gives the ELF symbol size in bytes. *yes* means a COFF symbol exists",
        "  without a size field. Neither observation alone establishes correctness.",
        "- An em dash means no text symbol had this name. *absent* means that build",
        "  didn't have this C definition. Neither indicates a compiler error.",
        "- The last column gives the first reason the importer stopped. A type in quotes",
        "  needs support beyond the current unsigned fragment. More obstacles may follow.", "",
        "The proof assumes correct preprocessing, the declared type environment, the",
        "specified calling convention, loaded bytes and execution rights. Each proof",
        "covers every input allowed by its call contract. `gzeof` uses the record",
        "reader and a separate layout probe. Only read mode requires a value of `past`.",
        "It makes no claim about the rest of zlib, the loader or general compiler correctness.", "",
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
                  "", "## By definition", ""])
    columns = ["File", "Definition", *map(label, groups), "Proof or first obstacle"]
    lines.append("| " + " | ".join(columns) + " |")
    lines.append("| " + " | ".join(["---"] * len(columns)) + " |")
    for (unit, name), row in sorted(rows.items()):
        notes = defaultdict(list)
        for group, fn in row.items():
            notes[observation(fn)].append(label(group))
        why = next(iter(notes)) if len(notes) == 1 else ". ".join(
            f"{note} ({', '.join(names)})" for note, names in notes.items())
        fields = [unit, f"`{name}`", *(cell(row.get(group)) for group in groups), why]
        lines.append("| " + " | ".join(fields) + " |")
    return "\n".join(lines) + "\n"
