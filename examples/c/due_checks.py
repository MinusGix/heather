"""Negative controls for the source tree, measured layout, x86 condition and file."""

from copy import deepcopy
from pathlib import Path

from check import bytes_term
from due_proof import IMPORTS, execute, file, instructions, prepare, source
from field_checks import refuses
from k1 import require
from read import source_text


def module(*parts):
    return "\n\n".join([IMPORTS, "namespace C::Object::Due::Control {", *parts, "}\n"])


def controls(folder, row):
    folder.mkdir()
    data = Path(row["expansion"]).read_bytes()
    body = data[slice(*row["source_fields"]["spans"]["body"])]
    revised = body.replace(b">=", b"<=")
    text = source(row, False).split("    theorem meaning:")[0]
    changed = text.replace(source_text("body", body), source_text("body", revised))
    require(changed != text, "missing source control")
    refuses(folder / "guard.hthr", module(prepare(row), changed), "parsed")

    wrong = deepcopy(row)
    # This new offset is still aligned, in range, and consistent with
    # the altered table. The existing load cannot use this permission.
    wrong["measurement"]["values"][16] += 8
    bad = module(prepare(wrong), instructions(wrong), execute(wrong, wrong))
    refuses(folder / "location.hthr", bad, "run", marker="access.y")

    other = deepcopy(row)
    code = other["machine"]["instructions"]
    site, = (i for i, ins in enumerate(code) if ins.startswith("480f43"))
    code[site] = code[site].replace("480f43", "480f4d", 1)
    bad = module(prepare(other), instructions(other), execute(other, other))
    refuses(folder / "signed.hthr", bad, "run", marker="Due::comparison")

    original = Path(row["object"]).read_bytes()
    at = row["machine"]["offset"] + sum(len(bytes.fromhex(item)) for item in code[:site]) + 2
    require(original[at] == 0x43, "cannot locate cmovae")
    revised = original[:at] + b"\x4d" + original[at + 1:]
    claim = file(row, False).split("    theorem present:")[0] + "}\n"
    changed = claim.replace(bytes_term("object", original), bytes_term("object", revised))
    require(claim != changed, "missing object control")
    refuses(folder / "byte.hthr", module(prepare(row), changed), "contents")
    print("Refused reversed guard, shifted clock, signed conditional move and changed file", flush=True)
    return ["guard", "location", "signed", "byte"]
