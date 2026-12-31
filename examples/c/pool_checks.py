"""Test the allocator reader and address checks with changed inputs."""

from copy import deepcopy
from pathlib import Path

from field_checks import refuses
from k1 import require
from pool_proof import IMPORTS, body, handler, source


def controls(out, report):
    out.mkdir()
    info = report["inputs"]["gcc"]["allocator"]
    data = body(info)
    unit = Path(info["expanded"]).read_bytes()
    start = unit.index(b"extern struct banks storage;") + len(b"extern ")
    prototypes = unit[start:unit.index(b"void *bank_calloc", start)].rstrip()
    changes = {"prototypes": prototypes,
               "minimum": data.replace(b"n < storage.used", b"n > storage.used"),
               "backwards": data.replace(b"memcpy(out, p,", b"memcpy(p, out,"),
               "busy": data.replace(b"storage.used != 0", b"storage.used == 0")}
    for name, other in changes.items():
        require(other != data, f"missing {name} edit")
        text = "import examples::c::pool::functions;\n" + source("Negative", other) + "\n"
        refuses(out / (name + ".hthr"), text, "parsed")

    row = report["images"][0]
    require(row["allocator"] == "gcc", "expected GCC 14 for displacement edits")
    target = report["inputs"][row["library"]]["library"]["profile"]
    options = {**row, "windows": str(target == "mingw").lower()}
    # Move the actual store, and update the proposed operand so that
    # decoding succeeds. The destination is now the front pointer.
    site = deepcopy(row["site"])
    move = site["malloc"]
    data = bytearray.fromhex(move["bytes"])
    i = len(data) - 12
    k = move["relative"][1]
    require(data[i:i + 4] == k.to_bytes(4, "little"), "cannot locate the store displacement")
    data[i:i + 4] = (k + 8).to_bytes(4, "little")
    move["bytes"] = data.hex()
    move["relative"][1] += 8
    updated = handler(options, site).split("    theorem placed:")[0]
    text = IMPORTS + "\nnamespace C::Banks::Negative {\n" + updated + """
    theorem matches: handler.allocate = plan.malloc().bytes() { Refl() }

    theorem decodes: Code::AllRight(plan.malloc()) {
        Code::decoded(plan.malloc(), Refl(), λ _ _ => Refl(), λ _ _ => Refl())
    }

    theorem store: plan.save_at(bv(handler.malloc, 64)) = bv(handler.data, 64) { Refl() }
}
"""
    refuses(out / "offset.hthr", text, "store", "save_at")
    print("Refused prototypes, reversed minimum, backwards copy, inverted busy test and displaced store", flush=True)
    return [*changes, "offset"]
