"""Record the object bytes and transfer sites of compiled worker edits.

The object-code comparison is diagnostic. Relocation names and boundaries
here do not certify execution. No altered image is run.
"""

from pathlib import Path
import re

from k1 import require
import lift_input
from read import invoke, sha256
import relocate
import threadpool_edits as edits


def sites(path, target):
    data = path.read_bytes()
    table, first, size, local = lift_input.ordinary(data, "worker", target)
    require(local, "worker is not local")
    offset = table[2] + first
    body = data[offset:offset + size]
    rows = lift_input.partition(lift_input.proposed(path, {"name": "worker"}), first, body)
    require(len(body) == size and path.read_bytes() == data, "changed worker range")
    symbols = (relocate.elf_symbols if target == "linux" else relocate.coff_symbols)(data)
    transfers = []
    for r in relocate.records(target, data, table):
        index = r["at"] - first
        if not 0 <= index < size:
            continue
        name = symbols[r["symbol"]]["name"]
        if not name.startswith("uv_"):
            continue
        # Only a PC-relative transfer whose complete immediate is this relocation.
        at = index - 1
        op = body[at:index]
        require(op in (b"\xe8", b"\xe9") and index + 4 <= size and
                any(row["offset"] == at and row["bytes"] == body[at:index + 4].hex() for row in rows),
                f"unexpected reference to {name} in worker")
        transfers.append(dict(at=at, kind="call" if op == b"\xe8" else "jump", name=name))
    for row in rows:
        if re.match(r"callq?\s+\*", row["hint"]):
            transfers.append(dict(at=row["offset"], kind="indirect", name="*", raw=row["bytes"]))
    transfers.sort(key=lambda r: r["at"])
    require(len({r["at"] for r in transfers}) == len(transfers), "overlapping transfers")
    return dict(object=sha256(data), body=sha256(body), bytes=size, instructions=len(rows), sites=transfers)


def compile_edits(dest, item):
    return observe(dest, item, "thread", edits.changes, sites)


def observe(dest, item, key, variants, measure):
    """Change just one verified definition. Use the recorded command on the complete unit."""
    target, command = item["compile"]
    require(command[-4] == "-c" and command[-2] == "-o", "unexpected compiler command")
    src, obj = Path(command[-3]), Path(command[-1])
    data = src.read_bytes()
    original = item["report"]["original"]
    source = item["parts"][key]
    a, b = original["spans"][key]
    require(sha256(data) == original["source"] and data[a:b] == source, "wrong original definition")
    result = measure(obj, target)
    require(result["object"] == original["object"], "wrong original object")
    observations = dict(original=dict(result, source=sha256(source), unit=sha256(data)))
    dest.mkdir()
    for name, change in variants(source).items():
        changed = data[:a] + change + data[b:]
        text = dest / (name + ".i")
        other = text.with_suffix(".o")
        text.write_bytes(changed)
        invoke([*command[:-3], text, "-o", other])
        require(text.read_bytes() == changed, "edited input changed")
        observations[name] = dict(measure(other, target), source=sha256(change), unit=sha256(changed))
    return observations
