"""Prepare an optional, offline view of the two libuv error mappings.

The words here come from PE images. Resolve a slot relative to its
table, never relative to the instruction that loaded the slot.
"""

from pathlib import Path

from dispatch_source import constants
from error_profiles import checked
from k1 import require


def tables(image, entries, other):
    """Include the measured words and check the small display model against the recorded cases."""
    spans = []
    seen = set()
    for w in image["windows"]:
        lo, n = w["lo"], w["count"]
        hits = set(range(lo, lo + n))
        require(not seen.intersection(hits), "two windows cover the same input")
        seen.update(hits)
        row = dict(lo=lo, count=n)
        if w.get("bitset"):
            lines = [r for r in image["main"]["lines"] if r["offset"] >= w["offset"]]
            require(lines[1]["text"] == "shl rdx,cl" and n <= 32, "unexpected shift")
            row.update(mask=int(lines[2]["text"].split(",")[1], 0))
        else:
            exits = dict(w["exits"])
            preset = []
            for i, displacement in enumerate(w["slots"]):
                dest = w["table"] + displacement
                value = exits[dest]
                if value is None:
                    preset.append(i)
                    value = w["preset"]
                require(value == entries.get(lo + i, other) % 2**32, "different value for this table exit")
            row.update(slots=w["slots"], table=w["table"], preset=preset)
        spans.append(row)
    return spans


def examples(path, scalars, dispatch):
    require(len(scalars) == 1 and len(dispatch) == 1, "supply one --scalars and one --dispatch")
    linux = scalars[0].parent.parent
    require(linux / "scalar/receipt.json" == scalars[0], "expected Linux scalar proof from libuv_report.py")
    report, total, proofs = checked(path, linux, dispatch[0])
    unit = report["builds"][0]
    switch = unit["switch"]
    data = Path(unit["expansion"]).read_bytes()
    enum = constants(data[slice(*switch["spans"]["constants"])])
    labels = {n: name.decode() for name, n in enum}
    entries = dict(switch["entries"])
    mapping = {}
    for i, client in enumerate(report["clients"]):
        # The comparison index also presents each object's own-compiler link.
        linked = client["images"][i]
        require(linked["label"].lower() == client["name"], "expected the own-compiler link")
        mapping[client["name"]] = tables(linked["image"], entries, switch["default"])
    return dict(cases=entries, other=switch["default"], write=dict(switch["overrides"]),
                paths=mapping, names=labels, pairs=total, proofs=proofs)
