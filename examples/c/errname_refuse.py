"""Require independently changed linked intervals to fail at the affected K1 proof."""

from copy import deepcopy

import errname_cover
from field_checks import refuses
from k1 import check


def flip(row, field):
    data = bytearray.fromhex(row[field]["raw"])
    data[-1] ^= 1
    row[field]["raw"] = data.hex()


def arms(out, links, platform):
    layouts = {i["paths"]["build"]: i["paths"] for i in links
               if i["version"] == "forward" and i["platform"] == platform}
    gcc, clang = (layouts["gcc"], layouts["clang"]) if platform == "linux" else (layouts["mingw"], layouts["winclang"])
    first = next(a for a in gcc["arms"] if a["moves"])
    shared = next(a for a in clang["arms"] if a["branch"]["raw"].startswith("e9"))
    parts = [errname_cover.HEADER.replace("import self::routes;\n", "")]
    for i, (build, row) in enumerate(((gcc, first), (clang, shared))):
        parts.append(errname_cover.shared(i, dict(build=build["build"], arms=[row])))
    positive = out / "arms.hthr"
    positive.write_text("\n".join(parts))
    check(positive, seconds=600)
    bad = []
    for name, layout, base in [
        ("code", gcc, first), ("address", gcc, first), ("text", gcc, first),
        ("restore", gcc, first), ("successor", gcc, first),
        ("jump", clang, shared), ("to", clang, shared), ("setup", clang, shared),
    ]:
        row = deepcopy(base)
        if name == "address":
            row["literal"]["pc"] += 1
        elif name == "restore":
            row["moves"] = False
        elif name == "successor":
            row["branch"]["pc"] += 1
        elif name == "to":
            row["setup"]["pc"] += 1
        else:
            flip(row, {"code": "head", "text": "literal", "jump": "branch", "setup": "setup"}[name])
        # A changed jump displacement must still reach the independently measured destination.
        text = errname_cover.shared(0, dict(build=layout["build"], arms=[row]))
        refuses(out / ("arm_" + name + ".hthr"), parts[0] + text, "checked")
        bad.append(name)
    print("Rejected", len(bad), "changes to measured error-name arms", flush=True)
    return bad
