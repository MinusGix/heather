"""Require specific theorem failures after changing one relocation input at a time."""

from copy import deepcopy

from check import bytes_term, literal
from field_checks import refuses
from k1 import check, require
from lift_code import imports, unit
import relocate_code


def controls(out, data, row):
    dst = out / "controls"
    dst.mkdir()

    def test(record):
        return imports([record]) + "\n" + unit("Control", data, [record]) + "\n"

    positive = test(row)
    path = dst / "unchanged.hthr"
    path.write_text(positive)
    check(path, seconds=600)
    failures = []

    def reject(key, proposal, theorem, stop=None):
        # Drop later claims when the edit would invalidate more than one.
        expected = positive
        if stop is not None:
            marker = "    " + stop
            require(proposal.count(marker) == 1, f"missing stop for {key}")
            proposal = proposal.split(marker)[0] + "}\n}\n"
            expected = positive.split(marker)[0] + "}\n}\n"
        require(proposal != expected, f"unchanged control {key}")
        refuses(dst / (key + ".hthr"), proposal, theorem)
        failures.append(key)

    if relocate_code.indexed(row):
        i = row["section"]
        table = row["relocation"]["table"]
        before = relocate_code.directory(i, table, data)
        for key, at, proof in [("aux", table[4] + 17, f"symbols{i}"), ("pool", table[6], f"pool{i}")]:
            bad = bytearray(data)
            bad[at] ^= 1
            after = relocate_code.directory(i, table, bad)
            reject(key, positive.replace(before, after, 1), proof)
    reject("symbol", positive.replace(f'b"{row["name"]}"', 'b""', 1), "position")
    changed = deepcopy(row)
    changed["linked"]["address"] ^= 1
    reject("address", test(changed), "matched")

    changed = deepcopy(row)
    changed["relocation"]["section"] += "!"
    reject("section", test(changed), f'named{row["section"]}')
    patches = row["relocation"]
    fields = patches["fields"]
    index = fields[0]["at"] - row["start"] - row["skip"] if fields else 0
    old = bytearray.fromhex(patches["before"])
    old[index] ^= 1
    changed = deepcopy(row)
    changed["relocation"]["before"] = old.hex()
    reject("file", test(changed), "contents", "theorem extracted:")
    if fields:
        changed = deepcopy(row)
        changed["relocation"]["fields"].pop()
        reject("missing", test(changed), "extracted", "theorem prepared:")
        changed = deepcopy(row)
        changed["relocation"]["fields"][0]["via"] = "direct" if fields[0]["via"] != "direct" else "plt"
        reject("record-use", test(changed), "extracted", "theorem prepared:")
        for key in ("symbol", "addend" if fields[0]["addend"] is not None else "at"):
            changed = deepcopy(row)
            changed["relocation"]["fields"][0][key] ^= 1
            reject("record-" + key, test(changed), "extracted", "theorem prepared:")

        changed = deepcopy(row)
        changed["relocation"]["values"][0]["address"] ^= 1
        reject("destination", test(changed), "rebuilt", "theorem matched:")

    if patches["relaxed"]:
        changed = deepcopy(row)
        changed["relocation"]["relaxed"] = []
        reject("indirect", test(changed), "extracted", "theorem prepared:")
        reject("opcode", positive.replace("= Some(fixed)", "= Some(before)", 1),
               "prepared", "theorem rebuilt:")

    observed = bytes.fromhex(row["linked"]["bytes"])
    bad = bytearray(observed)
    bad[index] ^= 1
    reject("image", positive.replace(bytes_term("bytes", observed), bytes_term("bytes", bad), 1),
           "rebuilt", "theorem matched:")

    before = literal(bytes.fromhex(row["lines"][0]["bytes"]))
    after = literal(b"\x90") if before != literal(b"\x90") else literal(b"\xc3")
    reject("instruction", positive.replace(f"candidate(features, {before})", f"candidate(features, {after})", 1),
           "assembled", "theorem checked:")
    reject("internal", test({**row, "internal": not row["internal"]}), "branches")
    print(f"Rejected {len(failures)} altered claims about {row['name']}", flush=True)
    return failures
