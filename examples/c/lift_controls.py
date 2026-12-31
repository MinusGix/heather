"""Change one claim at a time in a single accepted extraction proof."""

from check import literal
from field_checks import refuses
from k1 import check, require
from lift_code import imports, unit
from read import sha256


def controls(out, data, row):
    dst = out / "controls"
    dst.mkdir()

    def test(record, payload=data):
        return imports([record]) + "\n" + unit("Control", payload, [record]) + "\n"

    positive = test(row)
    path = dst / "unchanged.hthr"
    path.write_text(positive)
    check(path, seconds=600)
    failures = []

    def reject(key, proposal, theorem):
        require(proposal != positive, f"unchanged control {key}")
        refuses(dst / (key + ".hthr"), proposal, theorem)
        failures.append(key)

    changed = bytearray(data)
    changed[row["offset"]] ^= 1
    reject("file", test({**row, "object_sha256": sha256(changed)}, bytes(changed)), "contents")

    # Use an empty symbol, which all the location checks must reject.
    where = "found" if row["extent"] == "NODUPLICATES contribution" else "position"
    reject("symbol", positive.replace(f'b"{row["name"]}"', 'b""', 1), where)

    # A valid single instruction with a different encoding. Changing
    # its length could also change downstream addresses, so stop here.
    before = literal(bytes.fromhex(row["lines"][0]["bytes"]))
    after = literal(b"\x90") if before != literal(b"\x90") else literal(b"\xc3")
    changed = positive.replace(f"candidate(features, {before})", f"candidate(features, {after})", 1)
    reject("instruction", changed.split("    theorem checked:")[0] + "}\n}\n", "assembled")

    # A jump to the first byte after the code also falsifies an
    # otherwise true boundary check which rewrites by destinations.
    expected = ("destinations", "branches") if row["internal"] else "destinations"
    reject("destination", test({**row, "targets": [*row["targets"], row["length"]]}), expected)
    reject("internal", test({**row, "internal": not row["internal"]}), "branches")

    if "linked" in row:
        incoming = bytearray.fromhex(row["linked"]["bytes"])
        incoming[-1] ^= 1
        reject("image", test({**row, "linked": {**row["linked"], "bytes": incoming.hex()}}), "same")
    print(f"Rejected {len(failures)} altered claims about {row['name']}", flush=True)
    return failures
