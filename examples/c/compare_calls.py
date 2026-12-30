#!/usr/bin/env python3
"""Compare linked callers from two or more follow.py receipts.

Reconstruct and recheck all proofs with common source calls. Never infer
a shared contract just from the names, hashes, or recorded successes.
"""

import argparse
from itertools import combinations
import json
from pathlib import Path
import subprocess

import follow
from k1 import ROOT, check
from read import Unsupported, sha256
import relay


def compare(inputs):
    getters, cases, records = {}, [], []

    def get(row):
        key = row["inventory"], row["name"]
        if key not in getters:
            name = f"Member{len(getters)}"
            getters[key] = name, follow.load(Path(key[0]), key[1], name)
        name, result = getters[key]
        if result[3] != row:
            raise Unsupported(f"the current inventory no longer matches the receipt for {key[1]}")
        return name, result

    for index, path in enumerate(inputs):
        receipt = json.loads(path.read_bytes())
        if "link" not in receipt:
            raise Unsupported(f"expected a linked caller in {path}")
        inner, left = get(receipt["first"])
        outer, right = get(receipt["second"])
        name = f"Build{index}"
        c = receipt["caller"]
        src, selection = relay.read(Path(c["path"]), c["name"])
        obs = relay.observe(Path(receipt["link"]["image"]), c["name"], left[3], right[3])
        if obs != receipt["link"] or selection != c:
            raise Unsupported(f"the caller or executable has changed for {path}")
        cases.append(follow.connection(left, right, name, inner, outer))
        cases.append(relay.terms(c["name"], src, left[3], right[3], obs, name, inner, outer))
        records.append({"case": name, "receipt": str(path.resolve()), "image": obs["sha256"],
                        "first": left[3]["name"], "second": right[3]["name"],
                        "uint64": right[3]["values"][-2:] == [2, 8]})

    if len(records) < 2:
        raise Unsupported("expected at least two linked calls")
    common = []
    for a, b in combinations(records, 2):
        x, y = a["case"], b["case"]
        common.append(f"""    theorem same{x}{y}: Relay::SameCall({x}::plan, {y}::plan) {{
        Relay::SameCall::mk(Refl(), Refl(), Refl())
    }}
""")
    if all(row["uint64"] for row in records):
        common.append("""    theorem result: Build0::plan.g.defn.kind = Field::Kind::word64(false) { Refl() }
""")
    terms = ["import examples::c::relay::compare;\n", follow.IMPORTS,
             *(term[0] for _, term in getters.values()), *cases,
             "namespace C::Comparison {\n", *common, "}\n"]
    return "".join(terms), records


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("receipts", nargs="+", type=Path, help="linked caller receipt.json files")
    cli.add_argument("--out", type=Path, required=True, help="new output directory")
    opt = cli.parse_args()
    if Path.cwd() != ROOT:
        cli.error("run from the Heather repository root")
    try:
        text, cases = compare(opt.receipts)
        opt.out.mkdir(parents=True)
        module, wire = opt.out / "comparison.hthr", opt.out / "comparison.k1"
        module.write_text(text)
        result = check(module, wire=wire, seconds=1200, arena_fuel=3_000_000_000)
        contract = "C::Relay::same_register" if all(r["uint64"] for r in cases) else "C::Relay::agree"
        record = {"cases": cases, "verification": result, "contract": contract,
                  "source_sha256": sha256(module.read_bytes()), "wire_sha256": sha256(wire.read_bytes())}
        (opt.out / "comparison.json").write_text(json.dumps(record, indent=2) + "\n")
        print(f"Checked the same source call in {len(cases)} builds. See {contract}.")
    except (OSError, KeyError, ValueError, RuntimeError, subprocess.CalledProcessError) as exc:
        cli.error(str(exc))


if __name__ == "__main__":
    main()
