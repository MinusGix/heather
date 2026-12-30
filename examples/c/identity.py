"""Check two searches, their exported addresses and two C comparisons in linked x64 DLLs."""

import argparse
from pathlib import Path
import struct

from check import bytes_term
import clang_cl as cl
from coff_ranges import HEADER, SYMBOL, packaged, symbols
from edits import write
from field_checks import refuses
from k1 import ROOT, check, heather, require
from object_tables import packaged as contribution
import pe_exports as pe
from read import sha256


def controls(out, report):
    folder = out / "controls"
    folder.mkdir()
    cl.options(folder / "options")
    seen = []

    def reject(label, body, goal):
        text = pe.IMPORTS + "\nnamespace C::Dll::Test {\n" + body + "\n}\n"
        refuses(folder / (label + ".hthr"), text, goal)
        seen.append(label)
        print("Refused", label, "at", goal, flush=True)

    # Replace a single actual argument. The same rule must also accept an
    # equality when it really does compare a definition with itself.
    alias = pe.comparison(out, report, alias=True)
    positive = folder / "same_pointer.hthr"
    positive.write_text(pe.IMPORTS + "\nnamespace C::Dll::Test {\n" +
                        alias.replace("(false, false)", "(false, true)") + "\n}\n")
    check(positive, seconds=600)
    reject("different_argument", alias, "answers")

    pair = (out / "pair.obj").read_bytes()
    part, other = [packaged(pair, key) for key in cl.SEARCHES]
    body = bytes_term("body", pair[part.offset:part.offset + part.length])
    require(pair[other.offset:other.offset + other.length] == pair[part.offset:part.offset + part.length],
            "expected identical contributions")

    def position(data, section):
        claim = contribution("find_byte", section, "body").split("    theorem contents:")[0]
        return "\n".join([bytes_term("object", data), body, claim])

    reject("other_section", position(pair, other), "position")
    _, _, _, tab, n, _, _ = HEADER.unpack_from(pair)
    index, = [i for i, name, _, section, _, storage in symbols(pair, tab, n)
              if name == b".text" and section == part.section and storage == 3]
    policy = tab + (index + 1) * SYMBOL.size + 14
    changed = bytearray(pair)
    require(changed[policy] == 1, "expected NODUPLICATES")
    changed[policy] = 2
    reject("other_policy", position(bytes(changed), part), "position")

    dll = (out / "noicf" / "search.dll").read_bytes()
    _, a, section, ords = pe.read_image(dll)

    def replace_image(proof, changed):
        return proof.replace(bytes_term("file", dll, element="u8"), bytes_term("file", changed, element="u8"))

    # Redirect find_byte's name to the ordinal of find_in_lanes. Both
    # bodies are identical and neither the code nor the EAT has changed.
    changed = bytearray(dll)
    changed[ords + 2:ords + 4] = dll[ords + 4:ords + 6]
    header = pe.evidence(dll)
    reject("other_ordinal", replace_image(header.split("    theorem directory:")[0], bytes(changed)), "names")

    # Change an actual address calculation, proposing the new instruction
    # bytes and their correct decode. The export destination must still agree.
    pc = section.offset + a["separate"] - section.rva
    changed = bytearray(dll)
    struct.pack_into("<i", changed, pc + 3, a["find_in_lanes"] - a["separate"] - 7)
    wrong = bytes(changed)
    reject("other_destination", pe.evidence(wrong) + "\n" +
           pe.trial(wrong, "noicf").split("    theorem comparisons:")[0], "resolved")

    # SETE to SETNE in the helper. The address and call sequence still fit.
    changed = bytearray(dll)
    require(changed[pc + 37:pc + 39] == b"\x0f\x94", "expected SETE")
    changed[pc + 38] = 0x95
    reject("other_condition", replace_image(header, bytes(changed)) + "\n" +
           pe.trial(dll, "noicf").split("    theorem resolved:")[0], "compare_body")
    folded = (out / "icf" / "search.dll").read_bytes()
    reject("same_results", "\n".join([pe.comparison(out, report), pe.evidence(folded),
           pe.trial(folded, "noicf").split("    theorem find_byte:")[0]]), "comparisons")
    return seen


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--out", type=Path, required=True, help="new output directory")
    cli.add_argument("--wine", action="store_true", help="also call each export from a MinGW client under Wine")
    cli.add_argument("--controls", action="store_true", help="also check changed inputs and driver flags")
    args = cli.parse_args()
    require(Path.cwd() == ROOT, "run from the Heather root")
    out = args.out.resolve()
    out.mkdir(parents=True)
    units = cl.compile_units(out)
    report = cl.link(out, units)
    report.update(units=units, status="unchecked")
    receipt = out / "report.json"
    write(receipt, report)
    if args.wine:
        cl.run(out, report)
    for mode, item in report["images"].items():
        data = (out / mode / "search.dll").read_bytes()
        item["exports"] = pe.read_image(data)[1]
    write(receipt, report)
    claim = out / "identity.hthr"
    wire = claim.with_suffix(".k1")
    claim.write_text(pe.module(out, report))
    heather("fmt", "--quiet", "--write", claim)
    result = check(claim, wire=wire, seconds=1800, arena_fuel=3_000_000_000)
    report["proof"] = {**result, "certificate_sha256": sha256(claim.read_bytes()),
                       "wire_sha256": sha256(wire.read_bytes())}
    report["status"] = "checked"
    write(receipt, report)
    if args.controls:
        report["refused"] = controls(out, report)
        write(receipt, report)
    print("Both searches agree with their sources. Only ICF changes the separate comparison.", flush=True)


if __name__ == "__main__":
    main()
