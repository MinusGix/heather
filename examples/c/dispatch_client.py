"""Bind real client calls and exhibit all of their load premises."""

from pathlib import Path

from check import literal
from dispatch_source import MAIN
from k1 import require
from linked_image import Image
from scalar_link import call_sites


def sites(image):
    exe = Image(Path(image["image"]), "windows")
    calls = call_sites(exe, "main")
    main = exe.address("main")
    require(exe.identity()["sha256"] == image["sha256"], "linked client changed")
    result = []
    for key in ("main", "caller"):
        name, dest = image[key]["name"], image[key]["pc"]
        require(dest in calls, f"no direct call from main to {name}")
        result.extend(dict(entry, name=name, dest=dest, main=main, within=entry["pc"] - main)
                      for entry in calls[dest])
    return result


def client(label, image, calls):
    parts = {image["main"]["pc"]: "Map::body(generalBody)", image["caller"]["pc"]: "Map::body(writeBody)"}
    for i, w in enumerate(image["windows"]):
        if not w.get("bitset"):
            parts[image["main"]["pc"] + w["table"]] = f"Map::data(generalBody.pc, Array{i}::table)"
    definitions, checks = [], []

    def member(at):
        n = sorted(parts).index(at)
        return "Inr(" * n + "Inl(Refl())" + ")" * n

    for i, call in enumerate(calls):
        at = call["pc"]
        raw = bytes.fromhex(call["instruction"])
        disp = int.from_bytes(raw[1:], "little", signed=True) % 2 ** 64
        body = "generalBody" if call["name"] == MAIN else "writeBody"
        definitions.append(f"""    fn call{i} → Scalar::Site {{
        Scalar::Site::mk({at}, {call["dest"]}, {disp}, {literal(raw)}, {body}.bytes)
    }}""")
        parts[at] = f"call{i}.call_part()"
    require(len(parts) == 2 + len(calls) + sum("slots" in w for w in image["windows"]),
            "overlapping mapped addresses")
    ordered = ",\n        ".join(parts[addr] for addr in sorted(parts))
    tables = ["()" if w.get("bitset") else member(image["main"]["pc"] + w["table"]) for w in image["windows"]]
    terms = "".join(f"({one}, " for one in tables) + "()" + ")" * len(tables)
    definitions.append(f"""    fn mapped → Image {{ Image::mk(call0.pc, [
        {ordered}
    ]) }}

    theorem layout: Map::Layout(mapped, pair) {{
        Map::Layout::mk(Refl(), Refl(),
            {member(image["main"]["pc"])},
            {member(image["caller"]["pc"])}, Refl(),
            {terms})
    }}""")
    for i, call in enumerate(calls):
        choice = "general" if call["name"] == MAIN else "write"
        function = f"Function::{choice}"
        source = f"Source::Dispatch::{label}::file"
        call["theorem"] = f"C::Object::Dispatch::{label}::Client::test{i}"
        checks.append(f"""    theorem reads{i}: AsmLine::Right(Relay::call(call{i}.rel)) {{
        (Code::decoded([Relay::call(call{i}.rel)], Refl(), λ _ _ => Refl(), λ _ _ => Refl())).fst
    }}

    theorem link{i}: Linked(Input::object, {source}, Source::Dispatch::Cases::program, pair,
        {function}, call{i})
    {{
        Linked::mk(Input::checked, reads{i}, Refl(), Refl(), Refl(), Refl())
    }}

    theorem place{i}: Map::Placed(mapped, call{i}) {{
        Map::Placed::mk({member(call["pc"])}, le_of_leb(Refl()), le_of_leb(Refl()))
    }}

    theorem test{i}: Map::Test({source}, mapped, pair, {function}, call{i}) {{
        Map::exercise(link{i}, layout, place{i})
    }}

    theorem returns{i}(seed: View, x: u32): Map::Reaches({source}, mapped, pair, {function}, call{i}, seed, x) {{
        Map::reaches(test{i}, seed, x)
    }}""")
    return "namespace Client {\n" + "\n\n".join(definitions + checks) + "\n}"
