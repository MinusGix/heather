"""Attach a whole linked file to the text used by the driver proof."""

from pathlib import Path

from check import literal
from directory_proof import csv
from k1 import require
from read import sha256
import record_elf
import record_pe


IMPORTS = """import examples::c::directory::file;
import std::core::option;
import std::data::list::list;
import std::data::list::window;
import std::word;"""

NAMESPACE = "C::Object::Images::"


def packed(data):
    return " ++\n        ".join("[" + csv(data[i:i + 64]) + "]" for i in range(0, len(data), 64))


def declarations(namespace, data, image, parser, names, lengths):
    labels = dict(zip(("outer", "left", "right"), names, strict=True))
    code = bytes.fromhex(image["text"])
    definitions = []
    for (tag, label), size in zip(labels.items(), lengths, strict=True):
        key = literal(label.encode("ascii"))
        address = image["exports"][label]
        definitions.append(f"    fn {tag} → Library::Definition {{ Library::Definition::mk({key}, {address}, {size}) }}")
    names = "\n".join(definitions)
    return f"""namespace {namespace} {{
    fn octets → List<ℕ> {{
        {packed(data)}
    }}

    fn object → List<u8> {{ Directory::pack(octets) }}
    theorem bytes: Directory::File(octets, object) {{ Directory::File::mk(Refl(), Refl()) }}
    theorem recover: object.map(λ b => b.to_nat()) = octets {{ bytes.recover }}

    fn section → Fragment {{ Fragment::mk({image["start"]}, {literal(code)}) }}
{names}

{parser.declarations(data, labels)}
}}"""


def proof(names, items, objects):
    sizes = {obj["label"]: obj["symbol"]["length"] for obj in objects}
    imports = [IMPORTS]
    units, roots, links, seen = [], [], {}, {}
    for model, i, image, routine, left, right in items:
        parser = {"lp64": record_elf, "llp64": record_pe}[model]
        data = Path(image["image"]).read_bytes()
        require(sha256(data) == image["sha256"], "changed library")
        lengths = routine.last.next, sizes[left], sizes[right]
        key = model, data, lengths
        if key not in seen:
            namespace = NAMESPACE + "Image" + str(i)
            seen[key] = namespace
            if parser.IMPORTS not in imports:
                imports.append(parser.IMPORTS)
            units.append(declarations(namespace, data, image, parser, names, lengths))
            roots.extend((namespace + "::recover", namespace + "::intact"))
        links[i] = seen[key]
    return "\n\n".join(imports + units) + "\n", roots, links
