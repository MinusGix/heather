"""Check the complement of the named cases and measure the call to snprintf."""

from pathlib import Path
import re

from errname_arms import load
from errname_cover import decoded
from errname_link import group
from errname_path import block, displacement, fragment
from k1 import require
from linked_image import Image
from read import invoke


def measure(item):
    path = item["paths"]
    b = path["build"]
    platform = item["platform"]
    image = Image(Path(item["image"]["image"]), platform)
    start = path["default"]
    prefix, size = {"gcc": ("48 8d 15", 14), "clang": ("48 8d 05", 18),
                    "mingw": ("4c 8d 05", 10), "winclang": ("48 8d 05", 16)}[b]
    base, rel = load(image, start + (2 if b == "gcc" else 0), prefix)
    raw = b"Unknown system error %d\0"
    text = block(image, base, len(raw), b"DATA")
    require(bytes.fromhex(text["raw"]) == raw, "expected signed format")
    pc = start + size
    site = block(image, pc, 5)
    call = bytes.fromhex(site["raw"])
    require(call[0] == 0xe8, "not a direct formatting call")
    delta = displacement(call[1:])
    dest = pc + 5 + delta

    # MinGW emits several local copies with the same spelling. Resolve by
    # position, never by picking the first symbol with a matching name.
    name = "snprintf@plt" if platform == "linux" else "snprintf"
    dump = invoke(["objdump", "-d", "--disassemble=" + name, image.path])
    hits = [int(x, 16) for x in re.findall(rb"^([0-9a-f]+) <" + re.escape(name.encode()) + rb">:", dump, re.M)]
    require(hits.count(dest) == 1, "missing or ambiguous formatting destination")
    finish = block(image, pc + 5, 5 if platform == "linux" else 9)
    require(image.identity()["sha256"] == item["image"]["sha256"], "changed image during measurement")
    return dict(block=block(image, start, size), rel=rel, text=text, site=site, delta=delta % 2**64,
                dest=dest, exit=finish, symbol=name, definitions=hits)


def missing(program, platform):
    sparse = "⟨Refl(), Refl(), Refl(), Refl()⟩" if platform == "linux" else "()"
    return f"""    theorem missing: Miss(build, tables, {program}) {{
        Miss::mk(Refl(), Refl(), {sparse})
    }}"""


def misses(links):
    parts = ["import self::entry;\nimport examples::c::errname::miss;"]
    seen = set()
    for item in links:
        i = item["caller"]
        if item["version"] == "forward" and i not in seen:
            seen.add(i)
            program = f"Source::ErrName::Build{i}::program"
            parts.append(f"""namespace C::Object::ErrName::Caller{i} {{
{missing(program, item["platform"])}
}}""")
    return "\n\n".join(parts) + "\n"


def instructions(data, tables, program):
    return f"""    fn printer → ErrName::Print {{
        ErrName::Print::mk({fragment(data["block"])}, {data["rel"]}, {fragment(data["text"])},
            {fragment(data["site"])}, {data["delta"]}, {data["dest"]}, {fragment(data["exit"])})
    }}

    theorem instructions: ErrName::Print::Checked(caller, {tables}, {program}, printer) {{
        ErrName::Print::Checked::mk(Refl(),
            {decoded("caller.prepare(printer.rel)")},
            Refl(), Refl(), Refl(),
            {decoded("[Relay::call(printer.delta)]")},
            Refl(), Refl(), Fragment::Checked::mk(Refl(), caller.decoded))
    }}"""


def printer(item, provider):
    ns = f"ErrName::Caller{item['caller']}"
    return f"""namespace {group(item, provider)} {{
{instructions(item['print'], ns + '::tables', 'pair.p')}

    theorem dispatch: ErrName::Caller(caller, pair, {ns}::tables, rows, {ns}::header, printer) {{
        ErrName::Caller::mk(named, {ns}::missing, instructions,
            Source::ErrName::Caller{item['caller']}Copy{item['copy']}::change)
    }}
}}"""


def proposal(links, providers):
    parts = ["import self::miss;\nimport examples::c::errname::caller;\nimport x86::Thread::Decoded;"]
    parts.extend(printer(r, providers[r["copy"]]) for r in links if r["version"] == "forward")
    return "\n\n".join(parts) + "\n"
