"""Collect and render the three links and control of one compressBound client."""

import re

from audit import symbols
from check import HERE, bytes_term, literal, require
from linked_image import Image
from migration_types import evidence
from read import invoke, sha256


def target(code, start):
    """Decode one displacement as signed, including its next-instruction bias."""
    require(len(code) == 5 and code[0] == 0xe8, f"no rel32 call at {start:#x}")
    return start + 5 + int.from_bytes(code[1:], "little", signed=True)


def inspect(path, stage):
    """Propose ranges using GNU binutils. Disk.read rechecks them on the full file."""
    image = Image(path, "linux")
    table = symbols(path)
    replacement = stage in ("mixed", "replaced")
    chosen = "checked_bound" if replacement else "compressBound"
    if stage != "original":
        require(table["__wrap_compressBound"]["offset"] == table["checked_bound"]["offset"], "wrong alias")
    if stage == "replaced":
        require("compressBound" not in table, "original zlib unexpectedly retained")
    outer, inner = (table[key]["offset"] for key in (chosen, "compressBound_z"))
    require(outer != inner, "expected distinct entry points")
    main = table["main"]
    listing = invoke(["objdump", "-dw", "--disassemble=main", image.path])
    calls = {outer: [], inner: []}
    for match in re.finditer(rb"^\s*([0-9a-f]+):\s+e8(?:\s+[0-9a-f]{2}){4}\s+callq?\s", listing, re.M):
        addr = int(match[1], 16)
        dest = target(image.block(addr, 5, b"CODE")[1], addr)
        if dest in calls:
            calls[dest].append(addr)
        elif replacement and "compressBound" in table:
            require(dest != table["compressBound"]["offset"], "call still reaches old wrapper")
        elif stage == "control":
            require(dest != table["checked_bound"]["offset"], "control unexpectedly redirected")
    require(all(len(values) == 1 for values in calls.values()), f"unexpected calls in main {calls}")
    start = calls[outer][0] - 5
    require(start >= main["offset"] and start + 23 <= main["offset"] + main["size"], "outside main")
    require(calls[inner] == [start + 18], "different register allocation or call order")
    sites = {}
    for label, address, size in (("main", start, 23), ("outer", outer, table[chosen]["size"]),
                                 ("inner", inner, table["compressBound_z"]["size"])):
        offset, data = image.block(address, size, b"CODE")
        sites[label] = {"address": address, "offset": offset, "bytes": data.hex()}
    d = 0
    if replacement:
        relay = bytes.fromhex(sites["outer"]["bytes"])
        require(relay[:4].hex() == "4883ec08" and relay[9:].hex() == "4883c408c3" and
                target(relay[4:9], outer + 4) == inner, "unexpected wrapper")
        d = inner - (outer + 9)
    return {**image.identity(), **sites, "stage": stage, "wrapper": chosen, "skip": start - main["offset"],
            "alias": table.get("__wrap_compressBound", {}).get("offset"),
            "a": outer - (start + 10), "b": inner - (start + 23), "d": d}


def array(name, data):
    return bytes_term(name, data, element="u8")


def site(row):
    return f"Site::mk({row['address']:#x}, {literal(bytes.fromhex(row['bytes']))})"


def path_term(key, kind, row):
    moves = bytes.fromhex(row["main"]["bytes"])[10:18]
    form = "gcc_bx" if kind == "gcc" and moves.endswith(b"\x48\x89\xc3") else kind
    via = "true" if row["stage"] in ("mixed", "replaced") else "false"
    return f"""    fn {key} → Path {{
        Path::mk(Client::{form}, {site(row["main"])},
            {site(row["outer"])},
            {site(row["inner"])},
            {row["a"]}, {row["b"]}, {via}, {row["d"]})
    }}"""


def pages(name, data):
    """Keep all bytes. Each page supplies its own checked length."""
    items = []
    for i in range(0, len(data), 512):
        chunk = data[i:i + 512]
        items.append(f"            Pages::Page::mk({literal(chunk)}, {len(chunk)}, Refl()),")
    return f"    fn {name} → List<Pages::Page> {{\n        [\n" + "\n".join(items) + "\n        ]\n    }"


def original_provider(kind):
    if kind == "gcc":
        return """    fn order → ZObject::Base { ZObject::base_of(c_object, b"compressBound_z", 13) }

    fn origin → Origin { Origin::gcc(order) }

    theorem supplies: Provider(c_object, original.inner.bytes) { gnu(c_object, order, Refl()) }"""
    require(kind == "clang", "unknown compiler")
    return """    fn origin → Origin { Origin::clang }

    theorem supplies: Provider(c_object, original.inner.bytes) { llvm(c_object, Refl()) }"""


def case(kind, row, path):
    key = row["stage"]
    data = path.read_bytes()
    require(sha256(data) == row["sha256"], "executable changed")
    source, obj = ("Origin::heather", "size_object") if key == "replaced" else ("origin", "c_object")
    inner = ("Original::mk(Refl(), Refl())" if key in ("original", "control") else
             f"Evidence::mk(Refl(), Refl(), Refl(), Code::encoded([], wrapper({key}.d), Refl()), Refl())")
    lines = [path_term(key, kind, row), pages(key + "_file", data),
            f"""    theorem {key}_disk: Disk::read({key}_file, skip, {key}) = Some(()) {{ Refl() }}""",
            f"""    theorem {key}_places: Example::Places({key}) {{
        Example::Places::mk(Refl(), Refl(), le_of_leb(Refl()), le_of_leb(Refl()))
    }}"""]
    return lines, source, obj, inner


def render(out, label, kind, c_object, client, region, links, public, consumer):
    require([r["stage"] for r in links] == ["original", "mixed", "replaced", "control"], "missing link")
    require(len({r["skip"] for r in links}) == 1, "call sites moved within main")
    lines = [f"namespace C::External::Bytes::Test_{label} {{",
             *evidence(public, consumer),
             f"    theorem from_main: Statements::text = {literal(region)} {{ Refl() }}",
             array("client", client),
             array("c_object", c_object), f"    fn skip → ℕ {{ {links[0]['skip']} }}"]
    certificates = []
    for row in links:
        key = row["stage"]
        items, source, obj, inner = case(kind, row, out / (label + "-" + key))
        lines.extend(items)
        certificates.append(f"""    theorem {key}_code: Certificate({source}, {obj}, {key}) {{
        Certificate::mk(Refl(), Code::encoded([], {key}.k.code({key}.a, {key}.b), Refl()),
            Refl(), Refl(), {inner}, Refl(), Refl())
    }}""")
    lines.append(original_provider(kind))
    lines.extend(certificates)
    lines.append("""    theorem external(
        own: Rights, address: List<u8> → Linear, link: Elf::Linked(Proof::file, own, address),
        cpu: ZObject::Supports(own), low: Native::Low(address(b"compressBound_z")),
        loaded: own.Holds(address(b"compressBound_z"), original.inner.bytes), v: View,
    ): Replaced(own, link.rodata(), address(b"checked_bound"), wrapper_id, v) {
        using_c(c_object, original.inner.bytes, supplies, own, address, link, cpu, low, loaded, v)
    }

    fn build → Build {
        Build::mk(origin, client, wrapper_object, c_object, size_object, skip, original, mixed, replaced,
            original_file, mixed_file, replaced_file)
    }

    theorem client_links: Patch::SameClient(client, wrapper_object, skip, original, mixed, replaced) {
        Patch::SameClient::mk(Refl(), Refl(), Refl(), Refl(), Refl())
    }

    theorem linked: OnDisk(build) {
        OnDisk::mk(client_links, original_disk, mixed_disk, replaced_disk)
    }

    theorem migration(seed: View, n: u64):
        Headers::Library(lib)
            ∧ Headers::Client(consumer, outer_line, inner_line, Proof::header, Second::header)
            ∧ Compared(build, seed, n)
    {
        ⟨definitions, prototypes, compare(build, linked, original_code, mixed_code, replaced_code,
            original_places, mixed_places, replaced_places, Refl(), Refl(), Refl(), Refl(), Refl(), seed, n)⟩
    }

    theorem decoy: Disk::read(control_file, skip, proposed(build, control)) = Some(()) { Refl() }

    theorem bypassed(seed: View, n: u64): Control(build, control, control_file, seed, n) {
        Control::mk(Refl(), control_disk, decoy, Refl(), mixed_code.body, control_code, Refl(),
            Example::execute(control_code, control_places, seed, n),
            bypass(build, control, control_code, le_of_leb(Refl())))
    }
}""")
    return "\n\n".join(lines)


def proofs(out, jobs):
    folder = HERE / "external"
    (out / "second.hthr").write_text((folder / "second.hthr.in").read_text())
    source = [(folder / "composed.hthr.in").read_text(), "namespace C::External::Bytes {"]
    for name, source_name, declaration in [("wrapper_object", "wrapper.o", "Proof::file"),
                                           ("wrapper_header", "wrapper.h", "Proof::header"),
                                           ("size_object", "size.o", "Second::file"),
                                           ("size_header", "bound.h", "Second::header")]:
        source.append(array(name, (out / source_name).read_bytes()))
        source.append(f"    theorem {name}_exact: {name} = {declaration} {{ Refl() }}")
    source.append("}")
    paths = []
    for job in jobs:
        path = out / (job[0] + "_link.hthr")
        path.write_text("\n\n".join([*source, render(out, *job)]) + "\n")
        paths.append(path)
    return paths
