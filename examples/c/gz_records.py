"""Check the signed record observer in zlib's gzlib.c using the original build."""

import os
from pathlib import Path
import re
import struct
import subprocess

from check import HERE, bytes_term, require, run_windows
from read import invoke, sha256, span, spelling


def exercise(out, source, build, cc, windows, wine):
    if windows and not wine:
        return
    libs = ("libzs.a", "libz.dll.a") if windows else ("libz.a", "libz.so")
    expected = "65548 gzeof calls passed"
    for lib, variant in zip(libs, ("static", "shared")):
        shared = variant == "shared"
        exe = build / ("gzeof_" + variant + (".exe" if windows else ""))
        flags = ["-DZLIB_DLL"] if shared and windows else []
        subprocess.run([cc, "-std=c17", "-O2", "-Wall", "-Wextra", "-Werror", "-D_LARGEFILE64_SOURCE=1",
                        "-I", build, "-I", source, *flags, HERE / "record/caller.c", build / lib,
                        "-o", exe], check=True)
        name = f"{build.name}-{variant}.gz"
        if windows:
            imports = invoke(["objdump", "-p", exe]).decode().split("DLL Name: ")[1:]
            using = [part for part in imports if part.splitlines()[0] == "libz.dll"]
            require(len(using) == int(shared) and (not shared or "gzeof" in using[0].split()),
                    f"unexpected DLL binding in {exe}")
            run_windows(exe, expected=expected, args=(name,), cwd=out)
        else:
            env = dict(os.environ, LD_LIBRARY_PATH=str(build))
            env.pop("LD_PRELOAD", None)
            resolved = subprocess.check_output(["ldd", exe], env=env, text=True)
            loaded = re.findall(r"libz\.so\.1 => (.+?) \(0x", resolved)
            require(len(loaded) == int(shared) and
                    (not shared or Path(loaded[0]).samefile(build / lib)), resolved)
            got = subprocess.check_output([exe, name], env=env, cwd=out, text=True, timeout=60)
            require(got.strip() == expected, (exe, got))
            print(build.name, exe.name, got.strip(), flush=True)


def measured(unit):
    """A table of sizes, alignments and all offsets, built with this entry's driver."""
    cc, mode, *args = unit["preprocess"]
    require(mode == "-E" and args.count(unit["source"]) == 1, "expected a preprocessing command")
    args.remove(unit["source"])
    path = Path(unit["build"]["directory"]) / f"layout_{unit['entry']}"
    probe = HERE / "record/probe.c"
    obj = path.with_suffix(".o")
    raw = path.with_suffix(".bin")
    command = [cc, *args, "-c", str(probe), "-o", str(obj)]
    invoke(command, cwd=unit["build"]["directory"])
    invoke(["objcopy", "--only-section=.layout", "-O", "binary", obj, raw])
    data = raw.read_bytes()
    table = struct.Struct("<45I")
    # COFF may round up the section to a multiple of 16.
    require(len(data) in (table.size, 192) and not any(data[table.size:]), "unexpected layout section")
    return {"command": command, "source_sha256": sha256(probe.read_bytes()),
            "object_sha256": sha256(obj.read_bytes()), "values": list(table.unpack_from(data))}


def inspect(unit, tree, expanded):
    """Use Clang to identify the typedefs and byte ranges, never to supply an offset."""
    aliases = {
        "uInt": "unsigned int", "uLong": "unsigned long", "Bytef": "unsigned char",
        "off64_t": "long long" if unit["profile"] == "mingw" else "long",
        "voidpf": "void *", "alloc_func": "voidpf (*)(voidpf, uInt, uInt)",
        "free_func": "void (*)(voidpf, voidpf)", "gzFile": "struct gzFile_s *",
        "z_stream": "struct z_stream_s", "gz_state": "struct gz_state", "gz_statep": "gz_state *",
    }
    nodes = tree["inner"]
    typedef = {}
    for name, expected in aliases.items():
        d, = [d for d in nodes if d["kind"] == "TypedefDecl" and d["name"] == name]
        require(spelling(d["type"]) == expected, f"unexpected typedef {name} in {unit['source']}")
        typedef[name] = d
    target = typedef["gz_state"]["inner"][0]["decl"]
    require(target["kind"] == "RecordDecl" and not target.get("name"), "expected anonymous state")
    definitions = [d for d in nodes if d["kind"] == "RecordDecl" and d.get("completeDefinition")]
    records = {}
    for name in ("gzFile_s", "z_stream_s", "gz_state"):
        if name == "gz_state":
            d, = [d for d in definitions if d["id"] == target["id"]]
        else:
            d, = [d for d in definitions if d.get("name") == name]
        require(all(f["kind"] == "FieldDecl" and not f.get("isBitfield") for f in d["inner"]),
                f"non-ordinary record {name}")
        records[name] = {"definition": span(d), "text": expanded[slice(*span(d))].decode("ascii")}
    fn, = (f for f in unit["definitions"] if f["function"] == "gzeof")
    require(fn.get("symbol"), "missing gzeof symbol")
    fn["expanded_definition"] = expanded[slice(*fn["definition"])].decode("ascii")
    fn["record"] = {"aliases": aliases, "declarations": records, "probe": measured(unit)}


def claim(terms, fn, compiler, obj):
    """Generate a theorem with the declaration intervals, probe, function text and full object."""
    key = obj + "_eof"
    record = fn["record"]
    parts = []
    for name, d in record["declarations"].items():
        parts.append(key + "_" + name)
        terms.append(bytes_term(parts[-1], d["text"].encode("ascii")))
    terms.append(bytes_term(key + "_text", fn["expanded_definition"].encode("ascii")))
    cc = f"Gzip::gnu({obj})" if compiler == "gnu" else "Gzip::Variant::" + compiler
    args = f"{obj}, {cc}, {key}_decls, {key}_probe, {key}_text"
    terms.extend([
        f"    fn {key}_decls → Gzip::Declarations {{ Gzip::Declarations::mk({', '.join(parts)}) }}",
        f"    fn {key}_probe → List<ℕ> {{ {record['probe']['values']} }}",
        f"    fn {key}_records → Gzip::Checked(Gzip::model({cc}), {key}_decls, {key}_probe) {{",
        f"        Gzip::check(Gzip::model({cc}), {key}_decls, {key}_probe, Refl(), Refl(),",
        "            Gzip::Fields::mk(Refl(), Refl(), Refl()))",
        "    }",
        f"    theorem {key}: Gzip::Certificate({args}) {{",
        f"        Gzip::certify({args}, ⟨{key}_records, Refl()⟩, Refl())",
        "    }",
    ])
    return {"kind": "record body", "theorem": "C::ZObject::" + key}
