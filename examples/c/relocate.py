"""Propose relative relocations using a GNU ld map and an unstripped executable.

The proposed destination never comes from the displacement under test.
The map and executable symbol table are external evidence. Heather checks the
input object and reconstructs the complete interval using the proposed values.
"""

from collections import defaultdict
from pathlib import Path
import re
import struct

import coff_ranges as coff
from linked_image import Image
import object_tables
from read import Unsupported, invoke, sha256


def unique(choices, what):
    matches = list(choices)
    if len(matches) != 1:
        raise Unsupported(f"expected one {what}, found {len(matches)}")
    return matches[0]


def contributions(payload, label):
    """Reject ambiguous contributions. Keep section names and byte lengths."""
    sections = defaultdict(list)
    pattern = rb"^ (\.\S+)(?:\n)?\s+(0x[\da-f]+)\s+(0x[\da-f]+)[ \t]+([^\n]+)$"
    for hit in re.finditer(pattern, payload, re.M):
        if hit[4].strip().decode(errors="replace") == label:
            sections[hit[1].decode()].append((int(hit[2], 16), int(hit[3], 16)))
    return sections


def elf_symbols(data, table):
    _, _, _, _, off, count, pool, size, _, _ = table
    start, width, number, strings = struct.unpack_from("<Q10xHHH", data, 40)
    sections = [struct.unpack_from("<IIQQQQIIQQ", data, start + width * i) for i in range(number)]
    names = data[sections[strings][4]:][:sections[strings][5]]
    symbols = {}
    for j in range(count):
        pos, flags, _, index, value, _ = struct.unpack_from("<IBBHQQ", data, off + j * 24)
        name = data[pool + pos:pool + size].split(b"\0", 1)[0].decode()
        section = names[sections[index][0]:].split(b"\0", 1)[0].decode() if index < number else None
        kind = flags & 15
        if kind == 3 and not name:
            name = section
        symbols[j] = dict(name=name, section=section, value=value, local=flags < 16,
                          section_symbol=kind == 3, file=kind == 4)
    return symbols


def coff_symbols(data, table):
    _, count, *_ = coff.HEADER.unpack_from(data)
    pool = coff.checked_slice(data, *table[6:8])
    sections = {}
    for i in range(count):
        off = coff.HEADER.size + i * coff.SECTION.size
        raw = coff.SECTION.unpack_from(data, off)[0].rstrip(b"\0")
        # Section names use slash plus a decimal string-table offset.
        # COFF symbol names use a different, binary long-name encoding.
        if raw.startswith(b"/"):
            if not raw[1:].isdigit():
                raise Unsupported("expected a decimal COFF name offset")
            pos = int(raw[1:])
            end = pool.find(b"\0", pos)
            if pos < 4 or end <= pos:
                raise Unsupported("invalid COFF section name")
            raw = pool[pos:end]
        sections[i + 1] = raw.decode()
    symbols = {}
    for j, raw, value, index, _, kind in coff.symbols(data, *table[4:6]):
        name = raw.decode()
        section = sections.get(index)
        symbols[j] = dict(name=name, section=section, value=value, local=kind == 3,
                          section_symbol=name == section, file=False)
    return symbols


def records(target, data, table):
    """Keep ELF addends unsigned on the wire, just as they appear in the file."""
    result = []
    offset, n = table[-2:]
    for j in range(n):
        addend = None
        if target == "linux":
            pos, kind, sym, addend = struct.unpack_from("<QIIQ", data, offset + j * 24)
            if kind not in (2, 4, 42):
                raise Unsupported(f"unhandled ELF relocation {kind} at {pos:#x}")
        else:
            pos, sym, kind = coff.RELOC.unpack_from(data, offset + j * coff.RELOC.size)
            if kind != 4:
                raise Unsupported(f"unhandled COFF relocation {kind} at {pos:#x}")
        if pos + 4 > table[3] or sym >= table[5]:
            raise Unsupported("text relocation outside table bounds")
        result.append(dict(at=pos, kind=kind, symbol=sym, plt=kind == 4 and addend is not None, addend=addend))
    return result


def labels(image):
    result = defaultdict(list)
    for row in invoke(["nm", "-P", "--defined-only", image]).splitlines():
        cells = row.split()
        if len(cells) >= 3 and re.fullmatch(rb"[a-fA-F0-9]+", cells[2]):
            result[cells[0].decode(errors="replace")].append(int(cells[2], 16))
    return result


def locals_by_file(image, symbols):
    # GNU ld --discard-none retains the individual local object names.
    # Multiple translation units can use the same .LC0 or .L.str.1.
    owners = [s["name"] for s in symbols.values() if s["file"]]
    found = defaultdict(list)
    if len(owners) != 1:
        return found
    selected = False
    for line in invoke(["objdump", "-t", image]).decode(errors="replace").splitlines():
        row = line.split()
        if len(row) < 5 or row[1] != "l":
            continue
        if row[2] == "df":
            selected = row[-1] == owners[0]
        elif selected and re.fullmatch("[a-f0-9]+", row[0]):
            found[row[-1]].append(int(row[0], 16))
    return found


class Mapping:
    def __init__(self, obj, data, exe, path, label=None):
        self.path = path.resolve(strict=True)
        self.map = self.path.read_bytes()
        self.label = label or str(obj.resolve(strict=True))
        self.parts = contributions(self.map, self.label)
        self.text, length = unique(self.parts[".text"], f".text contribution for {self.label}")
        if data.startswith(b"\x7fELF\x02\x01"):
            self.target = "linux"
            self.table = object_tables.elf(data)
            self.symbols = elf_symbols(data, self.table)
        elif data.startswith(b"\x64\x86"):
            self.target = "windows"
            self.table = object_tables.coff(data)
            self.symbols = coff_symbols(data, self.table)
        else:
            raise Unsupported("expected AMD64 ELF or COFF")
        if length != self.table[3]:
            raise Unsupported("the mapped text length differs from the object")
        self.patches = records(self.target, data, self.table)
        self.image = Image(Path(exe), self.target)
        self.labels = labels(self.image.path)
        self.local = locals_by_file(self.image.path, self.symbols)
        self.plt = defaultdict(list)
        self.lines = {}
        assembly = invoke(["objdump", "-dzw", self.image.path]).decode(errors="replace")
        for line in assembly.splitlines():
            stub = re.fullmatch(r"([0-9a-f]+) <([^<>]+)@plt>:", line)
            if stub:
                self.plt[stub[2]].append(int(stub[1], 16))
            row = re.fullmatch(r"\s*([0-9a-f]+):\s*((?:[0-9a-f]{2} )+)\s*(.*)", line)
            if row:
                pc = int(row[1], 16)
                if pc in self.lines:
                    raise Unsupported(f"ambiguous linked instruction at {pc:#x}")
                self.lines[pc] = bytes.fromhex(row[2]), row[3]

    def identity(self):
        if self.path.read_bytes() != self.map:
            raise Unsupported("the linker map changed during measurement")
        return {**self.image.identity(), "map": str(self.path), "map_sha256": sha256(self.map),
                "label": self.label, "text": self.text}

    def resolve(self, index, plt):
        if index not in self.symbols:
            raise Unsupported(f"not a primary symbol at index {index}")
        s = self.symbols[index]
        name, section = s["name"], s["section"]
        if not name or not index:
            raise Unsupported(f"unnamed symbol at index {index}")
        if plt and self.plt[name]:
            addr, how = unique(self.plt[name], name + "@plt"), "linkage stub"
        elif s["section_symbol"] or (s["local"] and (section == ".text" or self.target == "windows")):
            start, size = unique(self.parts[section], f"section {section} in the mapping")
            if s["value"] > size:
                raise Unsupported("symbol outside mapped contribution")
            addr, how = start + s["value"], "section contribution"
            if not s["section_symbol"] and self.labels[name].count(addr) != 1:
                raise Unsupported(f"missing local {name} at mapped offset")
        elif not s["local"]:
            if self.labels[name] or self.target != "linux":
                addr, how = unique(self.labels[name], "resolved " + name), "executable symbol"
            else:
                # A copy relocation can give the executable a versioned
                # definition. Require the default version in the map too.
                pattern = rb"^\s*(0x[\da-f]+)\s+" + re.escape(name.encode()) + rb"@@(\S+)[ \t]*$"
                pos, version = unique(re.findall(pattern, self.map, re.M), "default version of " + name)
                name += "@" + version.decode()
                addr, how = unique(self.labels[name], "resolved " + name), "versioned executable symbol"
                if int(pos, 16) != addr:
                    raise Unsupported(f"different address for {name}")
        else:
            addr, how = unique(self.local[name], "file-local " + name), "local symbol"
        if not 0 <= addr < 2**64:
            raise Unsupported(f"address out of range for {name}")
        return dict(symbol=index, plt=plt, name=name, section=section, address=addr, evidence=how)

    def interval(self, info, before):
        if info["extent"] == "NODUPLICATES contribution":
            raise Unsupported("expected an ordinary .text contribution")
        start, size = info["start"] + info["skip"], info["length"]
        pc = self.text + start
        if not 0 <= self.text <= pc < pc + size <= 2**64:
            raise Unsupported("invalid .text placement")
        if self.labels[info["name"]].count(self.text + info["start"]) != 1:
            raise Unsupported("symbol not at mapped offset")
        offset, linked = self.image.block(pc, size, b"CODE")
        fields, values = [], {}
        proposed = bytearray(before)
        touched = set()
        for record in self.patches:
            at, symbol, plt, add = (record[k] for k in ("at", "symbol", "plt", "addend"))
            if at + 4 <= start or at >= start + size + (15 if record["kind"] == 42 else 0):
                continue
            if record["kind"] == 42:
                raise Unsupported("possible GOTPCRELX instruction relaxation")
            if at < start or at + 4 > start + size or not touched.isdisjoint(range(at, at + 4)):
                raise Unsupported("partial or overlapping relocation")
            touched.update(range(at, at + 4))
            key = symbol, plt
            if key not in values:
                values[key] = self.resolve(symbol, plt)
            i = at - start
            a = int.from_bytes(before[i:i + 4], "little", signed=True) - 4 if add is None else add
            word = (values[key]["address"] + a - (self.text + at)) % 2**64
            if 2**31 <= word < 2**64 - 2**31:
                raise Unsupported("relative destination is out of range")
            proposed[i:i + 4] = (word % 2**32).to_bytes(4, "little")
            fields.append(record)
        if proposed != linked:
            i = next(i for i, (a, b) in enumerate(zip(proposed, linked, strict=True)) if a != b)
            raise Unsupported(f"map does not explain linked byte at {pc + i:#x}")
        info["relocation"] = dict(fields=fields, values=list(values.values()), before=before.hex(),
                                  changes=sum(a != b for a, b in zip(before, linked, strict=True)))
        info["linked"] = dict(**self.identity(), address=pc, offset=offset, bytes=linked.hex())
        return pc, linked
