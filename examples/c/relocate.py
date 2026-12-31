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


def elf_symbols(data):
    sections, _, names = object_tables.elf_headers(data)
    off, count, pool, size = object_tables.elf_names(sections)
    symbols = {}
    for j in range(count):
        pos, flags, _, index, value, _ = struct.unpack_from("<IBBHQQ", data, off + j * 24)
        name = data[pool + pos:pool + size].split(b"\0", 1)[0].decode()
        section = names[sections[index][0]:].split(b"\0", 1)[0].decode() if index < len(sections) else None
        kind = flags & 15
        if kind == 3 and not name:
            name = section
        symbols[j] = dict(name=name, section=section, value=value, local=flags < 16,
                          section_symbol=kind == 3, file=kind == 4, index=index, function=kind == 2)
    return symbols


def coff_symbols(data):
    table = object_tables.coff_names(data)
    _, count, *_ = coff.HEADER.unpack_from(data)
    pool = coff.checked_slice(data, *table[2:4])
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
    for j, raw, value, index, ty, kind in coff.symbols(data, *table[:2]):
        name = raw.decode()
        section = sections.get(index)
        symbols[j] = dict(name=name, section=section, value=value, local=kind == 3,
                          section_symbol=name == section, file=False, index=index, function=ty == 0x20)
    return symbols


def records(target, data, table):
    """Keep ELF addends unsigned on the wire, just as they appear in the file."""
    result = []
    offset, n = table[-2:]
    for j in range(n):
        addend = None
        if target == "linux":
            pos, kind, sym, addend = struct.unpack_from("<QIIQ", data, offset + j * 24)
            if kind not in (2, 4, 9, 41, 42):
                raise Unsupported(f"unhandled ELF relocation {kind} at {pos:#x}")
        else:
            pos, sym, kind = coff.RELOC.unpack_from(data, offset + j * coff.RELOC.size)
            if kind != 4:
                raise Unsupported(f"unhandled COFF relocation {kind} at {pos:#x}")
        if pos + 4 > table[3] or sym >= table[5]:
            raise Unsupported("text relocation outside table bounds")
        via = "direct" if addend is None or kind == 2 else ("plt" if kind == 4 else "got")
        result.append(dict(at=pos, kind=kind, symbol=sym, via=via, addend=addend))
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


class NoSlot(Unsupported):
    """No proposed pointer slot for this reference."""


def local_slot(image, name, dest, start, size):
    """Find the local address via RELATIVE in .rela.dyn, independent of the text displacement."""
    data = image.read_bytes()
    rows, _, names = object_tables.elf_headers(data)
    dyn = unique((r for r in rows if names[r[0]:].startswith(b".rela.dyn\0")), ".rela.dyn")
    if dyn[1] != 4 or dyn[9] != 24 or dyn[5] % 24 or dyn[4] + dyn[5] > len(data):
        raise Unsupported("expected ELF64 RELA rows")
    matches = []
    for i in range(dyn[4], dyn[4] + dyn[5], 24):
        at, kind, symbol, addend = struct.unpack_from("<QIIQ", data, i)
        if start <= at and at + 8 <= start + size and (kind, symbol, addend) == (8, 0, dest):
            matches.append((at, dict(offset=i, raw=data[i:i + 24].hex(), addend=addend)))
    if not matches:
        raise NoSlot("no dynamic GOT slot for " + name)
    return unique(matches, "RELATIVE slot for " + name)


def got_slot(image, name, definitions):
    """Require a unique GLOB_DAT or local RELATIVE location in .got."""
    sections = []
    for line in invoke(["objdump", "-h", image]).splitlines():
        row = line.split()
        if len(row) == 7 and row[1] == b".got":
            sections.append((int(row[3], 16), int(row[2], 16)))
    start, size = unique(sections, ".got section")
    matches = []
    for line in invoke(["objdump", "-R", image]).splitlines():
        row = line.split()
        if len(row) == 3 and row[1] == b"R_X86_64_GLOB_DAT" and row[2].split(b"@")[0] == name.encode():
            matches.append(int(row[0], 16))
    loader = None
    if matches:
        slot = unique(matches, "GLOB_DAT slot for " + name)
    elif len(definitions) == 1:
        slot, loader = local_slot(image, name, definitions[0], start, size)
    else:
        raise NoSlot(f"no GLOB_DAT slot for {name}")
    if not (slot % 8 == 0 and start <= slot and slot + 8 <= start + size):
        raise Unsupported("expected an aligned GOT slot")
    return slot, loader


class Mapping:
    def __init__(self, obj, data, exe, path, label=None):
        self.path = path.resolve(strict=True)
        self.map = self.path.read_bytes()
        self.label = label or str(obj.resolve(strict=True))
        self.parts = contributions(self.map, self.label)
        if not self.parts:
            raise Unsupported(f"no contributions for {self.label} in the linker map")
        self.data = data
        self.sections = {}
        if data.startswith(b"\x7fELF\x02\x01"):
            self.target = "linux"
            self.symbols = elf_symbols(data)
        elif data.startswith(b"\x64\x86"):
            self.target = "windows"
            self.symbols = coff_symbols(data)
        else:
            raise Unsupported("expected AMD64 ELF or COFF")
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
                "label": self.label}

    def directory(self, name):
        hit = unique((s for s in self.symbols.values() if s["function"] and s["name"] == name and s["index"] > 0),
                     "function named " + name)
        label, i = hit["section"], hit["index"]
        if i not in self.sections:
            text, length = unique(self.parts[label], f"{label} contribution for {self.label}")
            read = object_tables.elf if self.target == "linux" else object_tables.coff
            table = read(self.data, i)
            if length != table[3]:
                raise Unsupported("the mapped section length differs from the object")
            self.sections[i] = (table, label, text, records(self.target, self.data, table))
        return self.sections[i][0]

    def resolve(self, index, via):
        if index not in self.symbols:
            raise Unsupported(f"not a primary symbol at index {index}")
        s = self.symbols[index]
        name, section = s["name"], s["section"]
        if not name or not index:
            raise Unsupported(f"unnamed symbol at index {index}")
        loader = None
        if via == "got":
            addr, loader = got_slot(self.image.path, name, self.labels[name])
            how = "RELATIVE slot" if loader else "GLOB_DAT slot"
        elif via == "plt" and self.plt[name]:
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
        value = dict(symbol=index, via=via, name=name, section=section, address=addr, evidence=how)
        if loader:
            value["loader"] = loader
        return value

    def interval(self, info, before):
        if info["extent"] == "NODUPLICATES contribution":
            raise Unsupported("expected an ordinary executable section")
        table, label, text, patches = self.sections[info["section"]]
        start, size = info["start"] + info["skip"], info["length"]
        pc = text + start
        if not 0 <= text <= pc < pc + size <= 2**64:
            raise Unsupported("invalid executable section placement")
        if self.labels[info["name"]].count(text + info["start"]) != 1:
            raise Unsupported("symbol not at mapped offset")
        offset, linked = self.image.block(pc, size, b"CODE")
        fields, values, relaxed = [], {}, []
        proposed = bytearray(before)
        touched = set()
        for record in patches:
            at, symbol, via, add = (record[k] for k in ("at", "symbol", "via", "addend"))
            relax = record["kind"] in (41, 42)
            if at + 4 <= start or at >= start + size + (15 if relax else 0):
                continue
            if relax and (at < start + (3 if record["kind"] == 42 else 2) or at >= start + size):
                raise Unsupported("possible GOTPCRELX rewrite crossing interval boundary")
            if at < start or at + 4 > start + size or not touched.isdisjoint(range(at, at + 4)):
                raise Unsupported("partial or overlapping relocation")
            touched.update(range(at, at + 4))
            i = at - start
            key = symbol, via
            if key not in values:
                try:
                    values[key] = self.resolve(symbol, via)
                except NoSlot:
                    # GNU ld may bind a pointer load directly in the executable.
                    # Propose this using the *input* opcode and symbol definition.
                    if not (record["kind"] == 42 and add == 2**64 - 4 and i >= 3
                            and before[i - 3] in (0x48, 0x4C) and before[i - 2] == 0x8B
                            and before[i - 1] & 0xC7 == 5
                            and all(r["at"] + 7 <= at or r["at"] >= at for r in patches)):
                        raise
                    key = symbol, "direct"
                    record = dict(record, via="direct")
                    values[key] = self.resolve(*key)
                    proposed[i - 2] = 0x8D
                    relaxed.append(at)
            a = int.from_bytes(before[i:i + 4], "little", signed=True) - 4 if add is None else add
            word = (values[key]["address"] + a - (text + at)) % 2**64
            if 2**31 <= word < 2**64 - 2**31:
                raise Unsupported("relative destination is out of range")
            proposed[i:i + 4] = (word % 2**32).to_bytes(4, "little")
            fields.append(record)
        if proposed != linked:
            i = next(i for i, (a, b) in enumerate(zip(proposed, linked, strict=True)) if a != b)
            raise Unsupported(f"map does not explain linked byte at {pc + i:#x}")
        info["relocation"] = dict(section=label, table=list(table), fields=fields, relaxed=relaxed,
                                  values=list(values.values()), before=before.hex(),
                                  changes=sum(a != b for a, b in zip(before, linked, strict=True)))
        info["linked"] = dict(**self.identity(), text=text, address=pc, offset=offset, bytes=linked.hex())
        return pc, linked
