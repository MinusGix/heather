"""Locate a caller, a normal call and a tail call in an lld shared library.

Use symbol addresses, independent of the actual displacement bytes. Heather
checks the proposed instructions, byte slices and both transfers. The
programs used here have no import stubs or indirect calls.
"""

from dataclasses import dataclass
import os
from pathlib import Path
import struct

from k1 import require
from linked_image import Image
import object_tables as tables
from pe_exports import Region, read_image
from read import invoke, sha256
from record_build import BUILDS, command
import relocate


def elf(data, names):
    sections, _, strings = tables.elf_headers(data)
    i = tables.single(j for j, row in enumerate(sections) if strings[row[0]:].startswith(b".text\0"))
    _, kind, flags, addr, offset, size, *_ = sections[i]
    require((kind, flags) == (1, 6), "expected executable .text")
    exports = {}
    for sym in relocate.elf_symbols(data).values():
        if sym["index"] == i and sym["function"] and not sym["local"]:
            require(sym["name"] not in exports, "ambiguous text symbol")
            exports[sym["name"]] = sym["value"]
    require(sorted(exports) == sorted(names), "unexpected ELF definitions")
    return Region(addr, size, offset, size), exports, 0


def pe(data, names):
    _, exports, text, _ = read_image(data, names)
    header, = struct.unpack_from("<I", data, 0x3c)
    base, = struct.unpack_from("<Q", data, header + 24 + 24)
    return text, exports, base


def observe(path, linux, names):
    image = Image(path, "linux" if linux else "windows")
    text, exports, base = (elf if linux else pe)(image.payload, names)
    pos, code = image.block(base + text.rva, text.size, b"CODE")
    require(pos == text.offset and len(code) <= text.raw, "text mapping disagrees with objdump")
    if linux:
        for name, address in exports.items():
            require(address == image.address(name), f"objdump disagrees about {name}")
    return dict(**image.identity(), offset=pos, start=text.rva, text=code.hex(), exports=exports)


def compile_caller(data, key, out, opt):
    path = out / (key + ".o")
    args = [*command(key), "-std=c17", "-pedantic-errors", "-" + opt, "-c", "-x", "c", "-", "-o", str(path)]
    invoke(args, data)
    return dict(path=str(path), sha256=sha256(path.read_bytes()), build=key, command=args,
                model="lp64" if BUILDS[key] == "linux" else "llp64",
                compiler=invoke([args[0], "--version"]).decode().splitlines()[0])


def existing(path, i, models):
    path = path.resolve(strict=True)
    data = path.read_bytes()
    if data.startswith(b"\x7fELF"):
        require(struct.unpack_from("<HH", data, 16) == (1, 62), "expected a relocatable x86-64 ELF caller")
        model = "lp64"
    else:
        require(data.startswith(b"\x64\x86"), "expected a relocatable x86-64 ELF or COFF caller")
        model = "llp64"
    require(model in models, f"{path} needs --model {model} or both")
    return dict(path=str(path), sha256=sha256(data), build=f"existing{i}", model=model)


def library(out, name, linux, names, objects):
    folder = out / name
    folder.mkdir()
    path = folder / ("driver.so" if linux else "driver.dll")
    if linux:
        args = [os.environ.get("LD_LLD", "ld.lld"), "-o", str(path), "-shared", "-Bsymbolic-functions",
                "--build-id=none", "--no-undefined"]
    else:
        args = [os.environ.get("LLD_LINK", "lld-link"), "/dll", "/noentry", "/nodefaultlib", "/timestamp:0",
                *("/export:" + n for n in names), "/out:" + str(path), "/opt:noref,noicf"]
    args.extend(o["path"] for o in objects)
    invoke(args)
    image = observe(path, linux, names)
    return dict(**image, command=args, linker=invoke([args[0], "--version"]).decode().splitlines()[0])


def callee_bytes(item):
    row = item["symbol"]
    data = Path(item["path"]).read_bytes()
    start = row["offset"]
    code = data[start:start + row["length"]]
    require(sha256(code) == row["bytes_sha256"], "object slice changed")
    return code


@dataclass(frozen=True)
class Transfer:
    next: int
    delta: int
    dest: int
    symbol: int
    index: int

    @property
    def disp(self):
        return self.delta - self.next


@dataclass(frozen=True)
class Caller:
    form: str
    entry: int
    first: Transfer
    last: Transfer


def locate(image, names, caller, one, two):
    linux = caller["model"] == "lp64"
    source = Path(caller["path"]).read_bytes()
    table = (tables.elf if linux else tables.coff)(source)
    symbols = (relocate.elf_symbols if linux else relocate.coff_symbols)(source)
    places = relocate.records("linux" if linux else "windows", source, table)
    require(len(places) == 2, "expected two relative relocations")
    exports = image["exports"]
    entry = exports[names[0]]
    text = bytes.fromhex(image["text"])

    def at(addr, n):
        i = addr - image["start"]
        require(0 <= i and i + n <= len(text), "function outside .text")
        return text[i:i + n]

    name = tables.single(s for s in symbols.values() if s["name"] == names[0])
    require(name["index"] == table[0] and name["value"] == 0 and not name["local"],
            "expected an external caller at the start of .text")
    body = bytearray(source[table[2]:table[2] + table[3]])
    calls = []
    for i, (label, obj, opcode) in enumerate(zip(names[1:], (one, two), (0xe8, 0xe9), strict=True)):
        reloc = places[i]
        position = reloc["at"]
        slot = symbols[reloc["symbol"]]
        require(slot["name"] == label == obj["symbol"]["name"] and slot["index"] == 0 and not slot["local"],
                f"expected an external reference to {label}")
        require(reloc["kind"] == 4 and reloc["addend"] == ((1 << 64) - 4 if linux else None),
                "unexpected relocation or addend")
        require(0 < position and body[position - 1:position + 4] == bytes([opcode, 0, 0, 0, 0]),
                f"unexpected relocation field for {label}")
        addr = exports[label]
        raw = callee_bytes(obj)
        require(at(addr, len(raw)) == raw, f"linked {label} differs from its object")
        x = Transfer(position + 4, addr - entry, addr, reloc["symbol"], i)
        require(0 <= x.disp < 1 << 31, "expected forward call and tail jump")
        body[position:x.next] = x.disp.to_bytes(4, "little")
        calls.append(x)
    size = calls[-1].next
    require(at(entry, size) == body[:size], "linked caller differs after both relocations")
    form = "sysv" if linux else ("win_si" if body[0] == 0x56 else "win_bx")
    return Caller(form, entry, *calls)
