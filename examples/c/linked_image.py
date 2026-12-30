"""Read linked bytes from an ELF or PE file. Trust GNU objdump for its symbol and section map."""

import re

from k1 import require
from read import Unsupported, invoke, sha256


class Image:
    def __init__(self, path, target):
        self.path = path.resolve()
        self.payload = path.read_bytes()
        table = invoke(["objdump", "-h", self.path])
        fmt = b"elf64-x86-64" if target == "linux" else b"pei-x86-64"
        if b"file format " + fmt + b"\n" not in table:
            raise Unsupported(f"wrong linked image format for {target}")
        self.sections = []
        lines = table.splitlines()
        for i, row in enumerate(lines[:-1]):
            cols = row.split()
            if len(cols) == 7 and cols[0].isdigit():
                size, addr, _, off = [int(x, 16) for x in cols[2:6]]
                self.sections.append((addr, addr + size, off, set(lines[i + 1].strip().split(b", "))))

    def block(self, pos, size, kind):
        locations = [(pos - lo + off, flags) for lo, hi, off, flags in self.sections
                     if lo <= pos and pos + size <= hi and b"ALLOC" in flags]
        if len(locations) != 1:
            raise Unsupported(f"no unique section at {pos:#x}")
        at, flags = locations[0]
        if not {b"CONTENTS", b"LOAD", b"READONLY", kind} <= flags or at + size > len(self.payload):
            raise Unsupported(f"unexpected linked section at {pos:#x}")
        return at, self.payload[at:at + size]

    def address(self, name):
        dump = invoke(["objdump", "-d", "--disassemble=" + name, self.path])
        matches = re.findall(rb"^([0-9a-f]+) <" + re.escape(name.encode()) + rb">:", dump, re.M)
        if len(matches) != 1:
            raise Unsupported(f"expected one linked definition of {name}")
        return int(matches[0], 16)

    def identity(self):
        if self.path.read_bytes() != self.payload:
            raise Unsupported("image changed during measurement")
        return {"image": str(self.path), "sha256": sha256(self.payload)}


def listing(exe, addr, data):
    # Only presentation and a check that the boundary is between instructions.
    cmd = ["objdump", "-d", "-w", "-M", "intel", "--start-address=" + hex(addr),
           "--stop-address=" + hex(addr + len(data) + 15), exe]
    lines = invoke(cmd).decode().splitlines()
    rows, offset = [], 0
    for line in lines:
        match = re.fullmatch(r"\s*([0-9a-f]+):\t([ 0-9a-f]+)\t(.+)", line)
        if match:
            raw = bytes.fromhex(match[2])
            require(int(match[1], 16) == addr + offset, "unexpected disassembly address")
            if offset == len(data):
                return rows
            require(raw and data[offset:offset + len(raw)] == raw, "cut falls inside instruction or bytes differ")
            rows.append({"offset": offset, "hex": raw.hex(" "), "instruction": " ".join(match[3].split())})
            offset += len(raw)
    raise ValueError("missing end of prefix")
