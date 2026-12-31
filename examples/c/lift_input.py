"""Propose an instruction partition of a C function in an x86-64 object.

Names and instruction spellings only help find a proposal. Proof terms
use the literal object, the selected name and the instruction bytes.
"""

from pathlib import Path
import re
import struct

import coff_ranges as coff
from compile_commands import Unsupported
from k1 import require
from linked_image import Image
import object_tables
from read import invoke, sha256


def ordinary(data, name, target, directory=None):
    if target == "linux":
        directory = directory or object_tables.elf(data)
        # nm also reports T/t in .text.unlikely, .text.exit, etc.
        # Do not apply .text's relocations to an offset in another section.
        _, _, _, _, table, count, pool, size, _, _ = directory
        names = data[pool:pool + size]
        key = name.encode() + b"\0"
        rows = (struct.unpack_from("<IBBHQQ", data, table + i * 24) for i in range(count))
        matches = [(flags, section, value, n) for pos, flags, _, section, value, n in rows
                   if names.startswith(key, pos)]
        if len(matches) != 1:
            raise Unsupported(f"expected one ELF symbol, found {len(matches)}")
        (flags, section, start, limit), = matches
        if section != directory[0]:
            raise Unsupported(f"ELF symbol outside .text in section {section}")
        if flags not in (2, 18) or not limit:
            raise Unsupported("expected a sized local or global ELF function")
        local = flags == 2
    else:
        # Auxiliary rows contain data, not new symbol starts. Bound the
        # interval by every primary symbol in .text, not just functions.
        directory = directory or object_tables.coff(data)
        rows = list(coff.symbols(data, *directory[4:6]))
        section = directory[0]
        matches = [(at, kind) for _, key, at, sec, ty, kind in rows
                   if sec == section and key == name.encode() and ty == 0x20 and kind in (2, 3)]
        if len(matches) != 1:
            raise Unsupported(f"expected one COFF function in .text, found {len(matches)}")
        (start, storage), = matches
        limit = min([directory[3], *(at for _, _, at, sec, _, _ in rows if sec == section and at > start)]) - start
        local = storage == 3
    if limit <= 0 or start + limit > directory[3]:
        raise Unsupported("symbol outside the text section")
    return directory, start, limit, local


def patches(data, target, directory, at, size):
    offset, count = directory[-2:]
    for i in range(count):
        if target == "linux":
            pos, kind = struct.unpack_from("<QI", data, offset + 24 * i)
            if kind not in (2, 4, 42):
                raise Unsupported(f"unhandled ELF text relocation {kind} at {pos:#x}")
            margin = 15 if kind == 42 else 0
        else:
            pos, _, kind = coff.RELOC.unpack_from(data, offset + coff.RELOC.size * i)
            if kind != 4:
                raise Unsupported(f"unhandled COFF text relocation {kind} at {pos:#x}")
            margin = 0
        if at < pos + 4 and pos < at + size + margin:
            raise Unsupported(f"text relocation at {pos:#x} can change the selected instructions")


def site(path, data, name, skip, length, *, mapping=None):
    if not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9.]*", name):
        raise Unsupported("expected an ASCII function name")
    if skip < 0 or (length is not None and length <= 0):
        raise Unsupported("use a nonnegative offset and a positive length")
    if data.startswith(b"\x7fELF\x02\x01"):
        target, abi, part = "linux", "sysv", None
    elif data.startswith(b"\x64\x86"):
        target, abi = "windows", "windows"
        try:
            part = coff.packaged(data, name)
        except ValueError:
            # A static symbol is not an external COMDAT key.
            part = None
    else:
        raise Unsupported("expected an ELF64 little-endian or AMD64 COFF object")
    place = dict(file=str(path), object_sha256=sha256(data), name=name, target=target, abi=abi, skip=skip)
    if part:
        if skip or length not in (None, part.length):
            raise Unsupported("a packaged function requires the entire contribution")
        row = coff.SECTION.unpack_from(data, coff.HEADER.size + (part.section - 1) * coff.SECTION.size)
        if row[7]:
            raise Unsupported(f"packaged section {part.section} has {row[7]} relocation(s)")
        return dict(**place, binding="external", start=0, length=part.length, offset=part.offset,
                    bound=part.length, section=part.section, extent="NODUPLICATES contribution")
    section = mapping.directory(name) if mapping is not None else None
    directory, start, limit, local = ordinary(data, name, target, section)
    n = limit - skip if length is None else length
    if n <= 0 or skip + n > limit:
        raise Unsupported(f"requested interval does not fit the symbol bound of {limit} bytes")
    if mapping is None:
        patches(data, target, directory, start + skip, n)
    exact = target == "linux" and n == limit
    return dict(**place, binding="local" if local else "external", start=start, length=n, bound=limit,
                offset=directory[2] + start + skip, section=directory[0],
                extent="ELF symbol" if exact else "bounded interval")


def proposed(path, info):
    """Read the boundaries from the beginning of the symbol, including for an interior selection."""
    args = ["objdump", "-dzw", "-j", ".text", "--disassemble=" + info["name"], path]
    rows = {}
    for line in invoke(args).decode("ascii", errors="replace").splitlines():
        match = re.fullmatch(r"\s*([0-9a-f]+):\s*((?:[0-9a-f]{2} )+)\s*(.*)", line)
        if match:
            pc = int(match[1], 16)
            if pc in rows:
                raise Unsupported(f"ambiguous instruction at {pc:#x}")
            rows[pc] = bytes.fromhex(match[2]), match[3]
    return rows


def partition(rows, at, body):
    lines = []
    pc = at
    while pc < at + len(body):
        if pc not in rows:
            raise Unsupported(f"no instruction boundary at section offset {pc:#x}")
        raw, hint = rows[pc]
        if not 1 <= len(raw) <= 15 or not body.startswith(raw, pc - at):
            raise Unsupported(f"truncated or different instruction at section offset {pc:#x}")
        lines.append(dict(offset=pc - at, bytes=raw.hex(), hint=hint))
        pc += len(raw)
    if not lines:
        raise Unsupported("empty interval")
    return lines


def direct(lines, at):
    """Hints for the relative destinations computed by Heather's Instr::flow."""
    targets = []
    for row in lines:
        text = row["hint"]
        match = re.search(r"(?:^|\s)(j[a-z]+|callq?)\s+([0-9a-f]+)(?:\s|$)", text)
        if match and match[1] not in ("jcxz", "jecxz", "jrcxz"):
            targets.append((int(match[2], 16) - at) % (1 << 64))
    starts = {r["offset"] for r in lines}
    return targets, all(t in starts for t in targets)


def linked(path, info, body):
    exe = Image(Path(path), info["target"])
    address = exe.address(info["name"]) + info["skip"]
    offset, observed = exe.block(address, len(body), b"CODE")
    if observed != body:
        raise Unsupported(f"linked bytes at {address:#x} differ from the unpatched interval")
    return {**exe.identity(), "address": address, "offset": offset, "bytes": observed.hex()}


def profile(text, requested):
    """Only propose feature premises. A wrong guess cannot establish a decode."""
    features = set()
    if text.startswith("cmov"):
        features.add("cmov")
    if "%xmm" in text:
        features.update(("sse", "sse2"))
    # These feature-gated instructions have no explicit XMM operand.
    if text in ("mfence", "lfence"):
        features.add("sse2")
    if text == "sfence":
        features.add("sse")
    for op, feature in [("popcnt", "popcnt"), ("lzcnt", "lzcnt"), ("tzcnt", "bmi1")]:
        if text.startswith(op):
            features.add(feature)
    if requested and not re.search(r"(?:^|\s)(?:nop\w*|xchg\s+%ax,%ax)\b", text):
        features.update(requested)
    return sorted(features)


def read(path, name, skip=0, length=None, image=None, features=(), *, mapping=None):
    if any(not re.fullmatch("[a-z][a-zA-Z0-9_]*", key) for key in features):
        raise Unsupported("expected a processor feature name")
    path = path.resolve(strict=True)
    data = path.read_bytes()
    info = site(path, data, name, skip, length, mapping=mapping)
    at = info["start"] + skip
    body = data[info["offset"]:info["offset"] + info["length"]]
    if len(body) != info["length"]:
        raise Unsupported("truncated object")
    if mapping is None:
        lines = partition(proposed(path, info), at, body)
    else:
        require(image and Path(image).resolve() == mapping.image.path, "different linked image")
        at, body = mapping.interval(info, body)
        lines = partition(mapping.lines, at, body)
    targets, internal = direct(lines, at)
    require(path.read_bytes() == data, "object changed during inspection")
    for r in lines:
        r["features"] = profile(r["hint"], features)
    info.update(lines=lines, bytes_sha256=sha256(body), targets=targets, internal=internal,
                features=sorted({f for r in lines for f in r["features"]}))
    if image and mapping is None:
        info["linked"] = linked(image, info, body)
    return info, data
