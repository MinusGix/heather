"""Recover candidate control flow, code and signed jump-table words from a Windows image.

GNU objdump suggests boundaries and labels. The Windows proof checks
instruction decoding, bounds, loaded words and every destination.
"""

from pathlib import Path
import re
import struct

from dispatch_source import MAIN, WRITE
from k1 import require
from linked_image import Image
from read import invoke


def listing(image, name):
    pc = image.address(name)
    text = invoke(["objdump", "-dw", "-M", "intel", "--disassemble=" + name, image.path]).decode()
    lines = []
    end = pc
    for m in re.finditer(r"^\s*([\da-f]+):\t([^\t]+)\t(.*)$", text, re.M):
        addr = int(m[1], 16)
        data = bytes.fromhex(m[2])
        require(addr == end and data, "gaps in disassembly")
        tokens = m[3].split()
        op = "nop" if "nop" in tokens else tokens[0]
        target = None
        if op.startswith("j") and re.fullmatch(r"[a-f0-9]+", tokens[1]):
            target = int(tokens[1], 16) - pc
        lines.append(dict(offset=addr - pc, data=data.hex(), op=op, text=" ".join(tokens), target=target))
        end += len(data)
    # Exclude padding after the final return. Retain all internal padding.
    while lines and lines[-1]["op"] == "nop":
        lines.pop()
    code = b"".join(bytes.fromhex(row["data"]) for row in lines)
    offset, raw = image.block(pc, len(code), b"CODE")
    require(raw == code, "unexpected linked instructions")
    return dict(name=name, pc=pc, offset=offset, lines=lines, code=raw.hex())


def window(image, listing, index):
    lines = listing["lines"]
    line = lines[index]
    pc = listing["pc"]
    lea = bytes.fromhex(line["data"])
    require(len(lea) == 7 and lea[:2] == b"\x48\x8d", "expected a RIP-relative table address")
    start = line["offset"] + 7 + int.from_bytes(lea[3:], "little", signed=True)
    cmp = next((i for i in range(index - 2, index - 9, -1) if lines[i]["op"] == "cmp"), None)
    require(cmp is not None and cmp > 0, "expected an upper bound before the table")
    _, args = lines[cmp]["text"].split()
    count = int(args.split(",")[1], 0) + 1
    require(0 < count <= 1024, "unexpected extent")
    transform = lines[cmp - 1]["text"]
    if transform.startswith("lea edx,[rcx-"):
        lo, source = int(transform.split("-")[1][:-1], 16), "rdx"
    elif transform.startswith("sub ecx,"):
        lo, source = int(transform.split(",")[1], 0), "rcx"
    elif transform.startswith("add ecx,"):
        lo, source = 2 ** 32 - int(transform.split(",")[1], 0), "rcx"
    elif transform == "dec ecx":
        lo, source = 1, "rcx"
    else:
        require(lines[index + 1]["text"] == "mov ecx,ecx", "no index conversion")
        lo, source = 0, "ecx"
    offset, raw = image.block(pc + start, 4 * count, b"DATA")
    slots = [word for word, in struct.iter_unpack("<i", raw)]
    steps = {step["offset"]: step for step in lines}
    ends = {}
    preset = None
    for d in slots:
        dest = start + d
        jump = steps[dest]
        op = bytes.fromhex(jump["data"])
        if op == b"\xc3":
            prior = next(r for r in lines[:index] if r["text"].startswith("mov eax,"))
            preset = int(prior["text"].split(",")[1], 16)
            value = None
        else:
            require(op[:1] == b"\xb8" and len(op) == 5 and steps[dest + 5]["data"] == "c3",
                    "expected a constant return")
            value = int.from_bytes(op[1:], "little")
        ends[dest] = value
    return dict(offset=line["offset"], table=start, file_offset=offset, lo=lo, count=count, source=source,
                preset=preset, data=raw.hex(), slots=slots, exits=sorted(ends.items()))


def measured(exe):
    image = Image(Path(exe), "windows")
    main, caller = listing(image, MAIN), listing(image, WRITE)
    windows = [window(image, main, i) for i, step in enumerate(main["lines"])
               if step["op"] == "lea" and "rip" in step["text"]]
    require(windows and all(w["table"] > 0 for w in windows), "expected tables after the code")
    # A small dense group may use a bit mask rather than a memory
    # access. Stop after subtracting its first key. The branch proof
    # must show the resulting range and the saved original input.
    for i, step in enumerate(main["lines"]):
        if step["text"] != "shl rdx,cl":
            continue
        before = main["lines"][i - 2]
        lo = int(before["text"].split("-")[1][:-1], 0)
        k, = [n for n, s in enumerate(main["lines"]) if s["target"] == before["offset"]]
        require(main["lines"][k-1]["text"] == f"cmp ecx,{lo-1:#x}", "unexpected lower bound")
        hi = int(main["lines"][k-3]["text"].split(",")[1], 0)
        require(0 < hi - lo < 64, "unexpected bit-test extent")
        windows.append(dict(bitset=True, offset=main["lines"][i-1]["offset"], lo=lo, count=hi-lo+1,
                            source="rcx", preset=None))
    return dict(**image.identity(), main=main, caller=caller, windows=windows)
