"""Independent byte and value checks for integer String inputs to all TypedArrays."""
from dataclasses import dataclass
import math
import re
import struct

import element_table
from source import SNAPSHOT
from source_map import source_table

TARGET_TEXT = "-4295033089"
CLOSER = "-4295033088"
ROWS = element_table.read(source_table(SNAPSHOT.read_text(encoding="utf-8"), element_table.TABLE))


@dataclass(frozen=True)
class Case:
    text: str

    def input(self):
        return self.text, [row.name for row in ROWS]


def cases():
    # Include each order-sensitive boundary and the shoulders of the
    # binary32 rounding cell in the proof. No nonintegral input can
    # be used as a string with the two BigInt lanes.
    points = {0, 1, 2, 254, 255, 256, 257, 65503, 65504, 65519, 65520, 65521}
    for k in (7, 8, 15, 16, 31, 32, 53, 63, 64):
        points.update((1 << k) + d for d in (-1, 0, 1))
    base = (1 << 32) + (1 << 16)
    points.update(base + d for d in (-1, 0, 1, 127, 128, 129, 254, 255, 256, 257, 258, 511, 512, 513, 768))
    points.update((1 << 64) + d for d in (-1025, -1024, -1023, 2047, 2048, 2049))
    inputs = [TARGET_TEXT, CLOSER, "-0", "+0", " -0004295033089 ", "-429503308", "", " \t", "\ufeff-4295033089\n"]
    for n in sorted(points):
        inputs.extend((str(n), str(-n), hex(n)))
    for n in (0, 255, 65520, -int(TARGET_TEXT), (1 << 64) - 1):
        inputs.extend((oct(n), bin(n)))
    return [Case(s) for s in dict.fromkeys(inputs)]


def inputs(text):
    stripped = text.strip(" \t\n\ufeff") or "0"
    if not re.fullmatch(r"[+-]?[0-9]+|0(?:b[01]+|o[0-7]+|x[0-9a-fA-F]+)", stripped):
        raise ValueError(f"outside the integer fixtures: {text!r}")
    base = 0 if stripped[:2] in ("0b", "0o", "0x") else 10
    z = int(stripped, base)
    # This oracle covers only decimal integers with no rounding
    # latitude and unsigned non-decimal integers.
    if base == 10 and abs(z) >= 10**20:
        raise ValueError("review the decimal rounding choices first")
    x = -0.0 if not z and stripped.startswith("-") else float(z)
    return z, x


def value(row, z, x):
    width = row.size
    if row.tag.startswith("float"):
        fmt = {2: ">e", 4: ">f", 8: ">d"}[width]
        try:
            raw = struct.pack(fmt, x)
        except OverflowError:
            raw = struct.pack(fmt, math.copysign(math.inf, x))
        read, = struct.unpack(fmt, raw)
    else:
        bigint = row.tag.startswith("big")
        signed = row.tag.startswith(("int", "bigint"))
        whole = z if bigint else int(x)
        if row.tag == "uint8clamped":
            whole = min(255, max(0, whole))
        raw = (whole % (1 << (width * 8))).to_bytes(width, "big")
        read = int.from_bytes(raw, "big", signed=signed)
        if bigint:
            return f"{read}n", raw
    return struct.pack(">d", read).hex(), raw


def predict(case, half=True):
    z, x = inputs(case.text)
    seen = []
    rows = []
    for row in ROWS:
        if row.tag == "float16" and not half:
            rows.append(None)
            continue
        tag, raw = value(row, z, x)
        seen.append(tag)
        views = [] if row.tag == "uint8clamped" else [
            ["a5" + data.hex() + "a5", tag] for data in (raw, raw[::-1])
        ]
        rows.append([tag, raw.hex(), seen.index(tag), views])
    return rows


def observation(result):
    if type(result) is not list or len(result) != len(ROWS):
        raise ValueError("expected one reading per constructor")
    for row, entry in zip(ROWS, result, strict=True):
        if row.tag == "float16" and entry is None:
            continue
        if type(entry) is not list or len(entry) != 4 or type(entry[2]) is not int:
            raise ValueError(f"invalid reading for {row.name}")
    return result


def disagreements(samples, results):
    support = {all(entry is not None for entry in row) for row in results}
    if len(support) != 1:
        raise ValueError("Float16 support changed between cases")
    half = support.pop()
    errors = []
    for case, actual in zip(samples, results, strict=True):
        for lane, expected, seen in zip(ROWS, predict(case, half), actual, strict=True):
            if expected != seen:
                errors.append((case.text, lane.name, expected, seen))
    return half, errors
