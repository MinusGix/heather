#!/usr/bin/env python3
"""Find floating memory images whose DataView reading survives a change of byte order."""
import argparse
import math
import struct

FORMATS = {16: ("e", 5), 32: ("f", 8), 64: ("d", 11)}


class Enumeration:
    """The indexing of Endian::point and Endian::rank."""

    def __init__(self, bits):
        self.kind, e = FORMATS[bits]
        self.w = bits // 16
        self.base = 1 << (bits // 2)
        self.d = self.base >> e  # High halves with all exponent bits set.
        self.p = self.d // 2
        self.l = self.base // 2 - self.p
        self.total = self.base + self.d * (self.d - 1)

    def at(self, i):
        return (self.l if i < self.p else 2 * self.l) + i

    def index(self, x):
        return x - (self.l if x < self.base // 2 else 2 * self.l)

    def point(self, i):
        if type(i) is not int or not 0 <= i < self.total:
            raise ValueError(f"index must be between 0 and {self.total - 1}")
        if i < self.base:
            x = y = i
        else:
            row, col = divmod(i - self.base, self.d - 1)
            x, y = self.at(row), self.at(col + int(col >= row))
        return x.to_bytes(self.w, "big") + y.to_bytes(self.w, "little")

    def readings(self, raw):
        if len(raw) != self.w * 2:
            raise ValueError(f"expected {self.w * 2} bytes in memory order")
        return struct.unpack(">" + self.kind, raw)[0], struct.unpack("<" + self.kind, raw)[0]

    def rank(self, raw):
        # Determine agreement using the independent IEEE codecs before
        # calculating any indices. Preserve the sign of zero.
        a, b = self.readings(raw)
        if not ((math.isnan(a) and math.isnan(b)) or a.hex() == b.hex()):
            return None
        x = int.from_bytes(raw[:self.w], "big")
        y = int.from_bytes(raw[self.w:], "little")
        if x == y:
            return x
        row, col = self.index(x), self.index(y)
        i = self.base + row * (self.d - 1) + col - int(col > row)
        if self.point(i) != raw:
            raise ValueError("unexpected pair of prefixes")
        return i


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bits", type=int, choices=FORMATS)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--index", type=int, help="zero-based position in the enumeration")
    source.add_argument("--bytes", help="hexadecimal bytes in memory order")
    args = parser.parse_args()
    e = Enumeration(args.bits)
    try:
        raw = e.point(args.index) if args.index is not None else bytes.fromhex(args.bytes)
        i = e.rank(raw)
    except ValueError as error:
        parser.error(str(error))
    a, b = e.readings(raw)
    print(f"{raw.hex(' ')} gives {a!r} big endian and {b!r} little endian")
    print("readings differ" if i is None else f"index {i} of {e.total} (zero-based)")


if __name__ == "__main__":
    main()