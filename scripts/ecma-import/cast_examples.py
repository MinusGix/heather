#!/usr/bin/env python3
"""Look up an input to Math.f16round by index or recover its index from a Number.

The numbering follows HalfTrial::point. For the inverse, first compute both
conversions with Python's IEEE codecs, then recover the smaller endpoint.
"""
import argparse
import math
import re
import struct

from cast_probes import EDGE

GAPS = 31 << 10
TOTAL = 2 * GAPS * EDGE
SIGN = 1 << 63


def word(x):
    return int.from_bytes(struct.pack(">d", x), "big")


def half(k):
    return struct.unpack(">e", k.to_bytes(2, "big"))[0]


def pivot(k):
    # Continue the last binade by one step to obtain the overflow threshold.
    upper = 65536.0 if k == GAPS - 1 else half(k + 1)
    return word((half(k) + upper) / 2)


def point(i):
    if type(i) is not int or not 0 <= i < TOTAL:
        raise ValueError(f"expected an index from 0 to {TOTAL - 1}")
    row, offset = divmod(i, EDGE)
    sign, k = divmod(row, GAPS)
    code = pivot(k) + (-1 if k % 2 else 1) * (offset + 1)
    return struct.unpack(">d", (sign * SIGN + code).to_bytes(8, "big"))[0]


def rounded(x, kind):
    try:
        return struct.unpack(">" + kind, struct.pack(">" + kind, x))[0]
    except OverflowError:
        return math.copysign(math.inf, x)


def decisions(x):
    return rounded(x, "e"), rounded(rounded(x, "f"), "e")


def rank(x):
    if not math.isfinite(x) or abs(x) >= 65536:
        return None
    a, b = decisions(abs(x))
    if a == b:
        return None
    k, top = sorted(int.from_bytes(struct.pack(">e", y), "big") for y in (a, b))
    offset = abs(word(abs(x)) - pivot(k)) - 1
    if top != k + 1 or not 0 <= offset < EDGE:
        raise ValueError("unexpected pair of binary16 decisions")
    i = ((word(x) >> 63) * GAPS + k) * EDGE + offset
    if point(i) != x:
        raise ValueError("unexpected side of the rounding boundary")
    return i


def observation(raw):
    if raw is None:
        return None
    if type(raw) is not list or len(raw) != 1024:
        raise ValueError("expected 1024 pairs of crossing positions")
    for pair in raw:
        if (type(pair) is not list or len(pair) != 2
                or any(type(x) is not str or not re.fullmatch("[0-7][0-9a-f]{15}", x) for x in pair)):
            raise ValueError("expected two unsigned binary64 magnitudes")
    return [tuple(int(x, 16) for x in pair) for pair in raw]


def check_search(samples, values, supported):
    bad = count = 0
    examples = []
    for block, rows in zip(samples, values, strict=True):
        if (rows is not None) != supported:
            raise ValueError("changing Math.f16round support during search")
        if rows is None:
            continue
        for f, got in enumerate(rows):
            k = block.exponent * 1024 + f
            p = pivot(k)
            want = (p, p - EDGE) if k % 2 else (p + 1, p + EDGE + 1)
            count += abs(got[1] - got[0])
            if got != want:
                bad += 1
                if len(examples) < 6:
                    examples.append((block.sign, k, want, got))
    return bad, count, examples


def number(value):
    return float.fromhex(value) if value.lower().lstrip("+-").startswith("0x") else float(value)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    choice = parser.add_mutually_exclusive_group(required=True)
    choice.add_argument("--index", type=int, help=f"zero-based (less than {TOTAL})")
    choice.add_argument("--number", type=number, help="decimal or hexadecimal binary64 input")
    args = parser.parse_args()
    try:
        x = point(args.index) if args.index is not None else args.number
        i = rank(x)
    except ValueError as error:
        parser.error(str(error))
    a, b = decisions(x)
    print(f"input {x!r} ({x.hex()}, bits 0x{word(x):016x})")
    print(f"direct {a!r}, via Math.fround {b!r}")
    print("both routes agree" if i is None else f"index {i} of {TOTAL} (zero-based)")


if __name__ == "__main__":
    main()