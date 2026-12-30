"""Check the exact sets of 16-bit words unchanged by reading in either byte order."""
from dataclasses import dataclass


@dataclass(frozen=True)
class Block:
    start: int

    def input(self):
        return self.start


def blocks():
    return [Block(i) for i in range(0, 65536, 4096)]


def word(x):
    return type(x) is int and 0 <= x < 65536


def observation(row):
    if type(row) is not list or len(row) != 4 or (row[2] is None) != (row[3] is None):
        raise ValueError("expected two integer lanes and a float lane with its NaN pairs")
    for words in row[:2] if row[2] is None else row[:3]:
        if type(words) is not list or not all(map(word, words)):
            raise ValueError("invalid list of 16-bit patterns")
    nans = row[3]
    if nans is not None and (type(nans) is not list or any(
            type(pair) is not list or len(pair) != 2 or not all(map(word, pair)) for pair in nans)):
        raise ValueError("expected pairs of 16-bit patterns")
    return row


def nan(w):
    return (w & 0x7fff) > 0x7c00


def special_byte(b):
    return (b & 0x7f) >= 0x7c


def predict(start):
    words = range(start, start + 4096)
    palindromes = [i for i in words if i >> 8 == i & 255]
    floating = [i for i in words if (i >> 8 == i & 255 or
                (special_byte(i >> 8) and special_byte(i & 255)))]
    return palindromes, floating, [i for i in words if nan(i)]


def check(samples, data):
    have = data[0][2] is not None
    writes = set()
    common = extra = mismatches = 0
    for block, (signed, unsigned, half, pairs) in zip(samples, data, strict=True):
        if have != (half is not None):
            raise ValueError("changing DataView capabilities between blocks")
        same, all_half, nans = predict(block.start)
        mismatches += (signed != same) + (unsigned != same)
        common += len(signed)
        if have:
            mismatches += (half != all_half) + ([i for i, _ in pairs] != nans)
            mismatches += any(not nan(w) for _, w in pairs)
            writes.update(w for _, w in pairs)
            extra += sum(i >> 8 != i & 255 for i in half)
    return mismatches, common, (extra, len(writes)) if have else None

@dataclass(frozen=True)
class Wide:
    bits: int
    start: int
    end: int

    def input(self):
        return [self.bits, self.start, self.end]

    def expected(self):
        count = self.end - self.start
        if self.bits == 32:
            pal = min(self.end, 65536) - min(self.start, 65536)
            # Palindromic NaNs occur once per prefix, in two runs.
            overlap = sum(max(0, min(self.end, k + 128) - max(self.start, k))
                          for k in (0x7f80, 0xff80))
            return [count, count, pal, count - pal + overlap]
        pal = min(self.end, 4096) - min(self.start, 4096)
        # One palindrome per sign/exponent, including the two with
        # all exponent bits set. Their reflected fractions are nonzero.
        overlap = sum(self.start <= k < self.end for k in (2047, 4095))
        return [count + pal, count + pal, pal, count + overlap]


def wide_blocks():
    return [Wide(bits, start, min(start + 32768, end))
            for bits, end in ((32, 130816), (64, 1 << 21))
            for start in range(0, end, 32768)]


def wide_observation(raw):
    if type(raw) is not list or len(raw) != 4 or any(type(n) is not int or n < 0 for n in raw):
        raise ValueError("expected four counts for a wide word block")
    return raw
