"""Compare adjacent BigInts one modulus apart, straddling the final exact input."""
from dataclasses import dataclass
import re

from probe_results import Probe, bit

WIDTHS = (8, 16, 32)


def word(w, r):
    if not 0 <= r < (1 << w):
        raise ValueError("value outside the word")
    term = "BNil"
    for i in reversed(range(w)):
        term = f"BCons({w-i-1}, {bit(bool(r & (1 << i)))}, {term})"
    return term


@dataclass(frozen=True)
class Case:
    w: int
    r: int
    negative: bool

    @property
    def k(self):
        return (self.r & -self.r).bit_length() - 1

    @property
    def name(self):
        return f"pattern_{self.w}_{self.r}"

    def input(self):
        if self.w not in WIDTHS or not 0 < self.r < 1 << self.w:
            raise ValueError("expected a nonzero byte, short or 32-bit word")
        x = (1 << (53 + self.k)) - (1 << self.w) + self.r
        sign = -1 if self.negative else 1
        return [self.w, str(sign * x), str(sign * (x + (1 << self.w)))]

    def term(self):
        return f"observe({self.name}, {bit(self.negative)})"


def cases():
    for w in WIDTHS:
        p = 1 << w
        residues = set(range(1, 256)) if w == 8 else set()
        # Include both parities at the rounding midpoint, the high bit,
        # every trailing-zero count and the ends of the signed range.
        for k in range(w):
            for odd in (1, 3, 5, 7):
                d = odd << k
                for r in (d, p - d, p // 2 - d, p // 2 + d):
                    if 0 < r < p:
                        residues.add(r)
        for r in sorted(residues):
            for neg in (False, True):
                yield Case(w, r, neg)


def observation(row):
    if type(row) is not list or len(row) != 13 or type(row[0]) is not int or row[0] not in WIDTHS:
        raise ValueError("expected two operands, direct casts and both storage paths")
    w = row[0]
    for i in (1, 2, 3, 4, 5, 6, 9, 10):
        if type(row[i]) is not str or not re.fullmatch(r"0|-?[1-9][0-9]*", row[i]):
            raise ValueError("expected an exact decimal integer")
    for i in (3, 5, 9):
        if not -(1 << (w - 1)) <= int(row[i]) < (1 << (w - 1)) or not 0 <= int(row[i + 1]) < 1 << w:
            raise ValueError("integer outside the declared range")
    for i in (7, 8, 11, 12):
        bit(row[i])
    return tuple(row)


def statement(case, row):
    if list(row[:3]) != case.input():
        raise ValueError("engine changed the input width or operand")

    def reading(index, signed):
        # Encode the observed result independently, using the input
        # constant only when the full bit strings agree.
        value = int(row[index])
        r = (-value if case.negative else value) % (1 << case.w)
        bits = case.name if r == case.r else word(case.w, r)
        expr = f"bits({bit(case.negative)}, {bits})"
        return f"{expr}.to_int()" if signed else f"OfNat({expr}.to_nat())"

    def pair(i):
        return f"Pair::mk({reading(i, True)}, {reading(i+1, False)}, {bit(row[i+2])}, {bit(row[i+3])})"

    return f"Answer::mk({reading(3, True)}, {reading(4, False)}, {pair(5)}, {pair(9)})"


def predict(case):
    p = 1 << case.w
    r = (-case.r if case.negative else case.r) % p
    both = [str(r - p if 2 * r >= p else r), str(r)]
    return statement(case, observation(case.input() + both + (both + [False, False]) * 2))


def prelude(inputs):
    for w, r in sorted({(c.w, c.r) for c in inputs}):
        yield f"    fn {Case(w, r, False).name} → BitVec({w}) {{ {word(w, r)} }}"


def certificate(case):
    yield f"    {{ sample({case.name}, {bit(case.negative)}, {case.k}, Refl(), le_of_leb(Refl())) }}"


WORDS = Probe("number_words", "numberword", "number_word_trials", "WordTrial", certificate=certificate, prelude=prelude)
