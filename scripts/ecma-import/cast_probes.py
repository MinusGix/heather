"""Predictions at all half midpoints and both edges of the single rounding cell."""
from dataclasses import dataclass

# At precision 53 there are 2**29 steps per binary32 ulp. The midpoint
# always has an even binary32 significand. Both halfway cases round to it.
EDGE = 1 << 28
OFFSETS = (-EDGE - 1, -EDGE, -1, 0, 1, EDGE, EDGE + 1)


@dataclass(frozen=True)
class Block:
    exponent: int
    sign: int

    def input(self):
        return [self.exponent, self.sign, OFFSETS]


def blocks():
    return [Block(e, s) for e in range(31) for s in (1, -1)]


def observation(raw):
    if (type(raw) is not list or len(raw) != 3 or type(raw[0]) is not bool or type(raw[1]) is not bool
            or type(raw[2]) is not list or len(raw[2]) != 1024):
        raise ValueError("expected a pair of capability flags and a full binary16 fraction block")
    half, _, rows = raw
    for row in rows:
        if (type(row) is not list or len(row) != (3 if half else 1)
                or any(type(x) is not int or not 0 <= x < 4 ** len(OFFSETS) for x in row)):
            raise ValueError("expected two bits per decision in each supported operation")
    return raw


def expected(k, delta):
    # Code 0 denotes the lower neighbour, 1 the midpoint, 2 the
    # upper neighbour. For half there are only the two endpoint codes.
    single = 0 if delta < -EDGE else 2 if delta > EDGE else 1
    direct = k % 2 if delta == 0 else int(delta > 0)
    twice = k % 2 if single == 1 else direct
    return single, direct, twice


def check(samples, values):
    half, array = values[0][:2]
    failures = changes = 0
    examples = []
    predictions = [[expected(k, d) for d in OFFSETS] for k in (0, 1)]
    for block, (have, view, rows) in zip(samples, values, strict=True):
        if have != half or view != array:
            raise ValueError("changing capabilities between exponent blocks")
        for fraction, codes in enumerate(rows):
            k = block.exponent * 1024 + fraction
            for i, want in enumerate(predictions[k % 2]):
                shift = 2 * (len(OFFSETS) - 1 - i)
                got = tuple(x >> shift & 3 for x in codes)
                if half and got[1] != got[2]:
                    changes += 1
                if got != want[:len(codes)]:
                    failures += 1
                    if len(examples) < 6:
                        examples.append((block.sign, k, OFFSETS[i], want[:len(codes)], got))
    return failures, changes, examples
