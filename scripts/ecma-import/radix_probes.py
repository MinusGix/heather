"""Cross-check concrete UTF-16 spellings against proofs of the positional laws."""
from dataclasses import dataclass

from probe_results import Probe, bit


@dataclass(frozen=True)
class Case:
    base: int
    negative: bool
    head: int
    power: int
    last: int

    @property
    def kind(self):
        if not (2 <= self.base <= 36 and 0 <= self.head < self.base and 0 <= self.power <= 4096):
            raise ValueError("bad radix, head or exponent")
        if self.head == 0:
            if self.negative or self.power or self.last:
                raise ValueError("zero is unsigned and has one digit")
            return "zero"
        if self.last == 0:
            return "padded"
        if self.power and self.last == -1 and self.head == 1:
            return "nines"
        if self.power and 0 < self.last < self.base:
            return "ends"
        raise ValueError("bad low digit or predecessor")

    def value(self):
        n = self.head * self.base ** self.power + self.last
        return -n if self.negative else n

    def input(self):
        return [self.kind, self.negative, self.base, self.head, self.power, self.last, str(self.value())]

    def term(self):
        r = f"base_{self.base}"
        if self.kind == "zero":
            n = "0"
        elif self.kind == "nines":
            n = f"below({r}, {self.power - 1})"
        elif self.kind == "ends":
            n = f"{self.head} * {r}.value ^ Succ({self.power - 1}) + {self.last}"
        else:
            n = f"{self.head} * {r}.value ^ {self.power}"
        return f"observe({r}, {bit(self.negative)}, {n})"


def powers(base):
    for d in range(1, base):
        yield d, 0, 0
    for k in (1, 2, 31, 63, 64, 129):
        for delta in (-1, 0, 1):
            yield 1, k, delta
    if base in (2, 4, 8, 16, 32):
        # Include powers of two whose highest bit is not at a digit boundary.
        for i in (63, 127, 191, 255, 511, 4095):
            k, d = divmod(i, base.bit_length() - 1)
            yield 1 << d, k, 0
            yield 1 << d, k, 1
            yield 1, k + 1, -1


def cases():
    for base in range(2, 37):
        yield Case(base, False, 0, 0, 0)
        seen = set()
        for a, k, b in powers(base):
            case = Case(base, False, a, k, b)
            if case.value() not in seen:
                seen.add(case.value())
                yield case
                yield Case(base, True, a, k, b)


def observation(row):
    if (type(row) is not list or len(row) != 8 or type(row[0]) is not str or type(row[1]) is not bool
            or any(type(v) is not int for v in row[2:6])
            or type(row[6]) is not str or type(row[7]) is not str or not row[7]):
        raise ValueError("expected a radix input and a nonempty String")
    return tuple(row)


def spelling(chars):
    # Compress only exact repetitions. The code units come from the observed
    # string, including any leading zeros, and not from a predicted alphabet.
    data = chars.encode("utf-16-be", errors="surrogatepass")
    units = [int.from_bytes(data[i:i + 2], "big") for i in range(0, len(data), 2)]
    if not units:
        return "[]"
    head, *tail = units
    if len(set(tail)) <= 1:
        return f"[{head}, ..List::replicate({len(tail)}, {tail[0] if tail else 48})]"
    if len(set(tail[:-1])) == 1:
        return f"[{head}, ..List::replicate({len(tail)-1}, {tail[0]}) ++ [{tail[-1]}]]"
    if head == 48:
        return f"[48, ..{spelling(chars[1:])}]"
    return str(units)


def statement(case, row):
    if list(row[:-1]) != case.input():
        raise ValueError(f"engine used the wrong radix input for {case}")
    text = row[-1]
    return f"sign({bit(text.startswith('-'))}, {spelling(text.removeprefix('-'))})"


def predict(case):
    n = abs(case.value())
    digits = []
    while n:
        n, d = divmod(n, case.base)
        digits.append("0123456789abcdefghijklmnopqrstuvwxyz"[d])
    word = ("-" if case.negative else "") + ("".join(reversed(digits)) or "0")
    return statement(case, observation(case.input() + [word]))


def prelude(inputs):
    for base in sorted({c.base for c in inputs}):
        yield f"    fn base_{base} → JSRadix {{ JSRadix::make({base}) }}"


def certificate(c):
    args = f"base_{c.base}"
    sign = bit(c.negative)
    if c.kind == "nines":
        args += f", {sign}, {c.power - 1}"
    if c.kind == "padded":
        args += f", {sign}, {c.head}, {c.power}, le_of_leb(Refl()), le_of_leb(Refl())"
    if c.kind == "ends":
        args += f", {sign}, {c.head}, {c.power - 1}, {c.last}, le_of_leb(Refl()), le_of_leb(Refl()), le_of_leb(Refl())"
    yield f"    {{ {c.kind}({args}) }}"


RADIX = Probe("radix_trials", "radix", "radix_probes", "RadixTrial", certificate=certificate, prelude=prelude)
