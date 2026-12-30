"""Score real reads against both readings of byte-range membership."""
from dataclasses import dataclass

from probe_results import Probe, bit, prove

PROBE = Probe("memory_reads", "memory", "two_verdicts", "MemoryReads")


def byte(value):
    if type(value) is not int or not 0 <= value < 256:
        raise ValueError(f"expected a byte, got {value!r}")
    return value


def answer(row):
    if not isinstance(row, list) or len(row) != 2:
        raise ValueError("expected two read results")
    return tuple(map(byte, row))


@dataclass(frozen=True)
class Store:
    x: int

    def input(self):
        return byte(self.x)


@dataclass(frozen=True)
class Observation:
    written: int
    seen: int
    control: int

    def term(self):
        return f"TwoBlocks::compare({byte(self.written)}, {byte(self.seen)}, {byte(self.control)})"

    def flags(self):
        if self.control != self.written:
            return False, False
        return self.seen == self.written, self.seen == 0

    def proposal(self):
        # The compiler checks this pair by evaluation. The theorem
        # TwoBlocks::reflects relates each bit to existence of sources
        # satisfying the corresponding conjunction of rules.
        offset, local = self.flags()
        return f"({bit(offset)}, {bit(local)})"


def check(inputs, results, replay):
    if not results or [sample.input() for sample in inputs] != list(range(256)):
        raise ValueError("expected at least one engine and all 256 byte inputs")
    observed = {name: [Observation(s.input(), byte(y), byte(z)) for s, (y, z) in zip(inputs, answers, strict=True)]
                for name, answers in results.items()}
    unique = dict.fromkeys(item for row in observed.values() for item in row)
    prove(PROBE, [(item, item.proposal()) for item in unique], [], replay)
    return {name: tuple(map(sum, zip(*(item.flags() for item in row), strict=True))) for name, row in observed.items()}
