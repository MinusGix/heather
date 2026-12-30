"""Detached IDBVersionChangeEvent probes. Check the observations in Heather."""
from dataclasses import dataclass

from probe_results import Probe, bit


CASES = {"both": "Update", "defaults": "Missing", "null": "NullNew", "stop-get": "StopGet",
         "stop-convert": "StopConvert", "new-bigint": "NewBigInt", "new-symbol": "NewSymbol",
         "stop-old": "StopOld", "old-bigint": "OldBigInt"}
EVENTS = {"bubbles": "Bubbles", "cancelable": "Cancelable", "composed": "Composed",
          "newVersion": "GetNew", "new:number": "ConvertNew",
          "oldVersion": "GetOld", "old:number": "ConvertOld"}
ENDS = {"returned": "Returned", "stop": "Stopped", "TypeError": "Raised(TypeError)"}


@dataclass(frozen=True)
class Hook:
    name: str

    def input(self):
        return [self.name, 0, 0]

    def term(self):
        return f"observe(ops, p, {CASES[self.name]})"


def trace_output(row):
    if not (type(row) is list and len(row) == 2 and type(row[0]) is list and
            all(type(v) is str and v in EVENTS for v in row[0]) and
            type(row[1]) is str and row[1] in ENDS):
        raise ValueError(f"unexpected version event trace: {row!r}")
    return f"({ENDS[row[1]]}, [{', '.join(EVENTS[v] for v in row[0])}])"


def predict_trace(case):
    keys = ["bubbles", "cancelable", "composed", "newVersion"]
    if case.name not in ("defaults", "null", "stop-get"):
        keys.append("new:number")
    if case.name not in ("stop-get", "stop-convert", "new-bigint", "new-symbol"):
        keys.append("oldVersion")
        if case.name not in ("defaults", "stop-old"):
            keys.append("old:number")
    end = "returned" if case.name in ("both", "defaults") else "stop" if case.name.startswith("stop-") else "TypeError"
    return trace_output([keys, end])


HOOKS = Probe("version_hooks", "version-hooks", "idl_event_order", "VersionTrial",
              "(ops: PropertyOps<State>, p: NumericText::Policy)", difference=lambda *_: "by ground")


@dataclass(frozen=True)
class Flags:
    mask: int

    def input(self):
        return ["flags", self.mask, 0]

    def values(self):
        return [bool(self.mask & i) for i in (4, 2, 1)]

    def args(self):
        return ", ".join(map(bit, self.values()))

    def term(self):
        return f"flag_result(vm, host, sym, p, s, {self.args()})"


def flags_output(row):
    if not (type(row) is list and len(row) == 2 and all(type(group) is list and len(group) == 3 and
                                                       all(type(x) is bool for x in group) for group in row)):
        raise ValueError(f"unexpected version event flags: {row!r}")
    return row


def pair(flags):
    # The DOM getters for bubbles and cancelable explicitly return initialized values.
    # composed refers to a different internal flag, so record it separately.
    return f"Some(({bit(flags[0])}, {bit(flags[1])}))"


def flags_certificate(case):
    yield f"    {{ flags(vm, host, sym, p, s, {case.args()}) }}"


FLAGS = Probe("version_flags", "version-flags", "idl_event_flags", "VersionEvent",
              "(vm: Calls<Unit>, host: Host, sym: ℕ, p: NumericText::Policy, s: Unit)",
              certificate=flags_certificate, difference=lambda *_: "by ground")


# For negative inputs between -2^52 and -1 a complete open unit interval
# fits in one exponent block. Start at its exact integer and move outwards.
SIDES = ("Exact", "Next", "Last")
TOP = (1023 + 64) << 52


@dataclass(frozen=True)
class Version:
    magnitude: int
    side: str

    @property
    def exponent(self):
        return self.magnitude.bit_length() - 1

    def input(self):
        e = self.exponent
        if not 0 <= e < 52 or self.side not in SIDES:
            raise ValueError(f"version outside the sampled binades: {self}")
        width = 1 << (52 - e)
        offset = {"Exact": 0, "Next": 1, "Last": width - 1}[self.side]
        # The exponent field has bias 1023. Omit the implicit leading one.
        word = ((1 << 63) | ((1023 + e) << 52)) + (self.magnitude - (1 << e)) * width + offset
        return ["number", word >> 32, word & 0xffffffff]

    def term(self):
        return f"sample(true, argument({self.exponent}, {self.magnitude}, {self.side}))"


def versions():
    # The two parities alternate at successive midpoints.
    for n in (1, 2, 512, 1023, 1024, 1025, 1026, 1536, 2047, 2048, 2049, 3071, 3072, 3073,
              4095, 4096, 4097, 5119, 5120, 5121, 6144, 7168, 7169, 8192):
        for side in SIDES:
            yield Version(n, side)


def word(bits):
    if type(bits) is not list or len(bits) != 2 or not all(type(n) is int and 0 <= n < 2**32 for n in bits):
        raise ValueError(f"unexpected pair of unsigned 32-bit words: {bits!r}")
    return (bits[0] << 32) | bits[1]


def code(bits):
    # Keep the top binade symbolic in the proofs. Its predecessor
    # is one bit pattern below TOP, the predecessor of that two, etc.
    return f"from_top({TOP - bits})" if TOP - 2**52 <= bits <= TOP else str(bits)


def numeric_pair(a, b):
    old = f"Some({code(word(a))})"
    new = "None" if b is None else f"Some(Some({code(word(b))}))"
    return f"Pair::mk({old}, {new})"


def numeric_output(case, row):
    if type(row) is not list or len(row) != 5 or word(row[0]) != word(case.input()[1:]):
        raise ValueError(f"unexpected numeric version input: {row!r}")
    _, a, b, c, d = row
    first = numeric_pair(a, b)
    second = numeric_pair(c, d)
    if a == b and c == d:
        return f"result({code(word(a))}, {code(word(c))})"
    return f"({first}, {second})"


def predict_numeric(case):
    # Round the *positive* word, independently of the reversed-grid proof.
    q, r = divmod((1 << 64) - case.magnitude, 2048)
    if r > 1024 or r == 1024 and q % 2:
        q += 1
    first = TOP - ((1 << 53) - q)
    return f"result({code(first)}, {code(0 if first == TOP else first)})"


def numeric_prelude(inputs):
    # Certify one interval per integer. Each theorem covers all three
    # choices of binary64 fraction, including the last value before a carry.
    for magnitude in sorted({case.magnitude for case in inputs}):
        base = Version(magnitude, "Exact")
        q, r = divmod(magnitude, 2048)
        off = round(magnitude / 2048)  # exact for these <=52 bits
        yield f"    priv theorem interval_{magnitude}(s: Side):"
        yield f"        sample(true, argument({base.exponent}, {magnitude}, s)) = {predict_numeric(base)}"
        yield "    {"
        yield f"        certify({base.exponent}, {magnitude - 1}, {q}, {r}, {off}, s, {bit(off == 0)},"
        yield "            by decide, by decide, by decide, Refl(), by decide, Refl(), λ _ => Refl())"
        yield "    }"


def numeric_certificate(case):
    yield f"    {{ interval_{case.magnitude}({case.side}) }}"


NUMERIC = Probe("version_numbers", "version-numbers", "idl_event_cases", "VersionEvent",
                certificate=numeric_certificate, prelude=numeric_prelude)
