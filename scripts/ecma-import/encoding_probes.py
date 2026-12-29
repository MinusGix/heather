"""Emit checked byte decompositions once per code point, then vary the buffer."""
from dataclasses import dataclass

from probe_results import Probe
import unicode_probes as utf16


def observation(row):
    if type(row) is not list or len(row) != 4:
        raise ValueError("expected encoded bytes, read, written, destination")
    encoded, read, written, dest = row
    for values in [encoded, dest]:
        if type(values) is not list or any(type(n) is not int or not 0 <= n < 256 for n in values):
            raise ValueError("invalid byte")
    if any(type(n) is not int or not 0 <= n < 2**32 for n in (read, written)):
        raise ValueError("invalid count")
    return f"EncoderTrace::Answer::mk({utf16.numbers(encoded)}, {read}, {written}, {utf16.numbers(dest)})"


def decoded(units):
    return b"".join(n.to_bytes(2, "little") for n in units).decode("utf-16-le", errors="replace")


def literal(units):
    return "[" + ", ".join(f"literal({hex(n)})" for n in units) + "]"


@dataclass(frozen=True)
class Case:
    units: tuple[int, ...]
    space: int

    def input(self):
        return {"units": self.units, "space": self.space}

    def term(self):
        return f"EncoderTrace::observe({literal(self.units)}, {self.space})"


def cases():
    for raw in utf16.cases():
        size = len(decoded(raw.units).encode("utf-8"))
        for space in range(size + 2):
            yield Case(raw.units, space)


def predict(case):
    text = decoded(case.units)
    dest = [0xa5] * case.space
    read = written = 0
    for c in text:
        data = c.encode("utf-8")
        if written + len(data) > case.space:
            break
        dest[written:written + len(data)] = data
        written += len(data)
        read += 1 + (ord(c) > 0xffff)
    return observation([list(text.encode("utf-8")), read, written, dest])


def scalar(cp):
    return 0xfffd if 0xd800 <= cp < 0xe000 else cp


def part(cp):
    n = scalar(cp)
    values = utf16.numbers(chr(n).encode("utf-8"))
    return f"EncoderTrace::Part::mk({1 + (n > 0xffff)}, {values})"


def digits(cp):
    a = scalar(cp)
    count = len(chr(a).encode("utf-8"))
    norm = f"same({hex(cp)}, by omega)" if cp == a else f"repair({hex(cp)}, by omega, by omega)"
    args = [f"EncoderTrace::{norm}", "by omega"]
    if count in (2, 3):
        args.append("by omega")
    quotients, remainders = [a], []
    for _ in range(count - 1):
        x = quotients[-1]
        q, r = divmod(x, 64)
        quotients.append(q)
        remainders.append(r)
        args.append(f"EncoderTrace::base64({hex(x)}, {hex(q)}, {hex(r)}, by omega, by omega)")
    numbers = ", ".join(map(hex, [cp, *quotients, *remainders]))
    yield f"    theorem code_{cp:x}: EncoderTrace::item({hex(cp)}) = {part(cp)} {{"
    yield f"        EncoderTrace::bytes{count}({numbers},"
    yield "            " + ",\n            ".join(args) + ")"
    yield "    }"


def tag(units):
    return "view" + "".join(f"_{n:x}" for n in units)


def prepare(inputs):
    words = [utf16.Case(units) for units in dict.fromkeys(case.units for case in inputs)]
    yield from utf16.blocks(words)
    for cp in sorted({step[3] for word in words for step in utf16.steps(word.units)}):
        yield from digits(cp)
    for word in words:
        name = tag(word.units)
        points = [cp for _, _, _, cp in utf16.steps(word.units)]
        proof = "EncoderTrace::no_more"
        for cp in reversed(points):
            proof = f"EncoderTrace::packet(code_{cp:x}, {proof})"
        parts = ", ".join(map(part, points))
        yield f"    theorem scan_{name}: {word.term()} = {utf16.predict(word)}"
        yield from utf16.certificate(word)
        yield f"    theorem {name}(space: ℕ): EncoderTrace::observe({literal(word.units)}, space) ="
        yield f"        EncoderTrace::run([{parts}], space)"
        yield "    {"
        yield f"        EncoderTrace::prepared(scan_{name}, {proof}, space)"
        yield "    }"


def certificate(case):
    yield f"    {{ rw({tag(case.units)}); Refl() }}"


ENCODER = Probe("encoded", "encoding", "encoding_observations", "UnicodeTrace",
                certificate=certificate, prelude=prepare)
