"""Number indices, primitive Strings and the exact four JS results."""
from dataclasses import dataclass
from fractions import Fraction
import re

from probe_results import Probe, bit
import unicode_probes
from unicode_probes import cases as strings, steps, unit

SPECIAL = {"NaN": "JSNumber::nan", "Infinity": "Inf(false, ())", "-Infinity": "Inf(true, ())"}


def position(text):
    if text in SPECIAL:
        return 0 if text == "NaN" else None
    return int(Fraction(text))


def fraction(text):
    if not re.fullmatch(r"-?(0|[1-9][0-9]*)(?:\.[0-9]+)?", text):
        raise ValueError("expected a decimal literal")
    x = abs(Fraction(text))
    n, d = x.numerator, x.denominator.bit_length() - 1
    if 2 ** d != x.denominator or n >= 0x110000 or d > 1021:
        raise ValueError("not an exact small dyadic")
    return f"{bit(text.startswith('-'))}, {n}, {d}, le_of_leb(Refl()), le_of_leb(Refl())"


def label(text):
    return "input_" + text.replace("-", "minus_").replace(".", "_")


def encoded(xs):
    return "[" + ", ".join(map(unit, xs)) + "]"


def suffix(xs):
    return "rest_" + "_".join(f"{n:x}" for n in xs)


def point(n):
    if n < 0x10000:
        return f"UTF16::point({unit(n)})"
    # Witness n+1 <= 0x110000 by addition, recursing on the smaller summand.
    lo, hi = hex(n + 1), hex(0x10ffff - n)
    proof = f"le_add_l({lo}, {hi})" if n < 0x88000 else f"le_add_r({hi}, {lo})"
    return f"Restricted::mk({hex(n)}, {proof})"


def prelude(inputs):
    tails = set()
    for row in inputs:
        i = position(row.position)
        if i is not None and 0 <= i < len(row.units):
            tails.add(row.units[i:])
    samples = [unicode_probes.Case(xs) for xs in sorted(tails)]
    yield from unicode_probes.blocks(samples)
    for sample in samples:
        xs = sample.units
        yield f"    theorem {suffix(xs)}: observe({encoded(xs)}) = {unicode_probes.predict(sample)}"
        yield from unicode_probes.certificate(sample)
    for text in sorted({case.position for case in inputs}):
        name = label(text)
        arg = SPECIAL[text] if text in SPECIAL else f"dyadic({fraction(text)})"
        p = position(text)
        value = f"Unbounded({bit(text.startswith('-'))})" if p is None else (
            f"Integral(NegSucc({-p - 1}))" if p < 0 else f"Integral(OfNat({p}))")
        proof = "Refl()" if text in SPECIAL else f"dyadic_position({fraction(text)})"
        yield f"    fn {name} → JSNumber {{ {arg} }}"
        yield f"    theorem {name}_ok: {name}.integer_or_infinity() = {value} {{ {proof} }}"


@dataclass(frozen=True)
class Case:
    units: tuple[int, ...]
    position: str

    def input(self):
        return {"units": self.units, "position": self.position}

    def term(self):
        return f"access(JSString::units({encoded(self.units)}), {label(self.position)})"


def value(result):
    if result == "undefined":
        return "Undefined"
    if result == "NaN":
        return "Number(JSNumber::nan)"
    if result == "-0":
        return "Number(JSNumber::zero(true))"
    if type(result) is int and 0 <= result < 0x110000:
        return f"Number(JSIndex::point({point(result)}))"
    if type(result) is dict and result.keys() == {"text"} and type(result["text"]) is str:
        raw = result["text"].encode("utf-16-le", "surrogatepass")
        units = [raw[i] + 256 * raw[i + 1] for i in range(0, len(raw), 2)]
        return f"Str(JSString::units([{', '.join(map(unit, units))}]))"
    raise ValueError(f"invalid result for a String read: {result!r}")


def observation(row):
    if type(row) is not list or len(row) != 4:
        raise ValueError("expected at, charAt, charCodeAt, codePointAt")
    return f"Access::mk({', '.join(map(value, row))})"


def predict(case):
    xs, p = case.units, position(case.position)
    i = None if p is None else p if p >= 0 else len(xs) + p
    at = {"text": chr(xs[i])} if i is not None and 0 <= i < len(xs) else "undefined"
    if p is None or not 0 <= p < len(xs):
        return observation([at, {"text": ""}, "NaN", "undefined"])
    cp = next(steps(xs[p:]))[-1]
    return observation([at, {"text": chr(xs[p])}, xs[p], cp])


def certificate(case):
    yield "    {"
    i = position(case.position)
    if i is not None and 0 <= i < len(case.units):
        yield f"        rw(access, {label(case.position)}_ok);"
        tail = case.units[i:]
        cp = next(steps(tail))[-1]
        yield f"        result_at(JSString::units({encoded(case.units)}), {i}, le_of_leb(Refl()), {unit(tail[0])}, Refl(),"
        yield f"            {point(cp)}, {suffix(tail)}, Refl())"
    else:
        yield f"        rw(access, {label(case.position)}_ok);"
        yield "        Refl()"
    yield "    }"


def cases():
    # Read at every unit and the end of each short Unicode sample.
    # A relative -1 checks the second unit of a final pair separately.
    for sample in strings():
        for i in range(-1, len(sample.units) + 1):
            yield Case(sample.units, str(i))
    for xs in ((), (0,), (0xd800,), (0xd800, 0xdc00), (0x61, 0xd83d, 0xde80, 0xd800)):
        for text in ("-0", "-0.5", "0.5", "1.5", "-1.5", "2.75", "-2.75",
                     "-4", "-4.5", "-5", "-5.5", "17", "NaN", "-Infinity", "Infinity"):
            yield Case(xs, text)


ACCESS = Probe("accesses", "access", "access_observations", "UnicodeTrace",
               certificate=certificate, prelude=prelude)
