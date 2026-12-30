"""Form serialization, from raw JavaScript UTF-16 input to ASCII output."""
from dataclasses import dataclass
from urllib.parse import quote_plus

import encoding_probes as encoder
from percent_probes import byte_proofs, compose
from probe_results import Probe
import unicode_probes as utf16

Word = tuple[int, ...]


def observation(text):
    if type(text) is not str:
        raise ValueError("expected a string")
    return utf16.numbers(map(ord, text))


def row(k, v):
    return f"SearchParams::Row::mk(argument({encoder.literal(k)}), argument({encoder.literal(v)}))"


@dataclass(frozen=True)
class Case:
    rows: tuple[tuple[Word, Word], ...]

    def input(self):
        return self.rows

    def term(self):
        return "SearchParams::serialize([" + ", ".join(row(*r) for r in self.rows) + "])"


def cases():
    yield Case(())
    for n in range(128):
        yield Case((((n,), ()),))
    for case in utf16.cases():
        yield Case((((), case.units),))
    for rows in [
        [("a b", "~*")], [("a&b", "x=y")], [("", ""), ("", "")],
        [("a", "x"), ("b", "y"), ("a", "x")], [("+", "%"), (" ", "\0")],
        [("\ud800", "\udc00"), ("\ufffd", "\ufffd")],
    ]:
        yield Case(tuple((tuple(map(ord, k)), tuple(map(ord, v))) for k, v in rows))


def component(units):
    # Python always leaves ~ unescaped. URL form serialization escapes it.
    return quote_plus(encoder.decoded(units), safe="*").replace("~", "%7E")


def predict(case):
    return observation("&".join(component(k) + "=" + component(v) for k, v in case.rows))


def prepare(inputs):
    words = dict.fromkeys(word for case in inputs for r in case.rows for word in r)
    yield from encoder.prepare(encoder.Case(word, 0) for word in words)
    yield from byte_proofs((encoder.decoded(w).encode("utf-8") for w in words), "form")
    for word in words:
        name = encoder.tag(word)
        value = observation(component(word))
        yield f"    theorem field_{name}: SearchParams::field(argument({encoder.literal(word)})) = {value} {{"
        yield f"        rw(as_bytes, {name});"
        yield "        " + compose(encoder.decoded(word).encode("utf-8"), "field")
        yield "    }"


def certificate(case):
    proof = "none"
    for k, v in reversed(case.rows):
        pair = f"tuple_field(_, _, _, _, field_{encoder.tag(k)}, field_{encoder.tag(v)})"
        proof = f"more({pair}, {proof})"
    yield f"    {{ {proof} }}"


FORM = Probe("serialized", "form", "form_observations", "UnicodeTrace",
             certificate=certificate, prelude=prepare)
