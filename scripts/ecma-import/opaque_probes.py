"""Both pathname reads in the WPT deletion cases, varied with controls."""
from dataclasses import dataclass

import encoding_probes as encoder
from percent_probes import byte_proofs, compose
from probe_results import Probe
from unicode_probes import numbers


def character(c):
    return f"'\\u{{{ord(c):x}}}'"


def chars(text):
    return "[" + ", ".join(map(character, text)) + "]"


def codes(text):
    return numbers(map(ord, text))


def observation(row):
    if type(row) is not list or len(row) != 2 or any(type(s) is not str for s in row):
        raise ValueError("expected two pathname strings")
    return f"View::mk({codes(row[0])}, {codes(row[1])})"


@dataclass(frozen=True)
class Case:
    prefix: str
    spaces: int
    suffix: str

    def input(self):
        return self.prefix + self.spaces * " " + self.suffix

    def term(self):
        return f"observe({chars(self.input())}, u, rows, name)"


def cases():
    # No preprocessing changes the text after the scheme in these inputs.
    # The first delimiter hands control to the query or fragment state.
    for n in range(7):
        for suffix in ("?test", "?test#test", "#test", "?"):
            yield Case("space", n, suffix)
    for prefix in ("", "x", "%", "%2", "%20", "%2f", "%gg", "~+", "=", "\0", "\x1f", "\x7f", "é", "🚀"):
        for n in (0, 2):
            yield Case(prefix, n, "?test")


def ordinary(c):
    return "".join(chr(b) if 32 <= b <= 126 else f"%{b:02X}" for b in c.encode("utf-8"))


def path(case):
    prefix = "".join(map(ordinary, case.prefix))
    return prefix + (" " * (case.spaces - 1) + "%20" if case.spaces else "")


def predict(case):
    value = path(case)
    return observation([value, value])


def prepare(inputs):
    chars = sorted({c for case in inputs for c in case.prefix})
    encoded = [c for c in chars if not 32 < ord(c) <= 126]
    for c in encoded:
        yield from encoder.digits(ord(c))
    yield from byte_proofs((c.encode("utf-8") for c in encoded), "path")
    for c in chars:
        n = ord(c)
        head = character(c)
        bs = ", ".join(hex(ord(b)) for b in ordinary(c))
        yield f"    theorem head_{n:x}(t: List<Char>): path([{head}, ..t]) = [{bs}, ..path(t)] {{"
        if 32 < n <= 126:
            yield f"        literal({head}, t, by decide, by omega, by omega)"
        else:
            proof = compose(c.encode("utf-8"), "c0")
            yield f"        encoded({head}, t, by decide, by omega, code_{n:x}, {proof})"
        yield "    }"


def certificate(case):
    yield "    {"
    yield f"        have value: path({chars(case.input())}) = {codes(path(case))} := {{"
    if case.prefix:
        steps = ", ".join(f"head_{ord(c):x}" for c in case.prefix)
        yield f"            rw({steps});"
    yield "            Refl()"
    yield "        };"
    yield f"        both({chars(case.input())}, u, rows, name, _, value)"
    yield "    }"


OPAQUE = Probe("pathnames", "opaque", "opaque_observations", "PathTrace",
               parameters="(u: Opaque::Url, rows: SearchParams::Rows, name: WebIDL::USVString)",
               prelude=prepare, certificate=certificate)
