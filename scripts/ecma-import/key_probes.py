"""Conversion inputs and a lossless encoding of their observed completions and effects."""
from dataclasses import dataclass

from probe_results import Probe, bit

KEYS = Probe("keys", "key", "key_observations", "KeyProbe", "(digits: DecimalFormat)")
TAGS = {"undefined": "Undefined", "null": "Null", "false": "Boolean(false)", "true": "Boolean(true)",
        "proxy": "Object(0)", "object": "Object(1)", "symbol": "Symbol(1)", "error": "Object(3)"}
STRINGS = {"", "default", "string", "number", "String", "null", "true", "false", "undefined", "toString", "valueOf"}
HINTS = ("default", "string", "number")


def text(s):
    if s not in STRINGS:
        raise ValueError(f"unknown string {s!r}")
    return f'JSString::ascii("{s}")'


def value(tag):
    if type(tag) is str and tag.startswith("s:"):
        return f"Str({text(tag[2:])})"
    if type(tag) is str and tag in TAGS:
        return TAGS[tag]
    raise ValueError(f"unexpected observed value {tag!r}")


def argument(tag):
    if tag in (*HINTS, "String", "empty"):
        return value("s:" + ("" if tag == "empty" else tag))
    return value(tag)


def reply(tag):
    if tag == "read-throw":
        return "Read(Err(Null))"
    if tag == "call-throw":
        return "Method(Err(Null))"
    if tag == "call-throw-symbol":
        return "Method(Err(Symbol(1)))"
    if tag.startswith("call-"):
        return f"Method(Ok({argument(tag[5:])}))"
    return f"Read(Ok({argument(tag)}))"


@dataclass(frozen=True)
class Case:
    op: str
    replies: tuple[str, ...]
    hint: str = "undefined"
    receiver: str = "proxy"

    def input(self):
        return [self.op, self.receiver, self.hint, self.replies]

    def term(self):
        if self.op == "date":
            request = f"Date({argument(self.receiver)}, {argument(self.hint)})"
        else:
            request = {"key": "KeyOf", "text": "TextOf"}[self.op]
        return f"observe(digits, {request}, [{', '.join(map(reply, self.replies))}])"

    def __str__(self):
        req = f"date({self.receiver}, {self.hint})" if self.op == "date" else self.op
        return f"{req} with {', '.join(self.replies)}"


def cases():
    # Enumerate programs, never their expected results. The same programs run
    # against both ordinary orders, including a throwing second read or call.
    immediate = ("read-throw", "call-throw", "call-throw-symbol", "call-true", "call-symbol",
                 "call-empty", "call-null", "call-undefined")
    ordinary = [(r,) for r in immediate]
    for first in ("undefined", "false", "object", "call-object"):
        for second in ("undefined", "object", "read-throw", "call-throw", "call-object", "call-symbol", "call-empty"):
            ordinary.append((first, second))
    for op in ("key", "text"):
        for exotic in (*immediate, "false", "object", "call-object"):
            yield Case(op, (exotic, "call-empty"))
        for absent in ("undefined", "null"):
            for pair in ordinary:
                yield Case(op, (absent, *pair))
    for hint in HINTS:
        for pair in ordinary:
            yield Case("date", pair, hint)
    # A proxy used as a hint would log an accidental attempt to coerce it.
    for bad in ("proxy", "null", "undefined", "object", "false", "symbol", "empty", "String"):
        yield Case("date", ("read-throw",), bad)
    for primitive in ("null", "undefined", "false", "symbol", "empty"):
        yield Case("date", ("call-true",), "string", primitive)


def event(e):
    if isinstance(e, list) and len(e) == 2 and e[0] in ("evaluate", "read"):
        name = "EvaluateSlot" if e[0] == "evaluate" else "ReadSlot"
        return f"{name}({bit(e[1])})"
    if not isinstance(e, list) or len(e) != 3:
        raise ValueError(f"unexpected event {e!r}")
    what, a, b = e
    if what == "get":
        if a == "toPrimitive":
            key = "SymbolKey(0)"
        elif a in ("s:toString", "s:valueOf"):
            key = f"StringKey({text(a[2:])})"
        else:
            raise ValueError(f"unexpected key {a!r}")
        return f"Get({key}, {value(b)})"
    if what == "call" and isinstance(b, list):
        return f"Invoke({value(a)}, [{', '.join(map(value, b))}])"
    raise ValueError(f"unexpected event {e!r}")


def observation(raw):
    (kind, result), events, errors = raw
    if not isinstance(events, list) or errors not in ([], ["TypeError"]):
        raise ValueError("unexpected trace or error")
    if kind not in ("ok", "throw") or bool(errors) != (result == "error") or (errors and kind != "throw"):
        raise ValueError("inconsistent completion")
    tag = "Ok" if kind == "ok" else "Err"
    log = ", ".join(map(event, events))
    return f"Observation::mk({tag}({value(result)}), [{log}], [{', '.join(errors)}])"
