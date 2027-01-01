"""Check block-entry observations against translated declarations and reads."""
from collections import Counter
from dataclasses import dataclass, replace

from block_cases import ARITIES, Case, certificate, prelude
from probe_results import Probe, bit
from shell_probes import collect


@dataclass(frozen=True)
class Reading:
    length: int | None = None
    order: tuple[str, ...] = ()
    name: str = ""
    name_flags: str = ""
    length_flags: str = ""
    constructible: bool = False
    equal: bool = False
    prototype: str = ""

    def __str__(self):
        if self.length is None:
            return "SyntaxError"
        return (f'Seen(Ok(Str(JSString::ascii("{self.name}"))), Ok(Number(Parameters::number({self.length}))), '
                f'{self.name_flags}, {self.length_flags}, {keys(self.order)}, {bit(self.constructible)}, '
                f'{truth(self.equal)}, {self.prototype})')


def difference(c, actual):
    # Choose a small certificate. Heather checks each projection
    # against the two complete results, including the Number conversion.
    expected = prediction(c)
    n, m = expected.length, actual.length
    if n is None or m is None:
        return "by decide"
    if n != m:
        return f"by_count({n}, {m}, by decide, by decide, Refl(), Refl())"
    if expected.order != actual.order:
        return "by_order(by decide)"
    return "by decide"


BLOCK = Probe("block_entries", "block", "block_difference", "BlockInit::Functions::Probe",
              "(mode: First, h: Hooks<Unit>, r: Instantiate::Realm)",
              certificate=certificate, prelude=prelude, difference=difference)
LEGACY = ("arguments", "caller")
KEYS = ("name", "length", "prototype", "constructor", *LEGACY)


@dataclass(frozen=True)
class Trial:
    first: str
    program: Case

    def input(self):
        return [self.first, self.program.input()]


def flags(raw):
    if raw is None:
        return "Missing"
    if not isinstance(raw, list) or len(raw) not in (2, 3):
        raise ValueError("expected data or accessor attributes")
    label = "Data" if len(raw) == 3 else "Accessor"
    return f"{label}({', '.join(map(bit, raw))})"


def checked(names):
    if (not isinstance(names, list) or not all(n in KEYS for n in names)
            or len(set(names)) != len(names)):
        raise ValueError("expected distinct function keys")
    return tuple(names)


def keys(names):
    return "Ok([" + ", ".join(f'StringKey(JSString::ascii("{k}"))' for k in names) + "])"


def truth(value):
    return f"Ok(Boolean({bit(value)}))"


def prototype(raw):
    if raw is None:
        return "Absent"
    if raw is False:
        return "NonObject"
    if not isinstance(raw, list) or len(raw) != 3:
        raise ValueError("expected prototype attributes, keys and own link")
    attrs, names, own = raw
    link = "NoOwnLink"
    if own is not None:
        if not isinstance(own, list) or len(own) != 3:
            raise ValueError("expected link attributes and two comparisons")
        link = f"OwnLink({flags(own[0])}, {truth(own[1])}, {truth(own[2])})"
    return f"Present({flags(attrs)}, {keys(checked(names))}, {link})"


def observation(raw, *, legacy=False, extensions=None):
    if raw == "SyntaxError":
        return Reading()
    if not isinstance(raw, list) or len(raw) != 8:
        raise ValueError("expected function metadata, identity and prototype")
    name, length, na, la, own, ctor, equal, proto = raw
    if name not in ("f", "g", "") or type(length) is not int or not 0 <= length < 2 ** 53:
        raise ValueError("unexpected function name or arity")
    own = checked(own)
    bit(ctor)
    bit(equal)
    if legacy:
        # Check even the keys omitted from the comparison. The prelude
        # proves this eligibility judgment for every input.
        if extensions is not None:
            extensions.update(n for n in own if n in LEGACY)
        own = tuple(n for n in own if n not in LEGACY)
    return Reading(length, own, name, flags(na), flags(la), ctor, equal, prototype(proto))


def prediction(c):
    if c.invalid():
        return Reading()
    simple = [False, False, True]
    ctor = c.kind == "function"
    order = ["length", "name"]
    proto = None
    if c.kind != "async":
        order.append("prototype")
        link = [[True, False, True], True, False] if ctor else None
        proto = [[True, False, False], ["constructor"] if ctor else [], link]
    return observation(["f", ARITIES[c.shape], simple, simple, order, ctor, False, proto])


def describe(c, actual):
    expected = prediction(c)
    if expected.length is None or actual.length is None:
        return f"expected {expected}, got {actual}"
    if replace(actual, order=expected.order) == expected:
        return f"own keys {list(actual.order)}, expected {list(expected.order)}"
    if replace(actual, length=expected.length) == expected:
        return f"length {actual.length}, expected {expected.length}"
    return f"expected {expected}, got {actual}"


def summarize(misses):
    groups = {}
    for case, actual in misses:
        groups.setdefault(describe(case, actual), []).append(case)
    for reason, samples in groups.items():
        c = samples[0]
        yield f"  FAIL {len(samples)} × {reason}. Example {c.number}  {c}"


def readings(args, programs):
    results = {}
    # Use a fresh shell process or browser batch per order. The theorem
    # is universal in this choice, so certify each program only once.
    for first in ("name", "length", "keys"):
        trials = [Trial(first, p) for p in programs]
        for engine, raw in collect(args, BLOCK.prefix, trials, lambda x: x).items():
            label = f"{engine} ({first} first)"
            counts = Counter()
            results[label] = [observation(x, legacy=c.legacy(), extensions=counts)
                              for c, x in zip(programs, raw, strict=True)]
            if counts:
                print(label + " optional own keys: " + ", ".join(f"{k}={counts[k]}" for k in LEGACY))
    return results
