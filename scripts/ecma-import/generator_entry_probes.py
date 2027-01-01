"""Propose observations at the call boundary and after two intrinsic generator methods."""
from dataclasses import dataclass
from itertools import product

from generator_probes import CALL, MODES, args, sample, token
from probe_results import Probe, bit


DEFAULTS = {
    "Object": ("Object(2)", "Ok(Symbol(0))"),
    "Null": ("Null", "Ok(Symbol(0))"),
    "Primitive": ("Symbol(3)", "Ok(Symbol(0))"),
    "Abrupt": ("Object(2)", "Err(Symbol(1))"),
}
BODIES = {"normal": "FallThrough", "return": "GiveBack", "throw": "ThrowIt"}


@dataclass(frozen=True)
class Case:
    default: str
    body: str
    arg: str
    first: str
    second: str

    def input(self):
        return ["entry", self.default, self.body, self.arg, self.first, self.second]

    def arguments(self):
        value, outcome = DEFAULTS[self.default]
        init = f"Initializer::mk({value}, {outcome})"
        return (f"{init}, {BODIES[self.body]}, {args(self.arg, 2)}, "
                f"{CALL[self.first]}(Symbol(4)), {CALL[self.second]}(Symbol(5))")

    def term(self):
        return f"q.observe(AfterInit, {self.arguments()})"


def cases():
    for row in product(DEFAULTS, BODIES, MODES, CALL, CALL):
        yield Case(*row)


def descriptor(row):
    if row is None:
        return "None"
    if not isinstance(row, list) or len(row) != 4:
        raise ValueError("expected a data descriptor for the generator prototype")
    value, *flags = row
    if value in ("Original", "Object", "Null"):
        v = {"Original": "Object(1)", "Object": "Object(2)", "Null": "Null"}[value]
    else:
        v = token(value)
    return f"Some(DataProperty({v}, {', '.join(map(bit, flags))}))"


def trial(row):
    if row == ["BadCall"]:
        return "BadCall"
    if isinstance(row, list) and len(row) == 2 and row[0] == "AtCall":
        return f"AtCall({token(row[1])})"
    if isinstance(row, list) and len(row) == 4 and row[0] == "AtMethods":
        _, parent, a, b = row
        if type(parent) is not int or not 1 <= parent <= 3:
            raise ValueError("expected a known prototype")
        return f"AtMethods(Parent({parent}), [{sample(a)}, {sample(b)}])"
    raise ValueError("expected a call outcome or two method results")


def decode(row):
    if not isinstance(row, list) or len(row) != 2:
        raise ValueError("expected a prototype property and a generator call")
    return f"({descriptor(row[0])}, {trial(row[1])})"


def predict(case, *, early=False):
    use = case.arg in ("Missing", "Explicit")
    name = case.default if use else "Original"
    prop = {"Primitive": 3, "Abrupt": "Object"}.get(name, name)
    cell = [prop, True, False, False]
    if name == "Abrupt":
        return decode([cell, ["AtCall", 1]])
    parent = 1 if early else {"Original": 1, "Object": 2}.get(name, 3)

    def exit_of(command, value):
        if command == "throw":
            return ["Throw", value]
        return ["Result", value if command == "return" else "Undefined", True]

    first = exit_of(case.body, 0 if use else 2) if case.first == "next" else exit_of(case.first, 4)
    return decode([cell, ["AtMethods", parent, first, exit_of(case.second, 5)]])


def certificate(case):
    return ["    {", f"        rw(q.answers(AfterInit, {case.arguments()}));", "        Refl()", "    }"]


def difference(case, actual):
    # An alternative may simply be wrong in some other way. If it
    # matches the early read, prove that diagnosis as well.
    if actual != predict(case, early=True):
        return "by decide"
    args = case.arguments()
    return f"""have earlier: q.observe(BeforeInit, {args}) = {actual} := {{
            rw(q.answers(BeforeInit, {args}));
            Refl()
        }};
        rw(earlier.symm, q.answers(BeforeInit, {args}));
        by decide"""


PROBE = Probe("generator_entry_checked", "generator", "generator_order", "Generator",
              "(q: Scene)", certificate=certificate, difference=difference, observation_args="(q)")
