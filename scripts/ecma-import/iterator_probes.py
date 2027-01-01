"""Observable iterator protocol events and proposals checked in Heather."""
from dataclasses import dataclass
from itertools import product

from probe_results import Probe, bit

OPEN = ("FactoryThrows", "BadFactory", "MethodThrows", "BadMethod")
STEP = ("NextThrows", "BadNext", "DoneThrows", "StopTrue", "StopObject", "ValueThrows")
YIELD = ("YieldUndefined", "YieldTrue")
CLOSING = ("NoReturn", "NullReturn", "LookupThrows", "BadReturn",
           "ReturnThrows", "ReturnUndefined", "ReturnTrue", "ReturnObject")
EXIT = {"ByBreak": "Broke", "ByReturn": "Returned", "ByThrow": "ThrewBody"}
EVENTS = ("Factory", "ReadNext", "NextCall", "ReadDone", "ReadValue",
          "BodyUndefined", "BodyTrue", "ReadReturn", "ReturnCall", "Wrong")
OUTCOMES = ("Ended", "Broke", "Returned", "ThrewFactory", "ThrewMethod", "ThrewNext", "ThrewDone",
            "ThrewValue", "ThrewBody", "ThrewLookup", "ThrewReturn", "TypeFault", "Unexpected")


@dataclass(frozen=True)
class Case:
    action: str
    closing: str = "ReturnThrows"
    exit: str = "ByThrow"
    twice: bool = False

    def input(self):
        return [self.action, self.closing, self.exit, self.twice]

    def arguments(self):
        return f"b, {self.action}, {self.closing}, {self.exit}, {bit(self.twice)}"

    def term(self):
        return f"observe({self.arguments()})"


def cases():
    # An open failure never reaches a second step. Give all early exits
    # a throwing close method so that a spurious close is observable.
    for action in OPEN:
        yield Case(action)
    for action, twice in product(STEP, (False, True)):
        yield Case(action, twice=twice)
    for args in product(YIELD, CLOSING, EXIT, (False, True)):
        yield Case(*args)


def decode(row):
    if not isinstance(row, list) or len(row) != 2:
        raise ValueError("expected a result and an iterator trace")
    outcome, events = row
    if (outcome not in OUTCOMES or not isinstance(events, list)
            or len(events) > 32 or any(tag not in EVENTS for tag in events)):
        raise ValueError("unknown iterator outcome or event")
    return f"({outcome}, [{', '.join(events)}])"


def predict(case):
    events = ["Factory"]

    def end(outcome):
        return decode([outcome, events])

    a = case.action
    if a == "FactoryThrows":
        return end("ThrewFactory")
    if a == "BadFactory":
        return end("TypeFault")
    events.append("ReadNext")
    if a == "MethodThrows":
        return end("ThrewMethod")
    if a == "BadMethod":
        return end("TypeFault")
    if case.twice:
        events.extend(["NextCall", "ReadDone", "ReadValue", "BodyTrue"])
    events.append("NextCall")
    if a == "NextThrows":
        return end("ThrewNext")
    if a == "BadNext":
        return end("TypeFault")
    events.append("ReadDone")
    if a == "DoneThrows":
        return end("ThrewDone")
    if a in ("StopTrue", "StopObject"):
        return end("Ended")
    events.append("ReadValue")
    if a == "ValueThrows":
        return end("ThrewValue")
    events.append("BodyUndefined" if a == "YieldUndefined" else "BodyTrue")
    events.append("ReadReturn")
    answer = EXIT[case.exit]
    c = case.closing
    if c in ("NoReturn", "NullReturn"):
        return end(answer)
    if c in ("LookupThrows", "BadReturn"):
        error = "ThrewLookup" if c == "LookupThrows" else "TypeFault"
    else:
        events.append("ReturnCall")
        if c == "ReturnObject":
            return end(answer)
        error = "ThrewReturn" if c == "ReturnThrows" else "TypeFault"
    return end(answer if case.exit == "ByThrow" else error)


def certificate(case):
    if case.action in OPEN:
        return ["    { Refl() }"]
    if case.action in YIELD:
        v = "Undefined" if case.action == "YieldUndefined" else "Boolean(true)"
        proof = f"close_case({case.arguments()}, {v}, Refl(), Refl(), Refl(), Refl(), Refl())"
    else:
        proof = f"on_entry({case.arguments()}, Refl(), Refl())"
    return ["    {", f"        rw({proof});", "        Refl()", "    }"]


PROBE = Probe("iterators_checked", "iterator", "iterator_end", "IteratorTrial",
              "(b: PropertyOps<State>)", certificate=certificate)
