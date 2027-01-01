"""Propose a witness for each script. The Heather checker verifies every step."""
from dataclasses import dataclass
from itertools import product

from probe_results import Probe, bit


FIRST = {"none": "NoOuter", "ok": "Release", "throw": "FailOuter"}
MIDDLE = {"fulfill": "Fulfill", "throw": "Immediate", "reject": "RejectLater",
          "viaSync": "ViaSync", "syncThrow": "ViaThrow"}
FAILED = {"getThrow": "FailedGet", "invalid": "InvalidMethod", "missing": "NoMethod",
          "backupThrow": "FailedBackup", "badBackup": "InvalidBackup", "primitive": "PrimitiveValue"}
LAST = {"none": "NoTail", "null": "NullTail", "undefined": "UndefinedTail",
        "fulfill": "GoodTail", "throw": "ThrowTail", "reject": "RejectTail"}
BODY = {"normal": "ContinueBody", "return": "GiveValue", "throw": "FailBody"}


@dataclass(frozen=True)
class Case:
    first: str
    middle: str
    last: str
    body: str

    def input(self):
        return [self.first, self.middle, self.last, self.body]

    def args(self):
        mid = (MIDDLE | FAILED | {"none": "Omitted"})[self.middle]
        return f"host, {FIRST[self.first]}, {mid}, {LAST[self.last]}, {BODY[self.body]}"

    def term(self):
        return f"observe({self.args()})"


def cases():
    for row in product(FIRST, MIDDLE, LAST, BODY):
        yield Case(*row)
    # If registration failed the tail declaration and body never run.
    for first, middle in product(FIRST, FAILED):
        yield Case(first, middle, "throw", "throw")
    # Synchronous cleanup in isolation and with just a nullish marker.
    for first, last, body in product(FIRST, ("none", "null", "undefined"), BODY):
        yield Case(first, "none", last, body)


ACTIONS = {"async": "ReadAsync", "sync": "ReadSync", "call": "Called", "then": "ReadThen", "bad": "Wrong"}


def event(item):
    if not isinstance(item, list) or len(item) != 2 or type(item[1]) is not int:
        raise ValueError("expected a resource event and its index")
    action, index = item
    if item == ["body", 0]:
        return "BodyRan"
    if not isinstance(action, str) or action not in ACTIONS or index not in (1, 2, 3):
        raise ValueError("unknown resource event")
    return f"{ACTIONS[action]}({index})"


def label(value):
    if type(value) is not int or not -1 <= value <= 4:
        raise ValueError("expected a body, resource, TypeError or foreign value")
    return str(5 if value == -1 else value)


def sequence(items):
    return "[" + ", ".join(items) + "]"


@dataclass(frozen=True)
class Observation:
    term: str
    wrapped: bool = False
    message: bool = False


def decode(row):
    if (not isinstance(row, list) or len(row) != 2 or not isinstance(row[0], list)
            or not isinstance(row[1], list) or not row[1]):
        raise ValueError("expected events and a completion")
    trace, answer = row
    events = sequence(map(event, trace))
    if answer == ["normal"]:
        return Observation(f"({events}, Done)")
    if answer[0] == "return" and len(answer) == 2:
        return Observation(f"({events}, Returned({label(answer[1])}))")
    if answer[0] == "throw" and len(answer) == 4 and isinstance(answer[1], list) and answer[1]:
        _, chain, shape, message = answer
        bit(message)
        if len(chain) == 1 and (message or shape is not True):
            raise ValueError("unexpected wrapper attributes on a single exception")
        result = f"Threw({sequence(map(label, chain))}, {bit(shape)})"
        return Observation(f"({events}, {result})", len(chain) > 1, message)
    raise ValueError("expected a return, throw or normal completion")


def value(tag):
    return "Object(60)" if tag == 4 else f"Symbol({tag})"


def prepare(case):
    events = []
    records = []
    if case.first != "none":
        events.append(["sync", 1])
        records.append("Registered(SyncDispose, Some(1), DirectDispose(11))")
    if case.middle not in ("none", "primitive"):
        events.append(["async", 2])
    fallback = case.middle in ("viaSync", "syncThrow")
    if fallback or case.middle in ("missing", "backupThrow", "badBackup"):
        events.append(["sync", 2])
    if case.middle in FAILED:
        error = 2 if case.middle in ("getThrow", "backupThrow") else 4
        return events, records, [error]
    method = "AdaptDispose(Registration::adapter(host.realm, 12))" if fallback else "DirectDispose(22)"
    if case.middle != "none":
        records.append(f"Registered(AsyncDispose, Some(2), {method})")
    if case.last in ("throw", "reject", "fulfill"):
        events.append(["async", 3])
        records.append("Registered(AsyncDispose, Some(3), DirectDispose(23))")
    elif case.last != "none":
        records.append("EmptyAsync")
    events.append(["body", 0])
    return events, records, [0] if case.body == "throw" else []


def proposal(case):
    # Record the stack before disposal. The proof checks that registration
    # actually builds it, including both reads when the method is adapted.
    events, records, failures = prepare(case)
    initial = sequence(map(event, reversed(events)))
    fresh = ", fresh = 61" if failures == [4] else ""
    result = (f"Disposal::raised({value(failures[0])})" if case.middle in FAILED
              else f"outcome({BODY[case.body]})")
    lines = [
        "    {",
        f"        let point := Ready::mk(Registration::Active::mk({sequence(records)},",
        f"            start with {{ events = {initial}{fresh} }}), {result});",
    ]
    state = "point.active.state"
    path = []

    def reply(answer, change=None):
        nonlocal state
        if change:
            state = f"s{len(path)}"
            lines.append(f"        let {state} := {change};")
        path.append(f"{answer}, {state}, Refl()")

    def raised(index):
        if failures:
            id_ = 99 + len(failures)
            old = value(failures[0]) if len(failures) == 1 else f"Object({id_ - 1})"
            fields = f"Disposal::fields(Symbol({index}), {old})"
            reply(id_, f"{state} with {{ errors = [{fields}, ..{state}.errors] }}")
        failures.insert(0, index)

    def call(index, action):
        events.append(["call", index])
        next_ = f"note({state}, Called({index}))"
        if action == "throw":
            reply(f"Err(Symbol({index}))", next_)
            raised(index)
        elif action in ("viaSync", "syncThrow"):
            answer = "Ok(Undefined)" if action == "viaSync" else "Err(Symbol(2))"
            change = f"realm = Some(host.realm.current), promise = Some({answer})"
            reply("Ok(Object(34))", f"{next_} with {{ {change} }}")
            reply(answer)
            if action == "syncThrow":
                raised(index)
        elif action == "ok":
            reply("Ok(Object(41))", next_)
        else:
            reply(f"Ok(Object({30 + index}))", next_)
            if action == "reject":
                reply(f"Err(Symbol({index}))")
                raised(index)
            else:
                reply(f"Ok(Symbol({index}))")

    if case.middle not in FAILED:
        if case.last in ("throw", "reject", "fulfill"):
            call(3, case.last)
        if case.middle != "none":
            call(2, case.middle)
    if case.first != "none":
        call(1, case.first)
    args = f"{case.args()}, point, {sequence(map(event, events))}"
    if failures:
        answer = ["throw", failures, True, False]
        args += f", {value(failures[-1])}, {sequence(map(value, failures[:-1]))}"
        path.extend(["Refl()"] * 4)
        law = "failed"
    else:
        answer = ["return", 0] if case.body == "return" else ["normal"]
        args += ", Returned(0)" if case.body == "return" else ", Done"
        path.extend(["Refl()"] * 2)
        law = "finished"
    proof = ",\n                ".join(path)
    lines += [f"        {law}({args}, Refl(),", f"            ⟨{proof}⟩)", "    }"]
    return decode([events, answer]).term, lines


def predict(case):
    return proposal(case)[0]


def certificate(case):
    return proposal(case)[1]


PROBE = Probe("disposal_checked", "disposal", "disposal_report", "DisposalTrial",
              "(host: Host)", certificate=certificate, observation_args="(host)")
