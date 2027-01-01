"""One index, two possible receivers and a chain of property edits."""
from dataclasses import dataclass


@dataclass(frozen=True)
class Call:
    header: str
    count: int
    index: int

    def terms(self):
        vs = ", ".join(f"number({7 + i})" for i in range(self.count))
        return f'{self.header}, [{vs}], StringKey(JSString::ascii("{self.index}"))'

    def name(self):
        return f"start_{self.header}_{self.count}_{self.index}"


@dataclass(frozen=True)
class Case:
    call: Call
    edits: tuple[str, ...]
    away: bool

    def input(self):
        c = self.call
        return [c.header, c.count, str(c.index), list(self.edits), self.away]

    def term(self):
        ops = ", ".join(action(op) for op in self.edits)
        return f"observe(b, {self.call.terms()}, [{ops}], {str(self.away).lower()})"


DESCRIPTORS = {
    "empty": "GenericFields, None, None",
    "pin": "GenericFields, None, Some(false)",
    "reopen": "GenericFields, None, Some(true)",
    "hide": "GenericFields, Some(false), None",
    "show": "GenericFields, Some(true), None",
    "lock": "WritableField(false), None, None",
    "unlock": "WritableField(true), None, None",
    "value": "ValueField(number(23), None), None, None",
    "override": "ValueField(number(23), Some(false)), None, None",
    "fixed": "ValueField(number(23), Some(false)), None, Some(false)",
    "undef": "ValueField(Undefined, None), None, None",
    "clear": "ValueField(Undefined, Some(false)), None, None",
    "access": "GetterField(Some(4), Some(Some(5))), None, None",
    "getter": "GetterField(Some(4), None), None, None",
    "setter": "SetterField(Some(5)), None, None",
    "silent": "GetterField(None, Some(None)), None, None",
}


def action(name):
    if name in ("drop", "put"):
        return name.capitalize()
    return "Change(PropertyDescriptor::mk(" + DESCRIPTORS[name] + "))"


def calls():
    # Whenever this key is linked, its parameter is x. Include both
    # earlier duplicates, missing actuals and actuals past the formals.
    for h, positions in {
        "Single": [(0, 0), (1, 0), (2, 1)],
        "Twice": [(1, 0), (1, 1), (2, 0), (2, 1)],
        "Right": [(1, 1), (2, 1)],
        "Apart": [(2, 0), (3, 0), (3, 2)],
        "Left": [(1, 0), (2, 0)], "FirstOfThree": [(3, 0)],
        "BeforeLast": [(3, 0), (3, 1)],
        "StrictFn": [(1, 0)],
        "Defaulted": [(1, 0)],
        "RestFn": [(2, 0)],
    }.items():
        for count, index in positions:
            yield Call(h, count, index)


def cases():
    paths = [(), ("put",), ("drop",), *((op,) for op in DESCRIPTORS),
             ("pin", "drop"), ("pin", "access"), ("pin", "hide"), ("pin", "lock"),
             ("pin", "override"), ("pin", "clear"), ("pin", "fixed"), ("pin", "value"),
             ("pin", "value", "lock"), ("pin", "undef", "lock"),
             ("pin", "put", "override"), ("pin", "hide", "clear"),
             ("pin", "reopen"), ("lock", "unlock"),
             ("lock", "value"), ("lock", "drop", "put"), ("drop", "value"),
             ("drop", "put"), ("getter", "setter"), ("access", "value"),
             ("setter", "put", "drop"), ("hide", "value", "lock"),
             ("pin", "drop", "access", "put")]
    for call in calls():
        for path in paths:
            for away in (False, True):
                yield Case(call, path, away)
