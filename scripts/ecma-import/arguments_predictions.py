"""Finite proposals for arguments objects. Every intermediate point and
every flag is proved from the supplied list, header and edit descriptors.
"""
from dataclasses import dataclass, replace

from arguments_cases import Case


@dataclass(frozen=True)
class Cell:
    # An absent index has no Cell. An accessor can have either or both
    # of the public functions, independently of that absence.
    value: str = "u"
    writable: bool = False
    enumerable: bool = False
    configurable: bool = False
    access: bool = False
    get: bool = False
    put: bool = False

    def row(self):
        fields = ["accessor", self.get, self.put] if self.access else [self.value, self.writable]
        return [*fields, self.enumerable, self.configurable]

    def read(self, away):
        if self.access:
            return ("31" if away else "30") if self.get else "u"
        return self.value


def fresh(v):
    return Cell(v, True, True, True)


EDITS = {
    "empty": {}, "pin": dict(configurable=False), "reopen": dict(configurable=True),
    "hide": dict(enumerable=False), "show": dict(enumerable=True),
    "value": dict(value="23"), "undef": dict(value="u"),
    "lock": dict(writable=False), "unlock": dict(writable=True),
    "override": dict(value="23", writable=False), "clear": dict(value="u", writable=False),
    "fixed": dict(value="23", writable=False, configurable=False),
    "access": dict(get=True, put=True), "getter": dict(get=True), "setter": dict(put=True),
    "silent": dict(get=False, put=False),
}


def accepts(old, d):
    if old is None or old.configurable:
        return True
    if d.get("configurable") or d.get("enumerable", old.enumerable) != old.enumerable:
        return False
    if old.access:
        return ("value" not in d and "writable" not in d and d.get("get", old.get) == old.get
                and d.get("put", old.put) == old.put)
    if "get" in d or "put" in d:
        return False
    return old.writable or not d.get("writable") and d.get("value", old.value) == old.value


@dataclass(frozen=True)
class Point:
    x: str
    cell: Cell | None
    link: int | None = None
    other: Cell | None = None

    def visible(self):
        return self.cell if self.link is None else replace(self.cell, value=self.x)

    def read(self, away):
        current = self.visible()
        return "u" if current is None else current.read(away)

    def define(self, fields):
        cell = self.visible()
        if not accepts(cell, fields):
            return False, self
        if not fields and cell is not None:
            return True, self
        methods = "get" in fields or "put" in fields
        if cell is None:
            cell = Cell(access=methods)
        elif methods and not cell.access or cell.access and ("value" in fields or "writable" in fields):
            cell = Cell(enumerable=cell.enumerable, configurable=cell.configurable, access=methods)
        changed = replace(cell, **fields)
        if self.link is None:
            return True, replace(self, cell=changed)
        link = None if methods or fields.get("writable") is False else self.link
        return True, replace(self, x=fields.get("value", self.x), cell=changed, link=link)

    def assign(self, v, away):
        if self.cell and self.cell.access:
            return (True, replace(self, x="19")) if self.cell.put else (False, self)
        if self.cell and not self.cell.writable:
            return False, self
        if away:
            return True, replace(self, other=fresh(v))
        if self.cell is None:
            return True, replace(self, cell=fresh(v))
        return self.define(dict(value=v))

    def change(self, op):
        if op == "drop":
            if self.cell and not self.cell.configurable:
                return False, self
            return True, replace(self, cell=None, link=None)
        if op == "put":
            return self.assign("17", False)
        return self.define(EDITS[op])


def start(c):
    names = {"Single": "x", "Twice": "xx", "Right": "yx", "Left": "xy", "Apart": "xyx",
             "FirstOfThree": "xyz", "BeforeLast": "xxy"}.get(c.header, "")
    active = [i for i in range(len(names)) if i < c.count and names.rindex(names[i]) == i]
    link = 10 + 2 * active[::-1].index(c.index) if c.index in active else None
    return Point("11", fresh(str(7 + c.index)) if c.index < c.count else None, link)


def proposal(case: Case):
    points = [start(case.call)]
    flags = []
    for op in case.edits:
        ok, mid = points[-1].change(op)
        flags.append(ok)
        points.append(mid)
    later = replace(points[-1], x="12")
    return points, flags, later.assign("13", case.away)


def answer(case: Case):
    points, flags, (written, end) = proposal(case)
    pre, mid = points[0], points[-1]

    def describe(c):
        return None if c is None else c.row()

    return [pre.read(case.away), flags, mid.x, describe(mid.visible()),
            replace(mid, x="12").read(case.away), written, end.x,
            describe(end.visible()), describe(end.other)]
