"""Read the own-key snapshot, per-string descriptor check, and three append modes."""
from dataclasses import dataclass
import re

from batch_model import KeyReader
from source import ENUMERABLE, ENUMERABLE_OPS
from structured import require
from write_model import BIT


TAG = r"~(key|value|key\+value)~"


@dataclass(frozen=True)
class Enumerate:
    reverse: bool
    key_type: str
    enumerable: str
    names: str
    values: str
    entries: str
    value_first: bool


@dataclass(frozen=True)
class Collect:
    kind: str


class Reader(KeyReader):
    def enumerate(self, obj, kind):
        keys = self.own_keys(obj)
        result = self.typed("a new empty List", "List<Value>")
        reverse = self.ahead().endswith(", in reverse List order, do")
        key = self.each(keys, "Key", reverse=reverse)
        ty, = self.match(re.escape(f"If {key} is a ") + "(String|Symbol), then", 1)
        self.after[self.index] = {key: ty}
        desc = self.method(obj, "[[GetOwnProperty]]", (key,), 2, bind=True)
        self.after[self.index] = {desc: "Descriptor|Undefined"}
        guard = f"If {desc} is not *undefined* and {desc}.[[Enumerable]] is "
        enumerable, = self.match(re.escape(guard) + BIT + ", then", 2)
        names, = self.match(re.escape(f"If {kind} is ") + TAG + ", then", 3)
        self.expect(f"Append {key} to {result}.", 4)
        self.expect("Else,", 3)
        value = self.typed(f"? Get({obj}, {key})", "Value", 4)
        values, = self.match(re.escape(f"If {kind} is ") + TAG + ", then", 4)
        self.expect(f"Append {value} to {result}.", 5)
        self.expect("Else,", 4)
        entries, = self.match(re.escape(f"Assert: {kind} is ") + TAG + r"\.", 5)
        require(len({names, values, entries}) == 3, "non-exhaustive enumeration dispatch")
        value_first = self.ahead().endswith(f"CreateArrayFromList(« {value}, {key} »).")
        a, b = (value, key) if value_first else (key, value)
        pair = self.typed(f"CreateArrayFromList(« {a}, {b} »)", "Object", 5)
        self.expect(f"Append {pair} to {result}.", 5)
        self.expect(f"Return {result}.")
        return Enumerate(reverse, ty, enumerable, names, values, entries, value_first)

    def collect(self, value):
        obj = self.typed(f"? ToObject({value})", "Object")
        call = f"? EnumerableOwnProperties({obj}, "
        kind = re.search(re.escape(call) + TAG + r"\)\.$", self.ahead())
        require(kind, "expected call with an enumeration kind")
        values = self.typed(f"{call}~{kind[1]}~)", "List<Value>")
        self.expect(f"Return CreateArrayFromList({values}).")
        return Collect(kind[1])


def read(rule):
    require(rule.clause in ENUMERABLE_OPS, "unknown enumeration operation")
    r = Reader(rule)
    obj = r.names["_O_"]
    r.plan = r.enumerate(obj, r.names["_kind_"]) if rule.clause == ENUMERABLE else r.collect(obj)
    r.finish()
    return r
