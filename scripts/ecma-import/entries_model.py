"""Read the two projections of an own-key snapshot and its conversion to an Array.

The loop in GetOwnPropertyKeys reads no descriptors. CreateArrayFromList
uses a mathematical counter and converts it through a Number on each write.
"""
from dataclasses import dataclass
import re

from batch_model import KeyReader
from source import ARRAY_FROM_LIST, GET_KEYS, OWN_NAMES, OWN_SYMBOLS, REFLECT_KEYS
from structured import require


TAG = r"~(string|symbol)~"


@dataclass(frozen=True)
class Fill:
    reverse: bool


@dataclass(frozen=True)
class Select:
    symbol: str
    string: str


@dataclass(frozen=True)
class Filter:
    tag: str


@dataclass(frozen=True)
class Reflect:
    error: str


class Reader(KeyReader):
    def array(self, elements):
        obj = self.typed("! ArrayCreate(0)", "Array")
        n = self.typed("0", "Index")
        reverse = self.ahead().endswith(", in reverse List order, do")
        item = self.each(elements, "Value", reverse=reverse)
        self.expect(f"Perform ! CreateDataPropertyOrThrow({obj}, ! ToString(𝔽({n})), {item}).", 1)
        self.expect(f"Set {n} to {n} + 1.", 1)
        self.expect(f"Return {obj}.")
        return Fill(reverse)

    def select(self, source, kind):
        obj = self.typed(f"? ToObject({source})", "Object")
        keys = self.own_keys(obj)
        out = self.typed("a new empty List", "List<Key>")
        key = self.each(keys, "Key")
        first = re.escape(f"If {key} is a Symbol and {kind} is ")
        second = re.escape(f", or if {key} is a String and {kind} is ")
        symbol, string = self.match(first + TAG + second + TAG + ", then", 1)
        self.expect(f"Append {key} to {out}.", 2)
        self.expect(f"Return {out}.")
        return Select(symbol, string)

    def caller(self, source):
        call = re.escape(f"Return CreateArrayFromList(? GetOwnPropertyKeys({source}, ")
        tag, = self.match(call + TAG + r"\)\)\.")
        return Filter(tag)

    def reflect(self, target):
        error = self.guard(target)
        keys = self.own_keys(target)
        self.expect(f"Return CreateArrayFromList({keys}).")
        return Reflect(error)


def read(rule):
    r = Reader(rule)
    if rule.clause == ARRAY_FROM_LIST:
        r.plan = r.array(r.names["_elements_"])
    elif rule.clause == GET_KEYS:
        r.plan = r.select(r.names["_O_"], r.names["_type_"])
    elif rule.clause in (OWN_NAMES, OWN_SYMBOLS):
        r.plan = r.caller(r.names["_O_"])
    else:
        require(rule.clause == REFLECT_KEYS, "unknown key result operation")
        r.plan = r.reflect(r.names["_target_"])
    r.finish()
    return r
