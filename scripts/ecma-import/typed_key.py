"""Read canonical keys and their dispatch in integer-indexed exotic objects."""
from dataclasses import dataclass
import re

from source import CANONICAL, INDEX_GET, INDEX_HAS, INDEX_SET
from structured import require
from view_model import ViewReader


@dataclass(frozen=True)
class Canonical:
    # Sign of the Number returned by the exception to the round-trip test.
    negative: str


@dataclass(frozen=True)
class Branch:
    indexed: str
    ordinary: str


@dataclass(frozen=True)
class Assignment(Branch):
    same: str
    success: str
    valid: str
    result: str


BIT = r"\*(true|false)\*"


class KeyReader(ViewReader):
    def canonical(self):
        arg = self.param("argument")
        sign, = self.match(rf'If {arg} is \*"-0"\*, return \*([-+])0\*<sub>𝔽</sub>\.')
        number = self.typed(f"! ToNumber({arg})", "Number")
        self.expect(f"If ! ToString({number}) is {arg}, return {number}.")
        self.expect("Return *undefined*.")
        return Canonical({"-": "true", "+": "false"}[sign])

    def method_plan(self):
        key, obj = self.param("P"), self.rule.receiver
        self.expect(f"If {key} is a String, then")
        index = self.typed(f"CanonicalNumericIndexString({key})", "Number|Undefined", 1)
        self.arm_types[2] = {key: "String"}
        guard = f"If {index} is not *undefined*, "
        valid = f"IsValidIntegerIndex({obj}, {index})"
        clause = self.rule.clause
        if clause == INDEX_HAS:
            self.expect(guard + f"return {valid}.", 1)
            self.arm_types[3] = {index: "Number"}
            self.expect(f"Return ? OrdinaryHasProperty({obj}, {key}).")
            return Branch("valid_index", "has")

        self.expect(guard + "then", 1)
        receiver = self.param("Receiver")
        self.arm_types[4] = {index: "Number"}
        if clause == INDEX_GET:
            self.expect(f"Return TypedArrayGetElement({obj}, {index}).", 2)
            self.expect(f"Return ? OrdinaryGet({obj}, {key}, {receiver}).")
            return Branch("get_element", "get")

        require(clause == INDEX_SET, "unknown indexed method")
        value = self.param("V")
        same, = self.match(re.escape(f"If SameValue({obj}, {receiver}) is ") + BIT + ", then", 2)
        self.expect(f"Perform ? TypedArraySetElement({obj}, {index}, {value}).", 3)
        self.arm_types[5] = {index: "Number"}
        success, = self.match(rf"Return {BIT}\.", 3)
        test, result = self.match(re.escape(f"If {valid} is ") + rf"{BIT}, return {BIT}\.", 2)
        self.arm_types[7] = {index: "Number"}
        self.expect(f"Return ? OrdinarySet({obj}, {key}, {value}, {receiver}).")
        return Assignment("set_element", "set", same, success, test, result)


def read(rule):
    reader = KeyReader(rule, False)
    reader.plan = reader.canonical() if rule.clause == CANONICAL else reader.method_plan()
    reader.finish()
    return reader
