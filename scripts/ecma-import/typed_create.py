"""Check the two ToIndex effects, the reaching slot definitions and validation."""
from dataclasses import dataclass
import re

from source import TYPED_BOUNDS, TYPED_HELPER, TYPED_INIT, TYPED_VALIDATE, read_algorithms
from structured import require
from typed_views import TypedReader


@dataclass(frozen=True)
class Limit:
    comparison: str
    error: str


@dataclass(frozen=True)
class Initialize:
    misaligned: str
    detached: str
    order: str
    tracking: Limit
    partial: str
    remainder: Limit
    explicit: Limit


@dataclass(frozen=True)
class Validate:
    outside: str


THROW = r"throw a \*(RangeError|TypeError)\* exception\."


class CreationReader(TypedReader):
    def reject(self, condition, depth=0):
        error, = self.match(re.escape(f"If {condition}, ") + THROW, depth)
        return error

    def limit(self, left, right, depth, *, negative=False):
        relation = "(&lt;|≤)" if negative else "(>|≥)"
        op, error = self.match(rf"If {re.escape(left)} {relation} {right}, " + THROW, depth)
        # The negative test is on a mathematical difference. Compare
        # before natural subtraction, where the sign would be lost.
        return Limit("<" if op in (">", "&lt;") else "<=", error)

    def initialize(self):
        obj, buf = self.param("O"), self.param("buffer")
        start, length = self.param("byteOffset"), self.param("length")
        width = self.bind(f"TypedArrayElementSize({obj})")
        offset = self.bind(f"? ToIndex({start})")
        misaligned = self.reject(f"{offset} modulo {width} ≠ 0")
        fixed = self.bind(f"IsFixedLengthArrayBuffer({buf})")
        self.expect(f"If {length} is not *undefined*, then")
        count = self.bind(f"? ToIndex({length})", 1)
        detached = self.reject(f"IsDetachedBuffer({buf}) is *true*")
        size, order = self.ordered("ArrayBufferByteLength", buf)
        self.expect(f"If {length} is *undefined* and {fixed} is *false*, then")
        tracking = self.limit(offset, size, 1)
        self.expect(f"Set {obj}.[[ByteLength]] to ~auto~.", 1)
        self.expect(f"Set {obj}.[[ArrayLength]] to ~auto~.", 1)
        self.expect("Else,")
        self.expect(f"If {length} is *undefined*, then", 1)
        partial = self.reject(f"{size} modulo {width} ≠ 0", 2)
        byte_count = self.bind(f"{size} - {offset}", 2)
        remainder = self.limit(byte_count, "0", 2, negative=True)
        self.expect("Else,", 1)
        # Only this arm uses the result of the optional conversion. Both
        # arms have to define the same byte count before either slot is set.
        self.expect(f"Let {byte_count} be {count} × {width}.", 2)
        explicit = self.limit(f"{offset} + {byte_count}", size, 2)
        self.expect(f"Set {obj}.[[ByteLength]] to {byte_count}.", 1)
        self.expect(f"Set {obj}.[[ArrayLength]] to {byte_count} / {width}.", 1)
        self.expect(f"Set {obj}.[[ViewedArrayBuffer]] to {buf}.")
        self.expect(f"Set {obj}.[[ByteOffset]] to {offset}.")
        self.expect("Return ~unused~.")
        return Initialize(misaligned, detached, order, tracking, partial, remainder, explicit)

    def validate(self, helper):
        obj, order = self.param("O"), self.param("order")
        self.slot(obj, "TypedArrayName", self.kind)
        self.expect(f"Assert: {obj} has a [[ViewedArrayBuffer]] internal slot.")
        if helper is not None:
            self.expect(f"Return ? ValidateTypedArrayBounds({obj}, {order}).")
            return helper
        return self.bounds_of(obj, order)

    def bounds_of(self, obj, order):
        record = self.typed(f"MakeTypedArrayWithBufferWitnessRecord({obj}, {order})", "TypedWitness")
        outside = self.reject(f"IsTypedArrayOutOfBounds({record}) is *true*")
        self.expect(f"Return {record}.")
        return Validate(outside)


def read(rule, helper=None):
    reader = CreationReader(rule, False)
    if rule.clause == TYPED_INIT:
        reader.plan = reader.initialize()
    elif rule.clause == TYPED_VALIDATE:
        reader.plan = reader.validate(helper)
    else:
        require(rule.clause == TYPED_BOUNDS, "unexpected TypedArray operation")
        reader.plan = reader.bounds_of(reader.param("ta"), reader.param("order"))
    reader.finish()
    return reader


def draft_bounds(text):
    rule, = read_algorithms(text, headers=TYPED_HELPER, productions={})
    return read(rule).plan
