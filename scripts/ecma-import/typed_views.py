"""Read the two kinds of view and keep explicit byte and element counts distinct."""
from dataclasses import dataclass

from size_steps import COUNT
from source import (ANY_VIEW_OUT, IS_VIEW, LOCAL_SIZE, SHARED_SIZE, TYPED_BUFFER, TYPED_BYTES, TYPED_COUNT,
                    TYPED_LENGTH, TYPED_OFFSET, TYPED_OUT, TYPED_RECORD, TYPED_SIZE)
from structured import require
from view_emit import ORDERS
from view_model import NAME, ViewReader


@dataclass(frozen=True)
class Getter:
    order: str
    earlier: bool = False


@dataclass(frozen=True)
class BufferSize:
    shared: bool
    error: str
    order: str = ""


class TypedReader(ViewReader):
    kind = "TypedArray"
    length_slot = "ArrayLength"
    record_parameter = "taRecord"

    def explicit_end(self, view, start, end):
        size = self.bind(f"TypedArrayElementSize({view})", 1)
        amount = f"{view}.[[ArrayLength]] × {size}"
        if not self.earlier:
            amount = self.bind(amount, 1)
        self.expect(f"Let {end} be {start} + {amount}.", 1)

    def fixed(self, record, slot):
        view = self.typed(f"{record}.[[Object]]", self.kind)
        value = f"{view}.[[{slot}]]"
        self.expect(f"If {value} is not ~auto~, return {value}.")
        return view

    def length(self):
        record = self.param(self.record_parameter)
        self.expect(f"Assert: IsTypedArrayOutOfBounds({record}) is *false*.")
        view = self.fixed(record, "ArrayLength")
        self.expect(f"Assert: IsFixedLengthArrayBuffer({view}.[[ViewedArrayBuffer]]) is *false*.")
        offset = self.bind(f"{view}.[[ByteOffset]]")
        size = self.bind(f"TypedArrayElementSize({view})")
        length = self.bind(f"{record}.[[CachedBufferByteLength]]")
        self.expect(f"Assert: {length} is not ~detached~.")
        args = self.match(rf"Return {COUNT.pattern}\.")
        require(args == (length, offset, size), "expected the number of complete elements after the offset")

    def byte_length(self):
        record = self.param(self.record_parameter)
        if self.earlier:
            self.expect(f"If IsTypedArrayOutOfBounds({record}) is *true*, return 0.")
            count = self.bind(f"TypedArrayLength({record})")
            self.expect(f"If {count} = 0, return 0.")
        else:
            self.expect(f"Assert: IsTypedArrayOutOfBounds({record}) is *false*.")
        view = self.fixed(record, "ByteLength")
        if not self.earlier:
            count = self.bind(f"TypedArrayLength({record})")
        size = self.bind(f"TypedArrayElementSize({view})")
        if not self.earlier:
            self.expect(f"NOTE: The returned byte length is always an integer multiple of {size}, "
                        "even when the underlying buffer has been resized to a non-integer multiple.")
        self.expect(f"Return {count} × {size}.")
        return self.earlier

    def ordered(self, operation, arg, depth=0):
        name, order = self.match(rf"Let {NAME} be {operation}\({arg}, (~[a-z-]+~)\)\.", depth)
        require(name not in self.bound and order in ORDERS, "unexpected binding or read order")
        self.bound.add(name)
        return name, order

    def observe(self, kind, obj, depth=0):
        name, order = self.ordered(f"Make{kind}WithBufferWitnessRecord", obj, depth)
        self.types[name] = "TypedWitness" if kind == self.kind else "ViewWitness"
        return name, order

    def outside(self):
        obj = self.param("O")
        self.expect(f"If {obj} has a [[DataView]] internal slot, then")
        self.arm_types[self.index + 1] = {obj: "DataView"}
        record, data = self.observe("DataView", obj, 1)
        self.expect(f"Return IsViewOutOfBounds({record}).", 1)
        # The input is a union of two disjoint brands. The first arm returned.
        self.arm_types[self.index + 1] = {obj: self.kind}
        record, elements = self.observe(self.kind, obj)
        self.expect(f"Return IsTypedArrayOutOfBounds({record}).")
        return data, elements

    def is_view(self):
        obj = self.param("arg")
        self.expect(f"If {obj} is not an Object, return *false*.")
        self.expect(f"If {obj} has a [[ViewedArrayBuffer]] internal slot, return *true*.")
        self.expect("Return *false*.")

    def buffer(self):
        obj = self.typed("the *this* value", "Value")
        self.slot(obj, "ArrayBufferData", "ArrayBuffer")
        flag, error = self.match(rf"If IsSharedArrayBuffer\({obj}\) is \*(true|false)\*, "
                                 r"throw a \*(TypeError|RangeError)\* exception\.")
        shared = self.rule.clause == SHARED_SIZE
        require(shared == (flag == "false"), "unexpected SharedArrayBuffer check")
        if shared:
            length, order = self.ordered("ArrayBufferByteLength", obj)
        else:
            self.expect(f"If IsDetachedBuffer({obj}) is *true*, return *+0*<sub>𝔽</sub>.")
            length = self.bind(f"{obj}.[[ArrayBufferByteLength]]")
            order = ""
        self.expect(f"Return 𝔽({length}).")
        return BufferSize(shared, error, order)

    def getter(self):
        key = self.rule.clause
        obj = self.typed("the *this* value", "Value")
        self.slot(obj, "TypedArrayName", self.kind)
        if key == TYPED_COUNT:
            self.expect(f"Assert: {obj} has [[ViewedArrayBuffer]] and [[ArrayLength]] internal slots.")
        else:
            self.expect(f"Assert: {obj} has a [[ViewedArrayBuffer]] internal slot.")
        if key == TYPED_BUFFER:
            buffer = self.bind(f"{obj}.[[ViewedArrayBuffer]]")
            self.expect(f"Return {buffer}.")
            return None
        record, order = self.observe(self.kind, obj)
        early = self.earlier and key == TYPED_SIZE
        if not early:
            self.expect(f"If IsTypedArrayOutOfBounds({record}) is *true*, return *+0*<sub>𝔽</sub>.")
        expression = {TYPED_OFFSET: f"{obj}.[[ByteOffset]]", TYPED_COUNT: f"TypedArrayLength({record})",
                      TYPED_SIZE: f"TypedArrayByteLength({record})"}
        size = self.bind(expression[key])
        self.expect(f"Return 𝔽({size}).")
        return Getter(order, early)


def read(rule, earlier=False):
    reader = TypedReader(rule, earlier)
    operations = {
        TYPED_RECORD: reader.record, TYPED_OUT: reader.bounds, TYPED_LENGTH: reader.length,
        TYPED_BYTES: reader.byte_length, ANY_VIEW_OUT: reader.outside, IS_VIEW: reader.is_view,
        LOCAL_SIZE: reader.buffer, SHARED_SIZE: reader.buffer,
    }
    reader.plan = operations.get(rule.clause, reader.getter)()
    reader.finish()
    return reader
