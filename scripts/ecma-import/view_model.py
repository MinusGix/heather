"""Lower the DataView clauses with a shared, checked slot refinement."""
import re

from references import Reader
from source import PARAMETER, VIEW_BUFFER, VIEW_LENGTH, VIEW_OFFSET, VIEW_OUT, VIEW_RECORD, VIEW_SIZE
from structured import require
import view_emit

NAME = "(" + PARAMETER.pattern + ")"


class ViewReader(Reader):
    def __init__(self, rule, earlier):
        super().__init__(rule)
        self.rule = rule
        self.earlier = earlier
        self.types = {}
        self.refinement = None

    def param(self, name):
        return self.names[f"_{name}_"]

    def typed(self, expr, ty, depth=0):
        name = self.bind(expr, depth)
        self.types[name] = ty
        return name

    def record(self):
        view, order = self.param("obj"), self.param("order")
        buffer = self.typed(f"{view}.[[ViewedArrayBuffer]]", "ArrayBuffer")
        self.expect(f"If IsDetachedBuffer({buffer}) is *true*, then")
        length = self.bind("~detached~", 1)
        self.expect("Else,")
        self.expect(f"Let {length} be ArrayBufferByteLength({buffer}, {order}).", 1)
        self.expect("Return the DataView With Buffer Witness Record "
                    f"{{ [[Object]]: {view}, [[CachedBufferByteLength]]: {length} }}.")

    def bounds(self):
        record = self.param("viewRecord")
        view = self.typed(f"{record}.[[Object]]", "DataView")
        size = self.bind(f"{record}.[[CachedBufferByteLength]]")
        detached = f"IsDetachedBuffer({view}.[[ViewedArrayBuffer]])"
        if self.earlier:
            self.expect(f"Assert: {detached} is *true* if and only if {size} is ~detached~.")
            self.expect(f"If {size} is ~detached~, return *true*.")
        else:
            self.expect(f"If {detached} is *true*, then")
            self.expect(f"Assert: {size} is ~detached~.", 1)
            self.expect("Return *true*.", 1)
            self.expect(f"Assert: {size} is a non-negative integer.")
        start = self.bind(f"{view}.[[ByteOffset]]")
        self.expect(f"If {view}.[[ByteLength]] is ~auto~, then")
        end = self.bind(size, 1)
        self.expect("Else,")
        self.expect(f"Let {end} be {start} + {view}.[[ByteLength]].", 1)
        if not self.earlier:
            self.expect(f"NOTE: A 0-length DataView whose [[ByteOffset]] is {size} is not considered out-of-bounds.")
        a, join, b = self.match(rf"If {start} (>|≥) {size} (or|and) {end} (>|≥) {size}, return \*true\*\.")
        if self.earlier:
            self.expect("NOTE: 0-length DataViews are not considered out-of-bounds.")
        self.expect("Return *false*.")
        return view_emit.Bounds(a, join, b, self.earlier)

    def length(self):
        record = self.param("viewRecord")
        self.expect(f"Assert: IsViewOutOfBounds({record}) is *false*.")
        view = self.typed(f"{record}.[[Object]]", "DataView")
        self.expect(f"If {view}.[[ByteLength]] is not ~auto~, return {view}.[[ByteLength]].")
        self.expect(f"Assert: IsFixedLengthArrayBuffer({view}.[[ViewedArrayBuffer]]) is *false*.")
        offset = self.bind(f"{view}.[[ByteOffset]]")
        size = self.bind(f"{record}.[[CachedBufferByteLength]]")
        self.expect(f"Assert: {size} is not ~detached~.")
        self.expect(f"Return {size} - {offset}.")

    def brand(self, view):
        self.expect(f"Perform ? RequireInternalSlot({view}, [[DataView]]).")
        self.refinement = self.index, view
        self.expect(f"Assert: {view} has a [[ViewedArrayBuffer]] internal slot.")

    def guard(self, view, *, getter=False):
        record, order = self.match(rf"Let {NAME} be MakeDataViewWithBufferWitnessRecord\({view}, (~[a-z-]+~)\)\.")
        require(order in view_emit.ORDERS and record not in self.bound, "unexpected witness binding or read order")
        self.bound.add(record)
        self.types[record] = "ViewWitness"
        prefix = f"If IsViewOutOfBounds({record}) is *true*, "
        line = self.take()
        require(line.startswith(prefix), "expected a bounds check on the witness")
        actions = {"throw a *TypeError* exception.": "TypeError", "throw a *RangeError* exception.": "RangeError"}
        if getter:
            actions["return *+0*<sub>𝔽</sub>."] = "Zero"
        action = line.removeprefix(prefix)
        require(action in actions, f"unrecognized out-of-bounds action {action}")
        error = actions[action]
        return record, view_emit.Guard(order, error)

    def getter(self):
        view = self.typed("the *this* value", "Value")
        self.brand(view)
        if self.rule.clause == VIEW_BUFFER:
            buffer = self.bind(f"{view}.[[ViewedArrayBuffer]]")
            self.expect(f"Return {buffer}.")
            return None
        witness, guard = self.guard(view, getter=True)
        if self.rule.clause == VIEW_SIZE:
            value = self.bind(f"GetViewByteLength({witness})")
        else:
            require(self.rule.clause == VIEW_OFFSET, "unknown DataView getter")
            value = self.bind(f"{view}.[[ByteOffset]]")
        self.expect(f"Return 𝔽({value}).")
        return guard


def read(rule, earlier=False):
    reader = ViewReader(rule, earlier)
    method = {VIEW_RECORD: reader.record, VIEW_OUT: reader.bounds, VIEW_LENGTH: reader.length}
    reader.plan = method.get(rule.clause, reader.getter)()
    reader.finish()
    return reader


def operation(rule):
    return view_emit.definition(rule.clause, read(rule).plan)
