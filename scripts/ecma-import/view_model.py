"""Lower the DataView clauses with a shared, checked slot refinement."""
import re

import element_table
from references import Reader
from source import VIEW_METHODS, VIEW_VALUES, VIEW_WRITE
from source import PARAMETER, VIEW_BUFFER, VIEW_LENGTH, VIEW_OFFSET, VIEW_OUT, VIEW_RECORD, VIEW_SIZE
from structured import require
import view_emit

NAME = "(" + PARAMETER.pattern + ")"


class ViewReader(Reader):
    kind = "DataView"
    length_slot = "ByteLength"
    record_parameter = "viewRecord"

    def __init__(self, rule, earlier):
        super().__init__(rule)
        self.rule = rule
        self.earlier = earlier
        self.types = {}
        self.refinement = self.converted = None
        self.arm_types = {}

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
        self.expect(f"Return the {self.kind} With Buffer Witness Record "
                    f"{{ [[Object]]: {view}, [[CachedBufferByteLength]]: {length} }}.")

    def explicit_end(self, view, start, end):
        self.expect(f"Let {end} be {start} + {view}.[[ByteLength]].", 1)

    def bounds(self):
        record = self.param(self.record_parameter)
        view = self.typed(f"{record}.[[Object]]", self.kind)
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
        self.expect(f"If {view}.[[{self.length_slot}]] is ~auto~, then")
        end = self.bind(size, 1)
        self.expect("Else,")
        self.explicit_end(view, start, end)
        if not self.earlier:
            self.expect(f"NOTE: A 0-length {self.kind} whose [[ByteOffset]] is {size} is not considered out-of-bounds.")
        a, join, b = self.match(rf"If {start} (>|≥) {size} (or|and) {end} (>|≥) {size}, return \*true\*\.")
        if self.earlier:
            self.expect(f"NOTE: 0-length {self.kind}s are not considered out-of-bounds.")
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

    def slot(self, obj, slot, ty):
        self.expect(f"Perform ? RequireInternalSlot({obj}, [[{slot}]]).")
        self.refinement = self.index, obj, slot, ty

    def brand(self, view):
        self.slot(view, "DataView", self.kind)
        self.expect(f"Assert: {view} has a [[ViewedArrayBuffer]] internal slot.")

    def guard(self, view, *, getter=False, access=False):
        record, order = self.match(rf"Let {NAME} be MakeDataViewWithBufferWitnessRecord\({view}, (~[a-z-]+~)\)\.")
        require(order in view_emit.ORDERS and record not in self.bound, "unexpected witness binding or read order")
        self.bound.add(record)
        self.types[record] = "ViewWitness"
        if access:
            self.expect(f"NOTE: Bounds checking is not a synchronizing operation when {view}'s backing buffer "
                        "is a growable SharedArrayBuffer.")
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

    def access(self):
        write = self.rule.clause == VIEW_WRITE
        view, request = self.param("view"), self.param("requestIndex")
        endian, element = self.param("isLittleEndian"), self.param("type")
        self.brand(view)
        index = self.typed(f"? ToIndex({request})", "Index")
        if write:
            value = self.param("value")
            number, = self.match(rf"If IsBigIntElementType\({element}\) is \*true\*, let {NAME} be "
                                 rf"\? ToBigInt\({value}\)\.")
            require(number not in self.bound, f"repeated binding of {number}")
            self.bound.add(number)
            self.types[number] = "Number|BigInt"
            other = "Otherwise" if self.earlier else "Else"
            self.expect(f"{other}, let {number} be ? ToNumber({value}).")
        self.expect(f"Set {endian} to ToBoolean({endian}).")
        self.converted = self.index, endian
        start = self.typed(f"{view}.[[ByteOffset]]", "Index")
        witness, guard = self.guard(view, access=True)
        length = self.typed(f"GetViewByteLength({witness})", "Index")
        size = self.typed(f"the Element Size value specified in {element_table.XREF} for Element Type {element}", "Index")
        op, error = self.match(rf"If {index} \+ {size} (>|≥) {length}, throw a \*(TypeError|RangeError)\* exception\.")
        address = self.typed(f"{index} + {start}", "Index")
        args = f"{view}.[[ViewedArrayBuffer]], {address}, {element}, "
        method = "Perform SetValueInBuffer" if write else "Return GetValueFromBuffer"
        if write:
            args += f"{number}, "
        flag, order = self.match(re.escape(f"{method}({args}") +
                                 rf"\*(true|false)\*, (~[a-z-]+~), {endian}\)\.")
        require(order in view_emit.ORDERS, "expected non-initializing access")
        unused = False
        if write:
            result, = self.match(r"Return (\*undefined\*|~unused~)\.")
            unused = result == "~unused~"
            require(unused == ("~unused~" in self.rule.header), "setter result does not match its signature")
        return view_emit.Access(guard, op, error, flag, order, unused)

    def method(self):
        view = self.typed("the *this* value", "Value")
        index = self.param("byteOffset")
        write = "_value_" in self.names
        operation = "SetViewValue" if write else "GetViewValue"
        tail = f", {self.param('value')}" if write else ""
        missing = "Undefined"
        if self.index < len(self.lines) and self.lines[self.index].startswith("1. If "):
            require("_littleEndian_" in self.names, "unexpected default for one-byte method")
            little = self.param("littleEndian")
            default, = self.match(rf"If {little} is not present, set {little} to \*(true|false)\*\.")
            missing = f"Boolean({default})"
        action, flag, tag = self.match(
            rf"(Return|Perform) \? {operation}\({view}, {index}, ({PARAMETER.pattern}|\*true\*|\*false\*), "
            rf"~([a-z0-9]+)~{tail}\)\.")
        require(tag in {r.tag for r in self.rule.elements}, "unknown array element type")
        if "_littleEndian_" in self.names:
            require(flag == self.param("littleEndian"), "missing byte order parameter")
            endian = missing
        else:
            require(flag in ("*true*", "*false*"), "unbound byte order argument")
            endian = f"Boolean({flag[1:-1]})"
        if action == "Perform":
            require(write, "read result discarded")
            self.expect("Return *undefined*.")
        return view_emit.Method(write, tag, "_littleEndian_" in self.names, endian, action == "Perform")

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
    if rule.clause in VIEW_VALUES:
        reader.plan = reader.access()
    elif rule.clause in VIEW_METHODS:
        reader.plan = reader.method()
    else:
        reader.plan = method.get(rule.clause, reader.getter)()
    reader.finish()
    return reader


def operation(rule):
    return view_emit.definition(rule.clause, read(rule).plan)
