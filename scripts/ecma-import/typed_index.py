"""Follow the numeric index, its unordered witness and the reaching definition of the value."""
from dataclasses import dataclass
import re

from source import TYPED_GET, TYPED_SET, VALID_INDEX
from structured import require
from typed_views import TypedReader
from view_emit import ORDERS
from view_model import NAME


@dataclass(frozen=True)
class Bounds:
    order: str
    comparison: str


@dataclass(frozen=True)
class Element:
    typed: str
    order: str


class ElementReader(TypedReader):
    def valid(self, obj, index):
        self.expect(f"If IsDetachedBuffer({obj}.[[ViewedArrayBuffer]]) is *true*, return *false*.")
        self.expect(f"If {index} is not an integral Number, return *false*.")
        minus = "*-0*<sub>𝔽</sub>"
        self.expect(f"If {index} is {minus} or {index} &lt; {minus}, return *false*.")
        record, order = self.observe(self.kind, obj)
        self.expect(f"NOTE: Bounds checking is not a synchronizing operation when {obj}'s backing buffer "
                    "is a growable SharedArrayBuffer.")
        self.expect(f"If IsTypedArrayOutOfBounds({record}) is *true*, return *false*.")
        length = self.typed(f"TypedArrayLength({record})", "Index")
        op, = self.match(rf"If ℝ\({index}\) (≥|>) {length}, return \*false\*\.")
        self.expect("Return *true*.")
        return Bounds(order, "<" if op == "≥" else "<=")

    def access(self, obj, index, write):
        if write:
            value = self.param("value")
            number, = self.match(rf"If {obj}\.\[\[ContentType\]\] is ~bigint~, let {NAME} be "
                                 rf"\? ToBigInt\({value}\)\.")
            require(number not in self.bound, f"repeated binding of {number}")
            self.bound.add(number)
            other = "Otherwise" if self.earlier else "Else"
            self.expect(f"{other}, let {number} be ? ToNumber({value}).")
            self.types[number] = "Number|BigInt"
            self.expect(f"If IsValidIntegerIndex({obj}, {index}) is *true*, then")
        else:
            self.expect(f"If IsValidIntegerIndex({obj}, {index}) is *false*, return *undefined*.")
        depth = int(write)
        start = self.typed(f"{obj}.[[ByteOffset]]", "Index", depth)
        width = self.typed(f"TypedArrayElementSize({obj})", "Index", depth)
        address = self.typed(f"(ℝ({index}) × {width}) + {start}", "Index", depth)
        tag = self.typed(f"TypedArrayElementType({obj})", "ArrayElement", depth)
        method = "Perform SetValueInBuffer" if write else "Return GetValueFromBuffer"
        args = f"{obj}.[[ViewedArrayBuffer]], {address}, {tag}, "
        if write:
            args += f"{number}, "
        flag, order = self.match(re.escape(f"{method}({args}") + r"\*(true|false)\*, (~[a-z-]+~)\)\.", depth)
        require(order in ORDERS, "expected non-initializing element access")
        if write:
            self.expect("Return ~unused~.")
        return Element(flag, order)


def read(rule, earlier=False):
    reader = ElementReader(rule, earlier)
    obj, index = reader.param("O"), reader.param("index")
    if rule.clause == VALID_INDEX:
        reader.plan = reader.valid(obj, index)
    else:
        require(rule.clause in (TYPED_GET, TYPED_SET), "unknown element operation")
        reader.plan = reader.access(obj, index, rule.clause == TYPED_SET)
    reader.finish()
    return reader
