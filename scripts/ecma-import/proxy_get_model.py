"""Check the descriptor trap and its two independent extensibility queries."""
from dataclasses import dataclass
import re

import proxy_model
from source import PROXY_GET
from structured import require
from write_model import ERROR


@dataclass(frozen=True)
class Plan:
    trap: str
    bad_result: str
    hidden_fixed: str
    hidden_closed: str
    incompatible: str
    invented_fixed: str
    frozen: str


class Reader(proxy_model.Reader):
    def reject(self, test, depth=0):
        error, = self.match(re.escape(f"If {test}, ") + ERROR, depth)
        return error

    def missing(self, result, target, current):
        self.expect(f"If {result} is *undefined*, then")
        self.expect(f"If {current} is *undefined*, return *undefined*.", 1)
        fixed = self.reject(f"{current}.[[Configurable]] is *false*", 1)
        open_ = self.bind(f"? IsExtensible({target})", 1)
        closed = self.reject(f"{open_} is *false*", 1)
        self.expect("Return *undefined*.", 1)
        # This branch always returns or throws. Its binding is out of
        # scope at the second query, which can use the same spelling.
        self.bound.remove(open_)
        return fixed, closed

    def present(self, result, target, current):
        open_ = self.bind(f"? IsExtensible({target})")
        desc = self.bind(f"? ToPropertyDescriptor({result})")
        self.expect(f"Perform CompletePropertyDescriptor({desc}).")
        valid = self.bind(f"IsCompatiblePropertyDescriptor({open_}, {desc}, {current})")
        incompatible = self.reject(f"{valid} is *false*")
        self.expect(f"If {desc}.[[Configurable]] is *false*, then")
        self.expect(f"If {current} is *undefined* or {current}.[[Configurable]] is *true*, then", 1)
        invented, = self.match(ERROR.replace("throw", "Throw"), 2)
        self.expect(f"If {desc} has a [[Writable]] field and {desc}.[[Writable]] is *false*, then", 1)
        self.expect(f"Assert: {current} has a [[Writable]] field.", 2)
        frozen = self.reject(f"{current}.[[Writable]] is *true*", 2)
        self.expect(f"Return {desc}.")
        return incompatible, invented, frozen

    def lookup(self, proxy, key):
        target, handler, name, trap = self.trap(proxy)
        self.method(target, "[[GetOwnProperty]]", (key,), 1)
        result = self.bind(f"? Call({trap}, {handler}, « {target}, {key} »)")
        bad = self.reject(f"{result} is not an Object and {result} is not *undefined*")
        current = self.method(target, "[[GetOwnProperty]]", (key,), 0, bind=True)
        fixed, closed = self.missing(result, target, current)
        incompatible, invented, frozen = self.present(result, target, current)
        return Plan(name, bad, fixed, closed, incompatible, invented, frozen)


def read(rule):
    require(rule.clause == PROXY_GET and rule.receiver, "expected proxy [[GetOwnProperty]]")
    reader = Reader(rule)
    plan = reader.lookup(rule.receiver, reader.names["_P_"])
    reader.finish()
    return plan
