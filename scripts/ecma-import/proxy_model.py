"""Lower the proxy ownKeys protocol, including both private removal loops.

The two result lists do not escape. A membership check followed
immediately by deletion of that same key can be fused into one pick.
"""
from dataclasses import dataclass
import re

from batch_model import KeyReader
from source import PROXY_KEYS
from structured import require
from write_model import BIT, ERROR


@dataclass(frozen=True)
class Plan:
    trap: str
    duplicate: str
    configurable: str
    early: str
    missing_fixed: str
    done: str
    missing_other: str
    leftover: str


class Reader(KeyReader):
    def partition(self, target, keys, fixed, other):
        key = self.each(keys, "Key")
        desc = self.method(target, "[[GetOwnProperty]]", (key,), 1, bind=True)
        test = f"If {desc} is not *undefined* and {desc}.[[Configurable]] is "
        bit, = self.match(re.escape(test) + BIT + ", then", 1)
        self.expect(f"Append {key} to {fixed}.", 2)
        self.expect("Else,", 1)
        self.expect(f"Append {key} to {other}.", 2)
        self.bound.difference_update((key, desc))
        return bit

    def consume(self, required, rest):
        key = self.each(required, "Key")
        failure, = self.match(re.escape(f"If {rest} does not contain {key}, ") + ERROR, 1)
        self.expect(f"Remove {key} from {rest}.", 1)
        self.bound.remove(key)
        return failure

    def trap(self, proxy):
        self.expect(f"Perform ? ValidateNonRevokedProxy({proxy}).")
        target = self.bind(f"{proxy}.[[ProxyTarget]]")
        handler = self.bind(f"{proxy}.[[ProxyHandler]]")
        self.expect(f"Assert: {handler} is an Object.")
        name = re.search(r'\*"([a-zA-Z]+)"\*', self.ahead())
        require(name, "expected a proxy handler method name")
        trap = self.bind(f"? GetMethod({handler}, {name[0]})")
        self.expect(f"If {trap} is *undefined*, then")
        return target, handler, name[1], trap

    def keys(self, proxy):
        target, handler, name, trap = self.trap(proxy)
        self.method(target, "[[OwnPropertyKeys]]", (), 1)
        array = self.bind(f"? Call({trap}, {handler}, « {target} »)")
        offered = self.bind(f"? CreateListFromArrayLike({array}, ~property-key~)")
        duplicate, = self.match(re.escape(f"If {offered} contains any duplicate entries, ") + ERROR)
        extensible = self.bind(f"? IsExtensible({target})")
        keys = self.own_keys(target)
        self.expect(f"Assert: {keys} is a List of property keys.")
        self.expect(f"Assert: {keys} contains no duplicate entries.")
        other = self.bind("a new empty List")
        fixed = self.bind("a new empty List")
        bit = self.partition(target, keys, fixed, other)
        test = re.escape(f"If {extensible} is ")
        early, = self.match(test + BIT + re.escape(f" and {fixed} is empty, then"))
        self.expect(f"Return {offered}.", 1)
        rest = self.bind(f"a List whose elements are the elements of {offered}")
        missing_fixed = self.consume(fixed, rest)
        done, = self.match(test + BIT + re.escape(f", return {offered}."))
        missing_other = self.consume(other, rest)
        leftover, = self.match(re.escape(f"If {rest} is not empty, ") + ERROR)
        self.expect(f"Return {offered}.")
        return Plan(name, duplicate, bit, early, missing_fixed, done, missing_other, leftover)


def read(rule):
    require(rule.clause == PROXY_KEYS and rule.receiver, "expected proxy [[OwnPropertyKeys]]")
    reader = Reader(rule)
    plan = reader.keys(rule.receiver)
    reader.finish()
    return plan
