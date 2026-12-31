"""Collect the three ordered property traversals and the receiver of the internal method."""
from dataclasses import dataclass
import re

import key_schema
from references import Reader
from source import LIST_KEYS, SORT_KEYS, PARAMETER
from structured import require


@dataclass(frozen=True)
class Order:
    segments: tuple[str, ...]
    bounds: key_schema.Bounds


def step(reader, obj, out):
    local, guard, order = reader.match(
        rf"For each own property key ({PARAMETER.pattern}) of {re.escape(obj)} such that (.*), "
        r"in ascending (numeric index order|chronological order of property creation), do")
    require(local not in reader.bound, "property key shadows an outer binding")
    choices = {
        f"{local} is an array index": ("index", "numeric index order"),
        f"{local} is a String and {local} is not an array index": ("name", "chronological order of property creation"),
        f"{local} is a Symbol": ("symbol", "chronological order of property creation"),
    }
    require(guard in choices, f"unexpected own property filter {guard!r}")
    group, expected = choices[guard]
    require(order == expected, f"unexpected order for {group}")
    reader.expect(f"Append {local} to {out}.", 1)
    return group


def read(rule):
    reader = Reader(rule)
    require(rule.indices is not None, "missing property key definitions")
    if rule.clause == LIST_KEYS:
        require(not rule.parameters and rule.receiver, "expected a receiver and no arguments")
        reader.expect(f"Return OrdinaryOwnPropertyKeys({rule.receiver}).")
        segments = ()
    else:
        require(rule.clause == SORT_KEYS, "expected ordinary own keys")
        obj = reader.names["_O_"]
        out = reader.bind("a new empty List")
        segments = tuple(step(reader, obj, out) for _ in range(3))
        require(len(set(segments)) == 3, "expected each group of keys exactly once")
        reader.expect(f"Return {out}.")
    reader.finish()
    return Order(segments, rule.indices)
