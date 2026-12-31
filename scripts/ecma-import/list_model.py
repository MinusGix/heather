"""Bind the inputs, length snapshot and each access of CreateListFromArrayLike.

The unrestricted tag changed from ~all~ to ~any~ in the draft.
The tag in the signature fixes the vocabulary of the two tests. A change
of default or of the checked mode is an observable part of the plan.
"""
from dataclasses import dataclass
import re

from source import LIST_FROM_ARRAY, LIST_HEADER, clauses
from structured import require
from write_model import ERROR, WriteReader


@dataclass(frozen=True)
class Plan:
    default_keys: bool
    object_error: str
    check_keys: bool
    item_error: str


def headers(text, base):
    """Recognize the two spellings only at this argument of this heading."""
    part = clauses(text, [LIST_FROM_ARRAY])[LIST_FROM_ARRAY]
    heading = re.search(r"<h1>(.*?)</h1>", part, re.DOTALL)
    if heading and "~any~" in heading[1]:
        return base | {LIST_FROM_ARRAY: LIST_HEADER.replace("~all~", "~any~")}
    return base


def read(rule):
    require(rule.clause == LIST_FROM_ARRAY, "expected CreateListFromArrayLike")
    r = WriteReader(rule)
    source, domain = r.names["_obj_"], r.names["_validElementTypes_"]
    any_value = "any" if "~any~" in rule.header else "all"
    tag = rf"~({any_value}|property-key)~"
    start = f"If {domain} is not present, set {domain} to "
    default, = r.match(re.escape(start) + tag + r"\.")
    obj = r.guard(source)
    length = r.typed(f"? LengthOfArrayLike({source})", "Index")
    items = r.typed("a new empty List", "List<Value>")
    counter = r.typed("0", "Index")
    # The trip count is exactly the initial length. Each iteration has
    # one access followed by an unconditional unit increment on success.
    r.expect(f"Repeat, while {counter} &lt; {length},")
    key = r.typed(f"! ToString(𝔽({counter}))", "String", 1)
    value = r.typed(f"? Get({source}, {key})", "Value", 1)
    test = re.escape(f"If {domain} is ") + tag + re.escape(f" and {value} is not a property key, ")
    mode, item = r.match(test + ERROR, 1)
    r.expect(f"Append {value} to {items}.", 1)
    r.expect(f"Set {counter} to {counter} + 1.", 1)
    r.expect(f"Return {items}.")
    r.finish()
    r.plan = Plan(default == "property-key", obj, mode == "property-key", item)
    return r
