"""Read the fresh-property assertion, naming policy and complete descriptor."""
from dataclasses import dataclass
import re

from source import FUNCTION_LABELS, SET_LENGTH
from structured import require
from write_model import BIT, WriteReader


# One literal code unit on either side of a defined Symbol description.
DELIMITER = r'\*"([\[\]{}()])"\*'
FLAGS = (r"\[\[Writable\]\]: " + BIT + r", \[\[Enumerable\]\]: " + BIT
         + r", \[\[Configurable\]\]: " + BIT)
OPTIONAL = ('[id="step-setfunctionname-maybe-prefix-initialname", normative-optional, legacy] '
            'Set {} to an implementation-defined choice of either {} or {}.')


@dataclass(frozen=True)
class Descriptor:
    writable: str
    enumerable: str
    configurable: str


@dataclass(frozen=True)
class Naming:
    left: int
    right: int
    draft: bool
    descriptor: Descriptor


class Reader(WriteReader):
    def fresh(self, obj, key):
        self.expect(f'Assert: {obj} is an extensible object that does not have a *"{key}"* own property.')
        self.after[self.index] = {obj: "Function"}

    def install(self, obj, key, value):
        start = f'Perform ! DefinePropertyOrThrow({obj}, *"{key}"*, PropertyDescriptor {{ [[Value]]: {value}, '
        bits = self.match(re.escape(start) + FLAGS + r" \}\)\.")
        self.expect("Return ~unused~.")
        return Descriptor(*bits)

    def spelling(self, name, earlier):
        self.expect(f"If {name} is a Symbol, then")
        field = f"{name}'s [[Description]] value" if earlier else f"{name}.[[Description]]"
        desc = self.typed(field, "String|Undefined", 1)
        self.expect(f"If {desc} is *undefined*, set {name} to the empty String.", 1)
        start = re.escape(f"Else, set {name} to the string-concatenation of ")
        middle = re.escape(f", {desc}, and ")
        left, right = self.match(start + DELIMITER + middle + DELIMITER + r"\.", 1)
        self.expect(f"Else if {name} is a Private Name, then")
        self.expect(f"Set {name} to {name}.[[Description]].", 1)
        # The only remaining arm of the parameter union was already a String.
        self.after[self.index] = {name: "String"}
        return ord(left), ord(right)

    def release(self, obj, name, guard, concat, earlier):
        slot = f"If {obj} has an [[InitialName]] internal slot, then"
        self.expect(slot)
        self.expect(f"Set {obj}.[[InitialName]] to {name}.", 1)
        self.expect(guard)
        self.expect(f"Set {name} to {concat}.", 1)
        self.expect(slot, 1)
        if not earlier:
            self.expect("NOTE: The choice in the following step is made independently each time "
                        "this Abstract Operation is invoked.", 2)
        self.expect(f"Optionally, set {obj}.[[InitialName]] to {name}.", 2)

    def revised(self, obj, name, guard, concat):
        initial = self.typed(name, "String")
        self.expect(guard)
        full = self.typed(concat, "String", 1)
        self.expect(f"Set {initial} to {full}.", 1)
        self.expect(OPTIONAL.format(initial, name, full), 1)
        self.expect(f"Set {name} to {full}.", 1)
        self.expect(f"If {obj} has an [[InitialName]] internal slot, set {obj}.[[InitialName]] to {initial}.")

    def naming(self, obj, name, prefix, earlier, candidate):
        self.fresh(obj, "name")
        left, right = self.spelling(name, earlier)
        guard = f"If {prefix} is present, then"
        concat = f"the string-concatenation of {prefix}, the code unit 0x0020 (SPACE), and {name}"
        draft = candidate and not earlier and self.ahead().startswith("1. Let ")
        if draft:
            self.revised(obj, name, guard, concat)
        else:
            self.release(obj, name, guard, concat, earlier)
        return Naming(left, right, draft, self.install(obj, "name", name))


def read(rule, *, earlier=False, candidate=False):
    require(rule.clause in FUNCTION_LABELS, "unknown function property")
    r = Reader(rule)
    obj = r.names["_F_"]
    if rule.clause == SET_LENGTH:
        r.fresh(obj, "length")
        r.plan = r.install(obj, "length", f"𝔽({r.names['_length_']})")
    else:
        r.plan = r.naming(obj, r.names["_name_"], r.names["_prefix_"], earlier, candidate)
    r.finish()
    return r
