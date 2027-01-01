"""Legal descriptor objects for a target and an ordinary Proxy trap."""
from dataclasses import astuple, dataclass
from itertools import product

from probe_results import bit


METHODS = {"undef": None, "first": 5, "second": 6}
ATOMS = {"undef": "Undefined", "nil": "Null", "pos": "Number(JSNumber::zero(false))",
         "neg": "Number(JSNumber::zero(true))", "nan": "Number(JSNumber::nan)",
         "a": "Object(7)", "b": "Object(8)", "s": "Symbol(1)", "t": "Symbol(2)",
         "first": "Object(5)", "second": "Object(6)"}
KEYS = {"symbol": "SymbolKey(1)", "word": 'StringKey(JSString::ascii("x"))'}
MODES = ("Dead", "AbsentTrap", "NullTrap", "NonCallable", "PrimitiveResult", "Hide")


def some(x):
    return f"Some({x})"


def optional(x, show):
    return "None" if x is None else some(show(x))


def value(x):
    if type(x) is bool:
        return f"Boolean({bit(x)})"
    if not isinstance(x, str) or x not in ATOMS:
        raise ValueError("unrecognized property value")
    return ATOMS[x]


def method(x):
    if not isinstance(x, str) or x not in METHODS:
        raise ValueError("expected a callable or undefined")
    return optional(METHODS[x], str)


def default(x, fallback):
    return fallback if x is None else x


@dataclass(frozen=True)
class Fields:
    # None means omitted, including for a method. "undef" means present.
    val: str | bool | None = None
    writable: bool | None = None
    get: str | None = None
    set: str | None = None
    enumerable: bool | None = None
    configurable: bool | None = None

    def __post_init__(self):
        if self.val is not None:
            value(self.val)
        for x in (self.writable, self.enumerable, self.configurable):
            if x is not None:
                bit(x)
        for x in (self.get, self.set):
            if x is not None:
                method(x)
                if self.val is not None or self.writable is not None:
                    raise ValueError("mixed descriptor kinds")

    def complete(self):
        e, c = default(self.enumerable, False), default(self.configurable, False)
        if self.get is not None or self.set is not None:
            return accessor(default(self.get, "undef"), default(self.set, "undef"), e, c)
        return data(default(self.val, "undef"), default(self.writable, False), e, c)

    def cell(self):
        if self != self.complete():
            raise ValueError("target must be complete")
        flags = f"{bit(self.enumerable)}, {bit(self.configurable)}"
        if self.get is not None:
            return f"AccessorProperty({method(self.get)}, {method(self.set)}, {flags})"
        return f"DataProperty({value(self.val)}, {bit(self.writable)}, {flags})"

    def term(self):
        if self.val is not None:
            fields = f"ValueField({value(self.val)}, {optional(self.writable, bit)})"
        elif self.writable is not None:
            fields = f"WritableField({bit(self.writable)})"
        elif self.get is not None:
            fields = f"GetterField({method(self.get)}, {optional(self.set, method)})"
        elif self.set is not None:
            fields = f"SetterField({method(self.set)})"
        else:
            fields = "GenericFields"
        return (f"PropertyDescriptor::mk({fields}, {optional(self.enumerable, bit)}, "
                f"{optional(self.configurable, bit)})")

    def legal(self):
        # Only an explicitly present function needs evidence of callability.
        proofs = ["Refl()" if m in ("first", "second") else "()" for m in (self.get, self.set)]
        return f"⟨{proofs[0]}, {proofs[1]}⟩"


def data(x, w=False, e=False, c=False):
    return Fields(x, w, None, None, e, c)


def accessor(g, p, e=False, c=False):
    return Fields(None, None, g, p, e, c)


@dataclass(frozen=True)
class Case:
    key: str
    open: bool
    old: Fields | None
    action: Fields | str

    def __post_init__(self):
        if self.key not in KEYS:
            raise ValueError("unexpected property key")
        bit(self.open)
        if self.old is not None:
            self.old.cell()
        if not isinstance(self.action, Fields) and self.action not in MODES:
            raise ValueError("unexpected trap mode")

    def input(self):
        old = None if self.old is None else astuple(self.old)
        action = astuple(self.action) if isinstance(self.action, Fields) else self.action
        return [self.key, self.open, old, action]

    def script(self):
        action = f"Report({self.action.term()})" if isinstance(self.action, Fields) else self.action
        return f"Script::mk({KEYS[self.key]}, {bit(self.open)}, {optional(self.old, Fields.cell)}, {action})"

    def term(self):
        return f"observe(b, {self.script()})"

    def __str__(self):
        return str(self.input())


def cases():
    # Exercise every flag combination in both descriptor kinds. Interleave
    # the two key kinds without doubling the matrix. The identity cases
    # below always use the symbol key so that it can itself be the value.
    bits = (False, True)
    cells = [data("a", *flags) for flags in product(bits, repeat=3)]
    cells.extend(accessor("first", "second", *flags) for flags in product(bits, repeat=2))
    rows = []
    for i, old in enumerate([None, *cells]):
        for j, action in enumerate(["Hide", *cells, data("b", True), accessor("second", "first")]):
            for opened in bits:
                rows.append(Case(("word", "symbol")[(i + j + int(opened)) % 2], opened, old, action))

    partial = (Fields(), Fields(configurable=True), Fields(enumerable=True),
               Fields(val="undef"), Fields(val="a"), Fields(writable=False), Fields(writable=True),
               Fields(get="undef"), Fields(set="undef"), Fields(get="first"), Fields(set="second"),
               Fields(get="first", configurable=True), Fields(set="second", configurable=True))
    for old, action in product((None, data("undef"), data("a", True), accessor("undef", "undef"),
                                accessor("first", "undef"), accessor("undef", "second")), partial):
        rows.append(Case("word", True, old, action))

    for group in (("nan", "pos", "neg"), ("s", "t"), ("a", "b"), ("undef", "nil", False)):
        for x, y in product(group, repeat=2):
            rows.append(Case("symbol", False, data(x), data(y)))
    for pair in product(METHODS, repeat=2):
        for g, p in (("first", "second"), ("undef", "undef")):
            rows.append(Case("symbol", True, accessor(g, p, True), accessor(*pair, e=True)))

    for action, key, old in product(MODES[:-1], KEYS, (None, data(True), accessor("first", "undef", True))):
        rows.append(Case(key, False, old, action))
    return list(dict.fromkeys(rows))
