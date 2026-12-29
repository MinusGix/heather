"""Finite callback programs that can change either live collection."""
from dataclasses import dataclass

from collection_probes import EDITS, PAIRS, TAGS, Request, Witness, completion, observation, sequence, value
from probe_results import Probe, bit

NORMAL = ("ok", "undefined")


def literal(tag):
    if tag == "error":
        raise ValueError("the allocation identity is reserved")
    return value(tag)


def mutations(edits):
    for op in edits:
        if op.op not in EDITS or op.op == "Insert" or op.receiver:
            raise ValueError("setup and callback edits must be direct Map or Set mutations")
    return sequence(edits, Request.term)


@dataclass(frozen=True)
class Action:
    edits: tuple[Request, ...] = ()
    answer: tuple[str, str] = NORMAL

    def __post_init__(self):
        mutations(self.edits)
        completion(self.answer)
        literal(self.answer[1])

    def input(self):
        return [[r.input() for r in self.edits], self.answer]

    def term(self):
        return f"Reaction::mk({mutations(self.edits)}, {completion(self.answer)})"


@dataclass(frozen=True)
class Iteration:
    owner: str
    initial: tuple[Request, ...] = ()
    actions: tuple[Action, ...] = ()
    receiver: str = ""
    callback: str = "callback"
    this_arg: str | None = None

    def __post_init__(self):
        if self.owner not in ("Map", "Set"):
            raise ValueError("expected Map or Set")
        mutations(self.initial)
        for tag in (self.base(), self.callback, "undefined" if self.this_arg is None else self.this_arg):
            literal(tag)

    def base(self):
        return self.receiver or self.owner.lower()

    def input(self):
        request = [self.owner + "ForEach", self.base(), self.callback, self.this_arg]
        return [[op.input() for op in self.initial], request, [a.input() for a in self.actions], NORMAL]

    def budget(self):
        # A proposal only. Running out gives None and fails the equation.
        insert = "MapSet" if self.owner == "Map" else "SetAdd"
        groups = (self.initial, *(a.edits for a in self.actions))
        return 1 + sum(r.op == insert for group in groups for r in group)

    def term(self):
        arg = value("undefined" if self.this_arg is None else self.this_arg)
        return (f"visit({mutations(self.initial)}, {bit(self.owner == 'Set')}, {value(self.base())}, "
                f"{value(self.callback)}, {arg}, {sequence(self.actions, Action.term)}, {self.budget()})")


def returned(data):
    return f"Some({observation(data)})"


def cases():
    for owner in ("Map", "Set"):
        def put(k, v="object"):
            return Request("MapSet", k, v) if owner == "Map" else Request("SetAdd", k)

        def remove(k):
            return Request(owner + "Delete", k)

        clear = Request(owner + "Clear")
        a, b, c = put("-0"), put("NaN", "symbol"), put("s:x", "other")
        yield Iteration(owner)
        for obj in ("null", "undefined", "object", "true", "mapProxy", "setProxy",
                    "set" if owner == "Map" else "map"):
            yield Iteration(owner, (a,), receiver=obj)
        for cb in ("undefined", "NaN", "map", "object", "symbol", "revoked"):
            for rows in ((), (a,)):
                yield Iteration(owner, rows, callback=cb)
        # Strict callback receivers preserve primitives, including signed zero.
        for arg in sorted(TAGS.keys() - {"error"}):
            yield Iteration(owner, (a,), this_arg=arg)
        for x, y in PAIRS:
            yield Iteration(owner, (put(x, "s:x"), put(y, "1n")))
        # Callback throws preserve changes. Returning a value never ends the loop.
        for answer in (("ok", "false"), ("ok", "map"), ("err", "undefined"), ("err", "symbol")):
            yield Iteration(owner, (a, b), (Action((c,), answer),), this_arg="object")
        for edits in ((remove("NaN"),), (remove("0"),), (clear,), (clear, c),
                      (put("NaN", "true"),), (remove("NaN"), c, b),
                      (remove("0"), a), (clear, a, b), (c, remove("s:x"))):
            yield Iteration(owner, (a, b), (Action(edits),))
        # Changes made before entry can already have left holes.
        yield Iteration(owner, (a, b, remove("0"), c))
        yield Iteration(owner, (a, clear, b))
        # Mutating a different collection has no effect on the traversal.
        other = Request("MapSet", "map", "set") if owner == "Set" else Request("SetAdd", "map")
        yield Iteration(owner, (a, b), (Action((other,)),))
        # Finite prefixes of delete and reinsert, followed by a normal
        # no-op or a sentinel throw. Never run an unbounded JS loop.
        for n in (1, 2, 4, 8):
            again = (Action((remove("NaN"), b)),) * n
            yield Iteration(owner, (b,), again)
            yield Iteration(owner, (b,), (*again, Action((), ("err", "twin"))))


# The proposed cursor after each tick is checked by reducing one
# generated transition. Grouping ticks cannot admit a new result.
def certificate(case):
    if len(case.initial) + sum(len(a.edits) for a in case.actions) < 3:
        return ["    { Refl() }"]
    if case.callback != "callback" or case.receiver:
        return ["    { Refl() }"]
    lines = ["    {"]
    state = Witness()
    heap, ready = state.walk(lines, case.initial, "initial", "start")
    is_set = case.owner == "Set"
    rows = state.sets if is_set else state.maps
    obj = int(is_set)
    arg = value(case.this_arg or "undefined")
    budget = case.budget()
    lines.append(f"        let code: List<Reaction> := {sequence(case.actions, Action.term)};")
    parameters = f"{bit(is_set)}, {arg}, code"
    lines.append(f"        rw(launch({mutations(case.initial)}, {parameters}, {budget}, {heap}, {ready}));")
    count = 0
    for i in range(budget - 1):
        if i == len(rows):
            break
        cursor = f"Visit::Next({obj}, {i}, {heap})"
        if rows[i]:
            key, item = rows[i]
            args = f"[{value(key) if is_set else item}, {value(key)}, Object({obj})]"
            action = case.actions[count] if count < len(case.actions) else Action()
            if action.answer[0] == "err":
                break
            edits = "".join(state.suggest(e) for e in action.edits)
            lines.append(f"        let h{i} := lift(mark({arg}, {args})).run({heap}).snd{edits};")
            heap = f"h{i}"
            count += 1
        after = f"Visit::Next({obj}, {i + 1}, {heap})"
        lines.append(f"        rw(checkpoint({parameters}, {budget - i - 1}, {cursor}, {after}, Refl()));")
    return lines + ["        Refl() }"]


VISITS = Probe("iterations", "iteration", "visit_steps", "CollectionProbe", certificate=certificate)
