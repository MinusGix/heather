"""Propose outcomes of writes, reads and deletions in nested local scopes."""
from dataclasses import dataclass
from itertools import product

from probe_results import Probe, bit


OPS = {"read": "Load", "typeof": "TypeOf", "delete": "Delete", "=": "Set",
       "&&=": "Logical(AndAlso)", "||=": "Logical(OrElse)", "??=": "Logical(Coalesce)"}
VALUES = {"void": "Undefined", "nil": "Null", "self": "Object(0)", "outer": "Symbol(0)",
          "new": "Symbol(1)", "changed": "Symbol(2)"}
TYPES = {"undefined", "object", "function", "boolean", "symbol"}
ERRORS = {"ReferenceError", "TypeError", "RangeError"}


@dataclass(frozen=True)
class Case:
    scene: str
    old: object
    op: str
    strict: bool
    change: str
    fails: bool

    def input(self):
        return [self.scene, self.old, self.op, self.strict, self.change, self.fails]

    def term(self):
        old = value("nil" if self.old is None else self.old)
        return f"observe(h, {self.scene}, {old}, {OPS[self.op]}, {bit(self.strict)}, {self.change}, {bit(self.fails)})"

    def __str__(self):
        return (f"{self.scene} {self.old} {self.op} {'strict' if self.strict else 'sloppy'} "
                f"{self.change} {'throw' if self.fails else 'return'}")


def cases():
    for scene in ("LetName", "ConstName", "SelfName", "BeforeLet", "BeforeConst", "EvalName"):
        starts = ["void"] if scene in ("SelfName", "BeforeLet", "BeforeConst") else ["void", None, False, True]
        changes = ["Keep", "Drop", "DropAndWrite"] if scene == "EvalName" else ["Keep"]
        for old in starts:
            for op, strict in product(("read", "typeof"), (False, True)):
                yield Case(scene, old, op, strict, "Keep", False)
            # Strict identifier deletion is an early error.
            yield Case(scene, old, "delete", False, "Keep", False)
            for op, strict, change, fails in product(("=", "&&=", "||=", "??="), (False, True), changes, (False, True)):
                yield Case(scene, old, op, strict, change, fails)


def value(raw):
    if type(raw) is bool:
        return f"Boolean({bit(raw)})"
    if isinstance(raw, str) and raw in VALUES:
        return VALUES[raw]
    if (isinstance(raw, list) and len(raw) == 2 and raw[0] == "typeof"
            and isinstance(raw[1], str) and raw[1] in TYPES):
        return "TypeName::" + raw[1]
    raise ValueError(f"unexpected local value {raw!r}")


def fields(raw):
    if not isinstance(raw, list) or len(raw) != 6:
        raise ValueError("expected two reads, an expression and the RHS and deletion observations")
    actual, read, parent, calls, deleted, cleanup = raw
    if type(calls) is not int or calls < 0:
        raise ValueError("expected a natural RHS count")
    errors = []

    def result(pair, *, deletion=False):
        if not isinstance(pair, list) or len(pair) != 2:
            raise ValueError("expected a return or exception")
        kind, item = pair
        if kind == "ok":
            return f"Ok({bit(item) if deletion else value(item)})"
        if kind != "throw" or not isinstance(item, str) or item not in ERRORS:
            raise ValueError(f"unexpected exception {pair!r}")
        errors.append(item)
        return f"Err(Object({len(errors)}))"

    fields = [result(actual), result(read), result(parent), str(calls),
              "None" if deleted is None else f"Some({bit(deleted)})",
              "None" if cleanup is None else f"Some({result(cleanup, deletion=True)})",
              "[" + ", ".join(errors) + "]"]
    return fields


def observation(raw):
    return "Observation::mk(" + ", ".join(fields(raw)) + ")"


def proposal(case):
    # Independent candidate, including observations no shell proposed.
    # Each result still requires reduction of LocalProbe::observe.
    scene, op = case.scene, case.op
    tdz = scene in ("BeforeLet", "BeforeConst")
    local = "self" if scene == "SelfName" else "nil" if case.old is None else case.old
    parent = "outer"
    calls, deleted, live = 0, None, True
    truth = local is True or local == "self"
    nullish = local in ("void", "nil")
    skip = (op == "&&=" and not truth) or (op == "||=" and truth) or (op == "??=" and not nullish)
    if op == "delete":
        live = scene != "EvalName"
        answer = ["ok", not live]
    elif tdz and op != "=":
        answer = ["throw", "ReferenceError"]
    elif op == "typeof":
        tag = {"void": "undefined", "nil": "object", "self": "function"}.get(local, "boolean")
        answer = ["ok", ["typeof", tag]]
    elif op == "read" or skip:
        answer = ["ok", local]
    else:
        calls = 1
        if case.change != "Keep":
            deleted, live = True, False
            if case.change == "DropAndWrite":
                parent = "changed"
        if case.fails:
            answer = ["throw", "RangeError"]
        elif tdz or (not live and case.strict):
            answer = ["throw", "ReferenceError"]
        elif scene == "ConstName" or (scene == "SelfName" and case.strict):
            answer = ["throw", "TypeError"]
        else:
            answer = ["ok", "new"]
            if scene != "SelfName":
                local, live = "new", True
    visible = ["throw", "ReferenceError"] if tdz else ["ok", local if live else parent]
    cleanup = ["ok", live] if scene == "EvalName" else None
    return [answer, visible, ["ok", parent], calls, deleted, cleanup]


def prediction(case):
    return observation(proposal(case))


def certificate(case):
    # Propose the two intermediate stores, including the sequence of writes
    # to the functional maps. We check the run, the reads and cleanup.
    row = proposal(case)
    answer, visible, parent, calls, deleted, _, errors = fields(row)
    old = value("nil" if case.old is None else case.old)
    ev = case.scene == "EvalName"
    local, outer = "s.local", "s.outer"
    removed = row[4] or (ev and case.op == "delete")
    if removed:
        local += ".replace_entry(name, None)"
        if case.change == "DropAndWrite":
            outer += ".replace_entry(name, Some(LocalBinding::mk(Mutable(false), Some(Symbol(2)))))"
    if row[0] == ["ok", "new"] and case.scene != "SelfName":
        if removed:
            local += ".replace_entry(name, Some(LocalBinding::mk(Mutable(true), None)))"
        local += f".replace_entry(name, Some(LocalBinding::mk(Mutable({bit(ev)}), Some(Symbol(1)))))"
    thrown = "[" + row[0][1] + "]" if row[0][0] == "throw" else "[]"
    later = "t" if errors == thrown else f"t with {{ errors = {errors} }}"
    # Deletion may be followed by a different write in the outer scope.
    # Share a proof of that sequence, before reusing the original target.
    steps = []
    step = "Refl()"
    if row[4]:
        steps.append("let d := State::mk(s.local.replace_entry(name, None), s.outer, 1, Some(true), []);")
        effect = "Refl()"
        mid = "d"
        if case.change == "DropAndWrite":
            steps.append(f"let w := d with {{ outer = {outer} }};")
            mid = "w"
            effect = "drop_and_write(h, s with {calls = 1}, d, w, Refl(), Refl())"
        steps.append(f"have rhs := after_change(h, {case.change}, {bit(case.fails)}, s, {mid}, {effect});")
        rhs, state = "Ok(Symbol(1))", mid
        if case.fails:
            rhs, state = "Err(Object(1))", mid + " with { errors = [RangeError] }"
        args = f"{bit(case.strict)}, {case.change}, {bit(case.fails)}, s"
        step = f"after_right(h, {args}, {state}, {rhs}, Refl(), rhs).trans(Refl())"
        if case.op != "=":
            op = OPS[case.op][len("Logical("):-1]
            steps.append(f"have take := take_right(h, {op}, {args}, Mutable(true), {old}, Refl(), Refl());")
            step = f"take.trans({step})"
    return [
        "    {",
        f"        let s := initial({case.scene}, {old});",
        f"        let t := State::mk({local}, {outer}, {calls}, {deleted}, {thrown});",
        f"        let u := {later};",
        *("        " + proof for proof in steps),
        f"        recorded(h, {case.scene}, {old}, {OPS[case.op]}, {bit(case.strict)}, {case.change}, {bit(case.fails)},",
        f"            {answer}, {visible}, {parent}, t, u, _, {step}, Refl(), Refl(), Refl())",
        "    }",
    ]


LOCAL = Probe("local_bindings", "local", "local_observations", "LocalProbe", "(h: Hooks)", certificate=certificate)
