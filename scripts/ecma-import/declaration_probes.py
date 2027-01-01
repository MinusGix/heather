"""Predict the trace of a getter and a saved closure in the same block."""
from dataclasses import dataclass
from itertools import product

from probe_results import Probe, bit


MODES = {"sync": "Sync", "async": "Async", "fallback": "Fallback"}
ACTIONS = {"finish": "Finish", "throw": "Throw", "reject": "Reject"}
READS = {"self": "SelfRead", "forward": "Forward", "earlier": "Earlier", "call": "AtCall"}


@dataclass(frozen=True)
class Case:
    mode: str
    first: str
    read: str
    last: str

    def input(self):
        return [self.mode, self.first, self.read, self.last]

    def args(self):
        first = "None" if self.first == "absent" else f"Some({ACTIONS[self.first]})"
        return (f"Case::mk({MODES[self.mode]}, {first}, "
                f"{READS[self.read]}, {ACTIONS[self.last]})")

    def term(self):
        return f"observe(host, {self.args()})"


def cases():
    for mode, first, read in product(MODES, ("absent", *ACTIONS), READS):
        if first == "reject" and mode == "sync":
            continue
        if read in ("self", "forward"):
            # Registration failed, so the second method cannot run.
            yield Case(mode, first, read, "finish")
            continue
        for last in ("finish", "throw", "reject"):
            if last != "reject" or mode == "async":
                yield Case(mode, first, read, last)


EVENTS = {"get-1": "Lookup(1)", "get-2": "Lookup(2)", "call-1": "Call(1)",
          "call-2": "Call(2)", "missing": "NoAsync", "wrong": "Wrong"}
SEEN = {"outer": "Outside", "a": "First", "x": "Second", "tdz": "Waiting",
        "same": "SameError", "other": "Unexpected"}
EVENTS.update({f"read-{key}": f"Got({value})" for key, value in SEEN.items()})
ERRORS = {"a": "1", "x": "2", "tdz": "4", "other": "5"}


def lookup(table, key):
    if not isinstance(key, str) or key not in table:
        raise ValueError("unknown declaration observation")
    return table[key]


def sequence(table, items):
    return "[" + ", ".join(lookup(table, item) for item in items) + "]"


def decode(row):
    if (not isinstance(row, list) or len(row) != 4 or not isinstance(row[0], list)
            or not isinstance(row[1], list)):
        raise ValueError("expected trace, exit, outer and captured values")
    events, result, outer, captured = row
    answer = "Done"
    if result:
        if len(result) != 2 or not isinstance(result[0], list) or not result[0]:
            raise ValueError("expected a nonempty exception chain and descriptor check")
        labels, shape = result
        if len(labels) == 1 and shape is not True:
            raise ValueError("no wrapper descriptors on a single exception")
        answer = f"Threw({sequence(ERRORS, labels)}, {bit(shape)})"
    return (f"Some(Observation::mk({sequence(EVENTS, events)}, {answer}, "
            f"{lookup(SEEN, outer)}, {lookup(SEEN, captured)}))")


def predict(case):
    earlier = case.first != "absent"
    trace = ["get-1"] if earlier else []
    if case.mode == "fallback":
        trace.append("missing")
    trace.append("get-2")
    errors = []
    if case.read in ("self", "forward"):
        captured = "tdz"
        errors.append("tdz")
    else:
        captured = "x"
        if case.read == "earlier":
            trace.append("read-a" if earlier else "read-outer")
        trace.append("call-2")
        if case.last != "finish":
            errors.append("x")
    if earlier:
        trace.append("call-1")
        if case.first != "finish":
            errors.insert(0, "a")
    return decode([trace, [errors, True] if errors else [], "outer", captured])


def certificate(case):
    """Propose states at entry, each comma and each disposal transition."""
    prefix = case.first != "absent"
    early = case.read in ("self", "forward")
    fallback = case.mode == "fallback"
    env = "reserve(seed, a)" if prefix else "seed"
    env = f"reserve({env}, x)"
    if case.read == "forward":
        env = f"reserve({env}, z)"
    lines = ["    {", f"        let c := {case.args()};",
             f"        let initial := {env};", "        let s := fresh(initial);"]
    if prefix:
        lines += [
            "        let m := Registration::Method::DirectDispose(11);",
            "        let u := note(Lookup(1), s);",
            "        let before := pushed(c, a, 1, s, initial, m, u);",
            "        let env := written(initial, a, 1);",
            "        have prior := accepted(host, c, a, 1, s, initial, m, u, Refl(), Refl(),",
            "            first(host, c, s), Refl());",
        ]
    else:
        lines += ["        let before := s;", "        let env := initial;"]
    path = "current"
    if prefix:
        path = f"Inl(⟨before, prior, {path}⟩)"
    if case.read == "forward":
        path = f"Inr(⟨Disposal::raised(Object(60)), Refl(), {path}⟩)"
    if early:
        word = "x" if case.read == "self" else "z"
        lines += [
            "        let after := allocate(ReferenceError, entered(c, before)).snd;",
            f"        have bad := early(host, c, before, env, {word}, Refl(), Refl(), Refl());",
            "        have current := failed(host, c, x, 2, before, env, Object(60), after, Refl(), Refl(), bad);",
            "        let t := Statement::save_stack(after, 1, before.slots(1));",
            "        let out := Some(Disposal::raised(Object(60)));",
        ]
    else:
        if case.read == "earlier":
            v = "Object(1)" if prefix else "Symbol(10)"
            proof = ("live(host).read_filled(a, entered(c, before), env, Immutable(true), Object(1), Refl(), Refl())"
                     if prefix else "outside(host, entered(c, before), env, Refl(), Refl(), Refl(), Refl())")
            lines += [
                f"        let after := note(Got(seen(Ok({v}))), entered(c, before));",
                f"        have got := earlier(host, c, before, {v}, Refl(), {proof});",
            ]
        else:
            lines += ["        let after := entered(c, before);",
                      "        have got := selected(host, c, before, after, Refl());"]
        lines += [
            "        let method := found(host, c);",
            "        have current := accepted(host, c, x, 2, before, env, method, after, Refl(), Refl(), got, Refl());",
            "        let t := pushed(c, x, 2, before, env, method, after);",
            "        let out: Option<Disposal::Completion> := None;",
        ]
    saved = "env" if early else "written(env, x, 2)"
    state = "t"
    trace = []
    errors = ["Object(60)"] if early else []

    def reply(answer, change=None, proof="Refl()"):
        nonlocal state
        if change:
            state = f"t{len(trace)}"
            lines.append(f"        let {state} := {change};")
        trace.append(f"{answer}, {state}, {proof}")

    def dispose(i, action):
        post = f"note(Call({i}), {state})"
        if i == 1:
            proof = f"invoke_first(host, c, {state}, {saved}, {ACTIONS[action]}, Refl(), Refl(), Refl())"
        else:
            proof = f"invoke_last(host, c, {state}, {saved}, Refl(), Refl())"
        if fallback and i == 2:
            answer = "Err(Symbol(2))" if action == "throw" else "Ok(Undefined)"
            fields = f"realm = Some(host.realm.current), promise = Some({answer})"
            proof = f"via(host, c, {state}, {saved}, Refl(), Refl(), Refl(), {answer}, Refl())"
            reply("Ok(Object(34))", f"adapted({post}, {state}.objects.trial with {{ {fields} }})", proof)
            reply(answer)
        elif action == "throw":
            reply(f"Err(Symbol({i}))", post, proof)
        elif action == "reject":
            reply(f"Ok(Object({30 + i}))", post, proof)
            reply(f"Err(Symbol({i}))")
        else:
            reply("Ok(Undefined)", post, proof)
            if case.mode != "sync":
                reply("Ok(Undefined)")
        if action != "finish":
            if errors:
                reply("100", f"suppress(Disposal::fields(Symbol({i}), {errors[0]}), {state}).snd")
            errors.insert(0, f"Symbol({i})")

    if not early:
        dispose(2, case.last)
    if prefix:
        dispose(1, case.first)
    report = "Refl()"
    if errors:
        report = f"⟨{errors[-1]}, [{', '.join(errors[:-1])}], Refl(), Refl(), Refl(), Refl(), Refl()⟩"
    side = "Inl" if early else "Inr"
    trace += ["Refl(), Refl(), Refl(), Refl(), Refl()", report,
              f"Refl(), {saved}, Refl(), {side}(⟨Refl(), Refl()⟩)"]
    lines += [f"        verified(host, c, s, out, t, _, Refl(), {path},",
              "            ⟨" + ",\n             ".join(trace) + "⟩)", "    }"]
    return lines


PROBE = Probe("declaration_checked", "declaration", "declaration_witness", "DeclarationTrial",
              "(host: Host)", certificate=certificate, observation_args="(host)")
