"""Generate synchronous method calls and check all proposals against the final heap."""
from dataclasses import dataclass
from itertools import product

from probe_results import Probe, bit

CALL = {"next": "Send", "return": "Stop", "throw": "Inject"}
EXIT = {"return": "Returned", "throw": "Raised"}
MODES = ("Missing", "Explicit", "Single", "Extra")
BODY = "Cleanup::mk(Symbol(0), Symbol(1), Symbol(2))"


def args(mode, i):
    return {"Missing": "[]", "Explicit": "[Undefined]", "Single": f"[Symbol({i})]",
            "Extra": f"[Symbol({i}), Symbol(6)]"}[mode]


@dataclass(frozen=True)
class Case:
    started: bool
    first: str
    first_args: str
    second: str
    second_args: str

    def input(self):
        return [self.started, self.first, self.first_args, self.second, self.second_args]

    def arguments(self):
        head = f"{(CALL if self.started else EXIT)[self.first]}(argument({args(self.first_args, 4)}))"
        tail = f"{CALL[self.second]}(argument({args(self.second_args, 5)}))"
        prefix = "Symbol(3), " if self.started else ""
        return f"c, s, proto, {prefix}{head}, {tail}"

    def term(self):
        op = "observe" if self.started else "immediate"
        return f"{BODY}.{op}({self.arguments()})"


def cases():
    # A next on a fresh generator starts the body, so both branches
    # cover only reachable states.
    for started in (True, False):
        for row in product(CALL if started else EXIT, MODES, CALL, MODES):
            yield Case(started, *row)


def token(x):
    if x == "Undefined":
        return x
    if type(x) is not int or not 0 <= x <= 6:
        raise ValueError("expected a symbol index or undefined")
    return f"Symbol({x})"


def sample(row):
    if isinstance(row, list):
        if row == ["Wrong"]:
            return "UnexpectedResult"
        if len(row) == 2 and row[0] == "Throw":
            return f"SawThrow({token(row[1])})"
        if len(row) == 3 and row[0] == "Result":
            return f"SeenValue({token(row[1])}, {bit(row[2])})"
    raise ValueError("invalid generator observation")


def decode(rows):
    if not isinstance(rows, list) or len(rows) not in (2, 3):
        raise ValueError("expected two or three generator observations")
    return "[" + ", ".join(map(sample, rows)) + "]"


def predict(case):
    def outcome(method, mode, index):
        value = index if mode in ("Single", "Extra") else "Undefined"
        if method == "throw":
            return ["Throw", value]
        return ["Result", "Undefined" if method == "next" else value, True]

    first = outcome(case.first, case.first_args, 4)
    second = outcome(case.second, case.second_args, 5)
    if not case.started:
        return decode([first, second])
    if case.second == "next":
        second = ["Result", 2, True] if case.first == "next" else first
    return decode([["Result", 0, False], ["Result", 1, False], second])


def certificate(case):
    # For a started body the heap theorem rewrites the observation to
    # the statement evaluator. An initial return or throw skips the body.
    law = "from_source" if case.started else "immediate_law"
    return ["    {", f"        rw({BODY}.{law}({case.arguments()}, ok));", "        Refl()", "    }"]


PROBE = Probe("generators_checked", "generator", "generator_evidence", "Generator",
              "<X>(c: Client<Pending, X>, s: Heap<Pending, X>, proto: ℕ, ok: Ready(s))",
              certificate=certificate, observation_args="(c, s, proto, ok)")
