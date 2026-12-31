"""Observe the public method iterated on finite graphs of plain objects."""
from dataclasses import dataclass
from itertools import product

from probe_results import Probe, bit, compare


def name(edges):
    if len(edges) > 3:
        return f"path_{edges[-1]}_{len(edges) - 1}"
    return "graph_" + "_".join(map(str, edges))


@dataclass(frozen=True)
class Case:
    edges: tuple[int, ...]
    start: int
    steps: int

    def input(self):
        return [self.edges, self.start, self.steps]

    def term(self):
        return f"rt.observe({name(self.edges)}.start({self.start}, ()), {self.steps})"

    def decode(self, row):
        if not isinstance(row, list) or len(row) != 4:
            raise ValueError("expected a node identity and three data attributes")
        index, w, e, c = row
        if type(index) is not int or not 0 <= index < len(self.edges):
            raise ValueError("cursor must reference an original node")
        return f"(Ok(Object(0)), Some(DataProperty(node({index}), {bit(w)}, {bit(e)}, {bit(c)})))"


def cases():
    # Exhaust all 32 endofunctions and all starting positions through
    # three nodes. Go beyond the first repeated node, including self loops.
    rows = [Case(edges, start, steps)
            for n in range(1, 4) for edges in product(range(n), repeat=n)
            for start in range(n) for steps in range(n + 2)]
    for n in range(4, 19):
        for t in (0, n // 2, n - 1):
            edges = (*range(1, n), t)
            rows.extend(Case(edges, 0, steps) for steps in (n, n + n - t))
    return rows


def predict(case):
    i = case.start
    for _ in range(case.steps):
        i = case.edges[i]
    return case.decode([i, True, True, True])


def graphs(inputs):
    lines = []
    for edges in dict.fromkeys(case.edges for case in inputs):
        n = len(edges)
        if n > 3:
            if edges[:-1] != tuple(range(1, n)) or not 0 <= edges[-1] < n:
                raise ValueError("expected a path and a closing edge")
            body = f"path({edges[-1]}, {n - 1}, by decide)"
        else:
            labels = [*map(str, range(n - 1)), "_"]
            values = ", ".join(f"{i} => {v}" for i, v in zip(labels, edges, strict=True))
            proof = ", ".join(f"{i} => by decide" for i in labels)
            body = f"Graph::mk({n}, λ i => match i {{ {values} }}, λ i _ => match i {{ {proof} }})"
        lines.append(f"    fn {name(edges)} → Graph {{ {body} }}")
    return lines


def proof(case):
    g = name(case.edges)
    i = case.start
    n = len(case.edges)
    if n > 3:
        t = case.edges[-1]
        args = f"{t}, {n - 1}, by decide"
        walk = f"closes({args})" if case.steps == n else f"second_lap({args}, {n - t}, by decide)"
        return [f"    {{ arrived(rt, (), {args}, {case.steps}, {walk}) }}"]
    return [f"    {{ {g}.trace({i}, {g}.start({i}, ()), {g}.initial({i}, (), by decide), rt, {case.steps}) }}"]


PROBE = Probe("self_checked", "selfdefine", "self_period", "SelfDefine", "(rt: Runtime<Unit>)",
              prelude=graphs, certificate=proof, difference=lambda *_: "λ eq => by ground(eq)")


def check(inputs, observations, replay):
    if inputs != cases() or not observations:
        raise ValueError("expected all self-definition cases and at least one engine")
    rows = {name: [case.decode(row) for case, row in zip(inputs, samples, strict=True)]
            for name, samples in observations.items()}
    return compare(PROBE, inputs, rows, replay, predict=predict)
