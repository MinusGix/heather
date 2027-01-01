"""Index independent ESMeta witnesses by their exact grammar targets."""
from dataclasses import dataclass, field, replace

import parameter_grammar
from structured import require, unwrap
from syntax_families import Family, target


def structured_part(rule, prose):
    """The family reader must independently account for each whole
    prose step, including any calls in it. Only compare the other calls
    with structured invocation nodes.
    """
    omitted = tuple(line[3:] for line in rule.steps if line[3:] in prose)
    require(omitted == tuple(prose), "expected whole syntax steps in prose order")
    return replace(rule, steps=tuple(line for line in rule.steps if line[3:] not in prose))


def collect(grammar, found, name, head, obj):
    if "SyntaxDirectedOperationHead" not in head:
        return
    data = unwrap(head, "SyntaxDirectedOperationHead")
    op = data["methodName"]
    if op not in grammar.OPS:
        return
    target = unwrap(data["target"], "Target")
    node, i, sub = target["lhsName"], target["idx"], target["subIdx"]
    clause, = (c for c, m in grammar.METHOD.items() if m == op)
    result = grammar.HEADERS[clause].split("( ): ", 1)[1]
    require(data["isStatic"] is True and data["withParams"] == [] and data["retTy"] == result,
            f"expected the nullary static {op} operation returning {result}")
    require(type(i) is type(sub) is int and name == f"{node}[{i},{sub}].{op}", f"wrong {op} target")
    require(name in grammar.EXPLICIT and name not in found, f"unexpected {op} target {name}")
    found[name] = obj


@dataclass
class Evidence:
    family: Family
    found: dict = field(default_factory=dict)
    proofs: dict = field(default_factory=dict)
    blocks: int = 0
    prose: int = 0

    def add(self, name, obj):
        self.family.tree.collect(self.found, name, obj["head"], obj)

    def validate(self, grammar):
        g = self.family.grammar
        g.validate(grammar)
        require(self.found.keys() == g.EXPLICIT.keys(), f"missing {self.family.key} target in ESMeta")

    def compare(self, rule, check, strict):
        g = self.family.grammar
        op = g.METHOD[rule.clause]
        self.blocks += 1
        for alt in self.family.group(op, rule.production):
            name = target(alt, op)
            key = (op, alt) if g is parameter_grammar else name
            require(key in self.found and key not in self.proofs, f"missing or repeated witness for {name}")
            parsed = self.found[key]
            prose = check(rule, name, parsed)
            require(not (strict and prose), f"{name}: unparsed {op} steps")
            self.prose += len(prose)
            self.proofs[key] = self.family.tree.witness(rule, alt, parsed, prose)

    def finish(self, strict):
        g = self.family.grammar
        require(self.proofs.keys() == self.found.keys(), f"expected one witness per {self.family.key} target")
        title = g.OPS[0] if len(g.OPS) == 1 else self.family.key.removesuffix("s")
        if self.family.key == "entries":
            title = "module entry"
        detail = ""
        if g is parameter_grammar:
            broad = sum(op == g.COUNT for op, _ in self.found)
            require(not (strict and broad), "ESMeta gives the broader math type for ExpectedArgumentCount")
            detail = f" ESMeta gives the broader math type for {broad} counts."
        if self.prose:
            unit = "step" if self.prose == 1 else "steps"
            detail = f" {self.prose} {unit} checked from prose."
        print(f"{len(self.proofs)} {title} targets matched {self.blocks} blocks.{detail}")
        return self.proofs.values()

    def plan(self, method):
        """Show immediate dependencies, including implicit grammar edges.
        An uncovered variant is different from a structured constant body."""
        from dependencies import scan

        rows = self.family.routes()
        nodes = {alt.node for alt, sites in rows if method in sites}
        require(nodes, f"unknown syntax operation {method}")
        explicit = implicit = uncovered = 0
        lines = []
        for alt, sites in rows:
            if alt.node not in nodes:
                continue
            name = target(alt, method)
            site = sites.get(method)
            if site is None:
                uncovered += 1
                result = "no applicable rule"
            elif "delegate" in site:
                implicit += 1
                result = f"implicit {method} of |{site['delegate']}|"
            else:
                explicit += 1
                key = (method, alt) if self.family.grammar is parameter_grammar else name
                require(key in self.proofs, f"missing witness for {name}")
                calls = scan(self.found[key]["body"])
                counts = calls.other.copy()
                counts.update(c.marker + c.name for c in calls.named)
                if calls.prose:
                    counts["prose"] += len(calls.prose)
                details = ", ".join(f"{n} × {kind}" for kind, n in sorted(counts.items()))
                result = details or "no calls"
            lines.append(f"  {name} → {result}")
        return "\n".join([f"{method} immediate dependencies on selected receivers: "
                          f"{explicit} explicit, {implicit} implicit, {uncovered} uncovered", *lines])
