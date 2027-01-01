"""Share the syntax-directed operation selection across the importer.

Grammars are available while loading the source. Readers import paths
from source.py, so load them only when checking or translating a rule.
"""
from dataclasses import dataclass
from functools import cached_property
from importlib import import_module
import re
from types import ModuleType

import parameter_grammar
import bound_grammar
import constant_grammar
import expression_grammar
import part_grammar
import scope_grammar
import identifier_grammar
import instantiation_grammar
import prop_grammar
import entry_grammar


@dataclass(frozen=True)
class Family:
    key: str
    title: str
    grammar: ModuleType
    inputs: str
    other_calls: tuple[str, ...] = ()

    def group(self, op, production):
        groups = self.grammar.GROUPS
        return groups.get(op, groups)[production]

    def routes(self):
        return validate(self.grammar, self.model.routes())

    @property
    def table(self):
        return self.grammar.__name__

    @cached_property
    def model(self):
        return import_module(self.table.removesuffix("_grammar") + "_model")

    @cached_property
    def tree(self):
        return import_module(self.table.removesuffix("_grammar") + "_tree")


FAMILIES = (
    Family("parameters", "Parameter grammar", parameter_grammar, "parameter_inputs"),
    Family("bindings", "Binding grammar", bound_grammar, "bound_inputs", ("StringValue",)),
    Family("expressions", "Parameter expressions", expression_grammar, "bound_names"),
    Family("constants", "Constant declarations", constant_grammar, "bound_names"),
    Family("parts", "Declaration parts", part_grammar, "part_inputs"),
    Family("scopes", "Scope queries", scope_grammar, "scope_inputs", ("BoundNames", "DeclarationPart")),
    Family("identifiers", "Identifier grammar", identifier_grammar, "encoding", ("SV",)),
    Family("instantiations", "Function declarations", instantiation_grammar, "instantiation_inputs", ("StringValue",)),
    Family("properties", "Static property names", prop_grammar, "static_key_inputs",
           ("StringValue", "NumericValue", "SV")),
    Family("entries", "Module requests and entries", entry_grammar, "module_text_inputs",
           ("PropName", "BoundNames", "StringValue", "SV")),
)


def index(families):
    by_clause, by_method = {}, {}
    keys, tables = set(), set()
    for family in families:
        g = family.grammar
        if (not family.table.endswith("_grammar") or family.key in keys or family.table in tables
                or g.METHOD.keys() != g.HEADERS.keys() or g.METHOD.keys() != g.PRODUCTIONS.keys()
                or set(g.METHOD.values()) != set(g.OPS) or len(g.OPS) != len(g.METHOD)):
            raise ValueError(f"inconsistent syntax family {family.key}")
        keys.add(family.key)
        tables.add(family.table)
        for clause, op in g.METHOD.items():
            if clause in by_clause or op in by_method:
                raise ValueError(f"duplicate syntax operation {op} at {clause}")
            by_clause[clause] = by_method[op] = family
    return by_clause, by_method


BY_CLAUSE, BY_METHOD = index(FAMILIES)


def target(alt, op):
    return f"{alt.node}[{alt.index},{alt.sub}].{op}"


def validate(grammar, routes):
    """Connect each explicit rule to every one of its instances, and
    require a sole child for every claimed chain production."""
    declared = {}
    for clause, op in grammar.METHOD.items():
        groups = grammar.GROUPS.get(op, grammar.GROUPS)
        for production, name in grammar.PRODUCTIONS[clause].items():
            for alt in groups[production]:
                key = target(alt, op)
                if key in declared:
                    raise ValueError(f"overlapping explicit rules for {key}")
                declared[key] = name, alt.rhs

    records = list(routes)
    domain = {(alt.node, op) for alt, sites in records for op in sites}
    expected = set()
    for node in grammar.SHAPES:
        for item in grammar.variants(node):
            # BoundNames keeps the optional-production spelling as well.
            alt = item[1] if grammar is bound_grammar else item
            expected.add((alt.node, alt.index, alt.sub, alt.rhs))
    seen = set()
    for alt, sites in records:
        row = alt.node, alt.index, alt.sub
        if row in seen or sites.keys() - set(grammar.OPS):
            raise ValueError(f"duplicate alternative or unknown method at {row}")
        seen.add(row)
        if (*row, alt.rhs) not in expected:
            raise ValueError(f"wrong grammar alternative at {row}")
        expected.remove((*row, alt.rhs))
        rhs = re.sub(r"`[^`]+`|\[.*?\]| #\w+", "", alt.rhs)
        children = re.findall(r"\b[A-Z][A-Za-z0-9]*\b", rhs)
        for op in grammar.OPS:
            if (alt.node, op) not in domain:
                continue
            site = sites.get(op)
            key = target(alt, op)
            if key in declared:
                name, rhs = declared.pop(key)
                if site != {"target": key, "rule": name} or rhs != alt.rhs:
                    raise ValueError(f"wrong explicit rule for {key}")
            elif len(children) == 1 and (children[0], op) in domain:
                if site != {"target": key, "delegate": children[0]}:
                    raise ValueError(f"invalid chain production for {key}")
            elif op in sites:
                raise ValueError(f"no applicable rule for {key}")
    if expected:
        raise ValueError(f"missing grammar alternatives {sorted(expected)}")
    if declared:
        raise ValueError(f"missing syntax targets {sorted(declared)}")
    return records
