"""Read the seven name and attribute tests on module productions."""
from dataclasses import dataclass
import re

from conflict_schema import ERROR, MODULE
import early_lists
from early_schema import section
import entry_grammar as g
from reserved_schema import word_list

IMPORTS = section("imports")
EXPORTS = section("exports")
PROSE = dict.fromkeys((MODULE, IMPORTS, EXPORTS))

# The first two ModuleBody tests already belong to conflict_schema.
# Leave the six following the export checks outside this projection.
GROUPS = {
    "ModuleBody": (MODULE, 0, (None, None, "duplicate_exports", "missing_binding", *([None] * 6))),
    "ModuleExportName": (MODULE, 1, ("ill_formed",)),
    "ModuleItem": (IMPORTS, 0, ("duplicate_imports",)),
    "WithClause": (IMPORTS, 1, ("duplicate_keys",)),
    "ExportDeclaration": (EXPORTS, 1, ("quoted_reference", "reserved_reference")),
}


@dataclass(frozen=True)
class Test:
    name: str
    calls: tuple[str, ...]
    positive: bool = True
    words: tuple[str, ...] = ()


def read(key, text):
    def of(op, child):
        return f"{op} of |{child}|"

    body = "ModuleItemList"
    if key in ("duplicate_exports", "duplicate_imports"):
        ref = of(g.NAMES, body) if key == "duplicate_exports" else of("BoundNames", "ImportDeclaration")
        pattern = re.escape(ERROR + "the " + ref) + r" (contains|does not contain) any duplicate entries\."
        if m := re.fullmatch(pattern, text):
            return Test(key, (ref,), m[1] == "contains")
    elif key == "missing_binding":
        a = of(g.BINDINGS, body)
        b = of("VarDeclaredNames", body)
        c = of("LexicallyDeclaredNames", body)
        suffix = re.escape(f" in either the {b}, or the {c}.")
        prefix = re.escape(ERROR + f"any element of the {a} ")
        if m := re.fullmatch(prefix + "(does not also occur|also occurs)" + suffix, text):
            return Test(key, (a, b, c), m[1] == "does not also occur")
    elif key == "ill_formed":
        sv = of("SV", "StringLiteral")
        call = f"IsStringWellFormedUnicode({sv})"
        if m := re.fullmatch(re.escape(ERROR + call) + r" is \*(false|true)\*\.", text):
            return Test(key, (call, sv), m[1] == "false")
    elif key == "duplicate_keys":
        ref = of(g.ATTR, "WithClause")
        if text == (ERROR + f"{ref} has two different entries _a_ and _b_ such that "
                    "_a_.[[Key]] is _b_.[[Key]]."):
            return Test(key, (ref,))
    elif key in ("quoted_reference", "reserved_reference"):
        refs = of(g.REFS, "NamedExports")
        if key == "quoted_reference":
            if text == ERROR + f"the {refs} contains any |StringLiteral|s.":
                return Test(key, (refs,))
        else:
            value = "StringValue of _n_"
            start = (f"For each |IdentifierName| _n_ in the {refs}: " + ERROR
                     + f"the {value} is a |ReservedWord| or the {value} is one of ")
            if text.endswith("."):
                return Test(key, (refs, value, value), words=word_list(text[:-1], start))
    raise ValueError(f"unsupported module early error {key}: {text}")


def source(text):
    from source import clauses

    tests, origins = {}, {}
    for clause, body in clauses(text, PROSE).items():
        for group in early_lists.groups(text, clause, body, detailed=True):
            p = group.production
            node = p.text.split()[0]
            if node in origins or node not in GROUPS:
                raise ValueError(f"unexpected module production: {p.text}")
            owner, index, keys = GROUPS[node]
            if (clause != owner or p.text != node + " : " + g.SHAPES[node][index]
                    or len(group.items) != len(keys)):
                raise ValueError(f"wrong module early error list: {p.text}")
            items = []
            for item, key in zip(group.items, keys, strict=True):
                if key:
                    tests[key] = read(key, item.text)
                items.append([item.first, item.last, key])
            origins[node] = {"clause": clause, "production": p.text, "lines": [p.first, p.last], "items": items}
    if missing := GROUPS.keys() - origins.keys():
        raise ValueError(f"missing module early errors for {sorted(missing)}")
    return tuple(tests[key] for _, _, keys in GROUPS.values() for key in keys if key), origins
