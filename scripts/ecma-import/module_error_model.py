"""Lower module tests and visit ModuleExportName in every retained position."""
from bound_model import apply
import entry_grammar as g
from entry_model import constructors, fields
from entry_steps import function, suffix
from parameter_model import indent, require
from source import DIRECTORY

OUTPUT = DIRECTORY / "module_errors.hthr"
LABEL = "ModuleExportName"


def occurrences(prefix):
    # SameImport is an ImportedBinding, not a ModuleExportName. A
    # RenameExport contributes two occurrences, in source order.
    names, seen = {}, set()
    for node in g.SHAPES:
        if node == LABEL:
            continue
        cases = [(tag, fields(alt)) for alt, tag in constructors(node)]
        for _, args in cases:
            for _, child in args:
                if child in g.SHAPES and child not in (LABEL, node):
                    require(child in seen, f"module child {child} after {node}")
        seen.add(node)
        if not any(n == LABEL or n in names for _, args in cases for _, n in args):
            continue
        name = "occurrences" + suffix(node)
        names[node] = prefix + name
        arms = []
        for tag, args in cases:
            head, parts = [], []
            for x, child in args:
                head.append(x if child == LABEL or child in names and child != node else "_")
                if child == LABEL:
                    parts.append(f"[{x}]")
                elif child in names:
                    parts.append("prior" if child == node else apply(names[child], [x]))
            pattern = apply(tag, head)
            if "prior" in parts:
                pattern += " with (prior)"
            arms.append(f"{pattern} => {' ++ '.join(parts) or '[]'},")
        yield name, "t: " + node, "match t {\n" + indent("\n".join(arms)) + "\n}"
        if node == "ModuleItem":
            return
    raise ValueError("missing ModuleExportName traversal")


def definitions(tests, prefix=""):
    out = {}

    def fn(name, args, body, ty="Bool"):
        out[name] = indent(f"fn {prefix}{name}({args}) → {ty} {{\n{indent(body)}\n}}")

    for name, args, body in occurrences(prefix):
        fn(name, args, body, "List<Label>")
    refs = function(g.REFS, "NamedExports") + "(t)"
    for test in tests:
        key = test.name
        neg = "" if test.positive else "! "
        if key == "duplicate_exports":
            fn(key, "t: ModuleItemList", neg + f"Early::duplicates({function(g.NAMES, 'ModuleItemList')}(t))")
        elif key == "missing_binding":
            names = function(g.BINDINGS, "ModuleItemList") + "(t)"
            query = "Lexical::includes(b.variable.names, k) || Lexical::includes(b.lexical.names, k)"
            check = query if neg else f"! ({query})"
            fn(key, "t: ModuleItemList", f"""let b := Scope::fold(scope_list(t));
{names}.any(λ k =>
    {check})""")
        elif key == "ill_formed":
            fn(key, "s: JSString", ("" if neg else "! ") + "UTF16::well(s.value)")
        elif key == "duplicate_imports":
            fn(key, "t: ImportDeclaration", neg + "Early::duplicates(Names::import_decl(binding(t)))")
        elif key == "duplicate_keys":
            fn(key, "t: WithClause", f"Early::duplicates({function(g.ATTR, 'WithClause')}(t).map(key_of))")
        elif key == "quoted_reference":
            fn("literal_ref", "x: Identifiers::ModuleExportName", """match x {
    ExportId(_) => false,
    ExportString(_) => true,
}""")
            fn(key, "t: NamedExports", f"{refs}.any({prefix}literal_ref)")
        elif key == "reserved_reference":
            require(test.words, "missing strict words for exports")
            rows = "\n".join(f'    "{w}",' for w in test.words)
            fn("extra_words", "cs: List<ℕ>", "IdentifierUse::listed(cs, [\n" + rows + "\n])")
            fn("reserved_ref", "x: Identifiers::ModuleExportName", f"""match x {{
    ExportId(id) => {{
        let cs := IdentifierUse::codes(Identifiers::units(id));
        IdentifierUse::reserved(cs) || {prefix}extra_words(cs)
    }},
    ExportString(_) => false,
}}""")
            fn(key, "t: NamedExports", f"{refs}.any({prefix}reserved_ref)")
        else:
            raise ValueError(f"unknown module early error {key}")
    return out


def functions(tests, prefix=""):
    return "namespace ModuleText {\n" + "\n\n".join(definitions(tests, prefix).values()) + "\n}"


def comparison(rule):
    from proof_groups import compare_group

    return compare_group(rule, functions(rule.module_errors, "candidate_"))
