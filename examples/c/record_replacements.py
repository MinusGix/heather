"""Propose new implementations against a checked forwarding caller.

The input filenames are untrusted. The generated proof checks every
source byte and requires the original header and argument routing.
"""

from dataclasses import dataclass
from pathlib import Path
from shlex import split

from k1 import require
from read import sha256
from record_proof import PREFIX, symbol
from record_text import read


def header(compiled):
    code = """import examples::c::tactic::record;
import examples::c::tactic::scan_codes;
import examples::c::tactic::revision;
import examples::c::tactic::calls;
import examples::c::tactic::chain;
import examples::c::record::replacement;
import std::core::result;
import std::data::list::list;
"""
    if compiled:
        code += "import examples::c::two_calls::replace;\n"
    return code


@dataclass(frozen=True)
class Version:
    file: str
    program: str
    header: str
    revision: str


def version(side, model, edit, parts):
    owner = side.title()
    prefix = f"{owner}::{model.upper()}"
    if not edit:
        return Version(f"{owner}::Old::Expanded::file", f"{prefix}::old", f"{prefix}::declared",
                       f"unchanged({prefix}::old, {prefix}::declared)")
    src = f"{owner}::{edit}::Expanded::file"
    base = f"{prefix}::{edit}"
    parts.append(f"""namespace {PREFIX}{base} {{
    fn replacement → Program({src}, decls, interface) {{
        prepare(interface, {owner}::{edit}::statements, {owner}::{edit}::parsed, λ w => by c_record_body(w))
    }}

    theorem same(a: Args): Store::Writes::Equivalent(old.actions(a), replacement.actions(a)) {{
        by c_reorder
    }}

    fn revision → Revision(model, Old::Expanded::file, {src}) {{
        Revision::mk(decls, interface, declared, old, replacement, same)
    }}
}}""")
    return Version(src, f"{base}::replacement", f"{prefix}::declared", f"{base}::revision")


def compare(ctx, edit, changes, parts, names):
    one, a = ctx.first, ctx.first.args
    first, second = [version(side, one.model, edit if side in changes else None, parts)
                     for side in ("first", "second")]
    model = "First::" + one.model.upper() + "::model"
    pair = f"{model}, Outer::Expanded::file, Outer::label, first({a}), second({a}, argument(a))"
    both = f"{pair}, {first.file}, {second.file}"
    left = f"first({a}).using({first.file})"
    right = f"second({a}, argument(a)).using({second.file})"
    fs = f"First::{one.model.upper()}::Inferred::fields({a})"
    args = f"{model}, First::Old::Expanded::file, a"
    start = f"{first.program}, {first.header}, {second.program}, {second.header}"
    scope = ctx.scope + "::" + edit
    parts.append(f"""namespace {scope} {{
    theorem compared({one.bind}): Forward::Replacement({both}) {{
        have share_files: Named::Shared({model}, {first.file}, a, {one.root},
            {second.file}, argument(a), {symbol(ctx.other)}) := by c_share({start}, Refl());
        have link: Named::Chain({model}, {left}, {right}, saved({a})) :=
            by c_chain(share_files, {first.program}.signature_of({first.header}),
                {second.program}.signature_of({second.header}));
        have route: Forward::Calls({model}, Outer::Expanded::file, Outer::label, {left}, {right}) :=
            by c_calls(Outer::route, link, {first.program}, {second.program}, {first.header}, {second.header});
        Forward::Replacement::mk(route, {first.revision}, {second.revision})
    }}

    theorem domain({one.bind}, s: Store::Space, m: Store::Pointers::Heap):
        Store::Writes::SameOutcome(Forward::execute({model}, first({a}), second({a}, argument(a)), s, m),
            Forward::execute({model}, {left}, {right}, s, m))
    {{
        compared({a}).compare(s, m := m, n := m, λ _ => Refl())
    }}

    theorem answer({one.bind}, s: Store::Space, m: Store::Pointers::Heap,
        live: Named::Writable({args}, s, {one.root}), init: Named::Initial({args}, m, {fs})):
        Forward::Agrees({both}, s, m, run({a}, s, m, live, init).result.run.second.out)
    {{
        compared({a}).source(run({a}, s, m, live, init))
    }}
}}""")
    names.extend([scope + "::domain", scope + "::answer"])
    for i in ctx.images:
        target = ctx.scope + f"::Image{i}"
        parts.append(f"""namespace {target} {{
    theorem {edit}({one.bind}): built({a}).Ensures(Forward::Also({both})) {{
        built({a}).replace({edit}::compared({a}))
    }}
}}""")
        names.append(target + "::" + edit)


def inputs(line):
    """Read each snapshot once. A later edit is a new question."""
    try:
        args = split(line)
        require(len(args) in (3, 5) and args[0] == "replace", "use replace first FILE or replace second FILE")
        files = {}
        for side, raw in zip(args[1::2], args[2::2], strict=True):
            require(side in ("first", "second") and side not in files, "use first and second at most once")
            path = Path(raw)
            require(path.is_file(), f"expected a file: {path}")
            files[side] = (path, read(path.read_bytes()))
        return files
    except (IndexError, ValueError, OSError) as exc:
        raise RuntimeError(f"could not read replacement: {exc}") from exc


def buffer(line, number, contexts, out=None):
    edit = f"Edit{number}"
    parts, names, snapshot = [], [], {}
    files = inputs(line)
    for side, (path, file) in files.items():
        parts.append(f"namespace {PREFIX}{side.title()} {{\n{file.proof(edit)}\n}}")
        snapshot[side] = dict(path=str(path), sha256=sha256(file.data), function=file.header.name)
        if out is not None:
            name = f"edit{number}-{side}.c"
            (out / name).write_bytes(file.data)
            snapshot[side]["file"] = name
    for ctx in contexts:
        compare(ctx, edit, files, parts, names)
    require(names and len(names) == len(set(names)), "missing or duplicate replacement claim")
    return "\n\n".join(parts) + "\n", names, snapshot
