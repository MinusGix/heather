"""Row-by-row destination checks and symbolic memory accesses."""

from dispatch_paths import jump
from dispatch_exits import option


def grid(i, window, chunk=12):
    definitions, obligations = [], []
    end = len(window["slots"])
    exits = dict(window["exits"])
    for start in reversed(range(0, end, chunk)):
        words, rows = [], []
        for delta in window["slots"][start:start + chunk]:
            target = window["table"] + delta
            write = option(exits[target])
            words.append(str(delta % 2 ** 32))
            rows.append(f"(Row::mk({target}, {write}, exit{target}, Refl(), Refl()),")
        name, tail = f"block{start}", f"block{start + chunk}"
        terms = ", ".join(words)
        part = "\n            ".join(rows)
        another = start + chunk < end
        more = f", ..{tail}" if another else ""
        proof = f"cases{start + chunk}" if another else "()"
        definitions.append(f"    fn {name} → List<u32> {{ [{terms}{more}] }}")
        obligations.append(f"""    theorem cases{start}: Rows(table, code, reference, {name}, {window["lo"] + start}) {{
            {part}
            {proof}{')' * len(rows)}
    }}""")
    header = "\n".join(definitions)
    checks = "\n\n".join(obligations)
    prior = "()" if window["preset"] is None else "e.preset"
    return f"""namespace Array{i} {{
{header}

    fn table → Grid {{ Grid::mk({jump(window)}, {window["table"]}, block0) }}

    theorem reaches: table.Runs(code) {{
        λ own v w dest pg e can low to =>
            Program::run(own := own, base := v.rip, lines := code, pg, [],
                Arrived(table.window, v, dest), {window["offset"]}, w, e.location, λ us =>
                (Rights::reading(table.cell(w), 4, can), (low, Arrived::mk(
                    Same::mk(e.frame.stack, e.frame.saved, e.frame.di, e.frame.si,
                        e.frame.memory, e.frame.kept, e.frame.vectors, e.frame.direction), to, {prior}))))
    }}

{checks}

    theorem valid: table.Valid(code, reference) {{ Grid::Valid::mk(Refl(), cases0) }}
}}"""
