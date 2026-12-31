"""Check source bytes, all build pairs and the archive member for each build."""

from itertools import combinations
from pathlib import Path

from field_checks import refuses
from flag_clients import digest
from k1 import HERE, check, heather, require
import lift_code
from read import sha256
from strings_input import ranges, revise, source
import strings_links


BASE = """import examples::c::strings::edit;
import std::core::option;
import std::core::result;
"""


def fragments(row):
    texts = {}
    for name, v in row["versions"].items():
        data = Path(v["expansion"]).read_bytes()
        require(sha256(data) == v["input_sha256"] and ranges(data) == v["ranges"], "different expansion")
        require(digest(Path(v["object"])) == v["object_sha256"], "changed object file")
        texts[name] = data
    spans = row["versions"]["forward"]["ranges"]
    require(revise(texts["forward"], spans) == texts["scan"], "changed scan and move edit")
    return {k: (text, row["versions"][k]["ranges"], row["profile"] == "mingw") for k, text in texts.items()}


def object_data(row):
    p = Path(row["versions"]["forward"]["object"])
    data = p.read_bytes()
    require(sha256(data) == row["function"]["object_sha256"], "different original object")
    return data


def confirm(report):
    rows = []
    for platform, run in report["runs"].items():
        providers = {r["driver"]: r for r in run["providers"]}
        require(set(providers) == {"gcc", "clang"} and len(run["providers"]) == 2, "missing or extra provider")
        routes = {name: [] for name in providers}
        needed = {(a, b, v) for a in providers for b in providers for v in ("forward", "scan")}
        for item in run["clients"]:
            k = (item["caller"], item["provider"], item["version"])
            require(k in needed, "duplicate or unexpected client")
            needed.remove(k)
            row = providers[k[1]]
            routes[k[1]].extend(strings_links.selected(item, row))
            observed = item["observed"]
            require(digest(HERE / "strings/client.c") == item["source_sha256"] and
                    digest(Path(observed["image"])) == observed["sha256"], "changed client")
            require(item["result_sha256"] == run["expected"][k[2]] and item["calls"] == run["summary"]["calls"],
                    "client results changed")
            if k[2] == "forward":
                info = observed["loaded"]
                require(info["address"] == observed["address"] and info["sha256"] == observed["sha256"]
                        and sha256(bytes.fromhex(info["bytes"])) == row["function"]["bytes_sha256"],
                        "image and member disagree")
        require(not needed, "missing links")
        for row in providers.values():
            require(row["function"]["target"] == platform, "unexpected target")
            for key in ("source", "inventory", "archive"):
                require(digest(Path(row[key])) == row[key + "_sha256"], "changed " + key)
            row["routes"] = routes[row["driver"]]
            for j, site in enumerate(row["routes"]):
                site["theorem"] = f"C::Object::Lift::{strings_links.name(len(rows), row)}::Route{j}::linked"
            rows.append(row)
    require(len({r["source_sha256"] for r in rows}) == 1, "builds used different source files")
    require(len({r["inputs_sha256"] for r in report["runs"].values()}) == 1, "different test cases")
    return rows


def proposal(rows):
    functions = [row["function"] for row in rows]
    text = ["import examples::c::strings::machine;\nimport examples::c::strings::equivalent;\n"
            "import std::core::result;\n" + lift_code.imports(functions)]
    for i, row in enumerate(rows):
        text.append(f"namespace C::Source::Strings::Build{i} {{")
        parts = fragments(row)
        text.append(source(*parts["forward"]))
        text.append("namespace Edited {\n" + source(*parts["scan"], edited=True) + "\n}")
        text.append(f"""    theorem returns(c: Store::StringCopy::Call, word: u64, mem: Store::Cells):
        c.From(input, Ok((word, mem))) ↔ c.Outcome(err, Ok((word, mem)))
    {{
        c.returns(input, err, parsed, word, mem)
    }}

    theorem replacement(c: Store::StringCopy::Call): c.Rule(input, Edited::input) {{
        c.replacement(input, Edited::input, err, Refl(), parsed, Edited::parsed)
    }}

    theorem equivalent(c: Store::StringCopy::Call, stable: c.Stable()): c.Equivalent(input, Edited::input) {{
        c.equivalent(input, Edited::input, err, Refl(), parsed, Edited::parsed, stable)
    }}
}}""")
        text.append(lift_code.unit(f"Strings{i}", object_data(row), [row["function"]]))
        text.append(strings_links.member(i, row))
        text.extend(strings_links.route(i, row, j, site) for j, site in enumerate(row["routes"]))
    text.append("namespace C::Source::Strings {")
    for a, b in combinations(range(len(rows)), 2):
        args = f"Build{a}::input, Build{b}::input, Build{a}::err, Build{b}::err"
        text.append(f"""    theorem pair_{a}_{b}(c: Store::StringCopy::Call):
        c.Together({args})
    {{
        c.together({args}, Build{a}::parsed, Build{b}::parsed)
    }}""")
    text.append("}\n")
    return "\n\n".join(text)


def prove(out, rows):
    proposed = proposal(rows)
    path = out / "strings.hthr"
    wire = path.with_suffix(".k1")
    path.write_text(proposed)
    heather("fmt", "--write", "--quiet", path, seconds=300)
    checked = check(path, wire=wire, seconds=1200, arena_fuel=3_000_000_000)
    for i, row in enumerate(rows):
        row["returns"] = f"C::Source::Strings::Build{i}::returns"
        row["replacement"] = f"C::Source::Strings::Build{i}::replacement"
        row["equivalent"] = f"C::Source::Strings::Build{i}::equivalent"
        row["program"] = f"C::Object::Lift::Strings{i}::{lift_code.symbol(row['function'])}::program"
        row["member"] = f"C::Object::Lift::{strings_links.name(i, row)}::member"
    pairs = [f"C::Source::Strings::pair_{a}_{b}" for a, b in combinations(range(len(rows)), 2)]
    return {**checked, "pairs": pairs, "proposal_sha256": sha256(proposed.encode()), "sha256": digest(path),
            "wire_sha256": digest(wire)}


def controls(out, row):
    out.mkdir()
    args = fragments(row)
    changes = {
        "size": ("sizes0", b"unsigned", b"signed"),
        "result": ("results0", b"long", b"unsigned long"),
        "error": ("error", b"-", b"+"),
        "condition": ("body", b"i < n", b"i > n"),
        "store": ("body", b"d[i] = s[i]", b"d[0] = s[i]"),
        "read": ("body", b"d[i] = s[i]", b"d[i] = s[0]"),
        "stop": ("body", b"i > ", b"i < "),
        "capacity": ("body", b"i == 0", b"i != 0"),
        "terminator": ("body", b"d[--i]", b"d[i]"),
        "enum": ("body", b"return UV_E2BIG;", b"return 0;"),
    }
    edits = {
        "prototype": ("prototype", b"const void", b"const char"),
        "call": ("body", b"memmove(d, s, i + 1)", b"memcpy(d, s, i + 1)"),
        "short": ("body", b"i + 1", b"i"),
        "reverse": ("body", b"memmove(d, s, i)", b"memmove(s, d, i)"),
    }
    for name, change in {**changes, **edits}.items():
        edited = name in edits
        candidate = source(*args["scan" if edited else "forward"], edited=edited, change=change)
        text = BASE + "namespace C::Source::Strings::Control {\n" + candidate + "\n}\n"
        refuses(out / (name + ".hthr"), text, "parsed")
    print("Rejected", len(changes) + len(edits), "changes to the source proof", flush=True)
    return [*changes, *edits] + strings_links.controls(out, row)
