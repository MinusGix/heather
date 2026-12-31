"""Propose a parsed scalar caller and the path from its first instruction through return."""

import json
from pathlib import Path
import re

from check import literal
from k1 import require
from read import clang_command, frontend_args, invoke, sha256, source_text, spelling
from scalar_ast import EX, ID, SC, expression, kind
from scalar_source import candidates, intervals, location

HEADER = """import examples::c::scalar::forward::compare;
import x86::Thread::Calls;
import std::core::bool;
"""


def prototype(fn):
    result = kind(fn["type"]["qualType"].split(" (", 1)[0])
    require(re.fullmatch(ID, fn["name"].encode()), "expected a plain function name")
    names = []
    params = {}
    for d, slot in zip(fn["inner"][:2], ("first", "second"), strict=True):
        require(d["kind"] == "ParmVarDecl" and re.fullmatch(ID, d["name"].encode()), "expected a named argument")
        unsigned = kind(spelling(d["type"]))
        names.append(f'{SC}Binding::mk(b"{d["name"]}", {unsigned})')
        params[d["id"]] = f"{EX}{slot}({unsigned})"
    head = f'{SC}Binding::mk(b"{fn["name"]}", {result})'
    return f'{SC}Prototype::mk({head}, [{", ".join(names)}])', params


def reading(build, name, target):
    data = Path(build["expansion"]).read_bytes()
    require(build["input_sha256"] == sha256(data), "changed caller expansion")
    rows = candidates({"preprocess": None}, data)
    spans = intervals(data, location(rows, name), name)
    body = spans.pop("body")
    decl, = re.finditer(rb"(?m)^int in_range\([^;{}]*\);", data[:body[0]])
    spans.update(declaration=decl.span(), body=body)
    parts = {k: data[slice(*v)] for k, v in spans.items()}
    cmd = frontend_args(clang_command(target, "c17"))
    text = b"\n".join(parts.values()) + b"\n"
    tree = json.loads(invoke(cmd, text))
    inner, outer = [f for f in tree["inner"] if f["kind"] == "FunctionDecl"]
    prototype_inner, _ = prototype(inner)
    prototype_outer, env = prototype(outer)
    stmt, = outer["inner"][2]["inner"]
    call, = stmt["inner"]
    require(stmt["kind"] == "ReturnStmt" and call["kind"] == "CallExpr", "expected a single direct call")
    callee, a, b = call["inner"]
    require(callee["inner"][0]["referencedDecl"]["id"] == inner["id"], "call to another declaration")
    ast = (f'{SC}Caller::mk({prototype_outer}, {prototype_inner}, '
           f'{expression(a, env)}, {expression(b, env)})')
    record = dict(client=build["client"], caller=name, input_sha256=build["input_sha256"], spans=spans,
                  sha256={k: sha256(v) for k, v in parts.items()}, proposal=cmd, text_sha256=sha256(text))
    return parts, ast, record


def prefix(i, build, row):
    windows = build["abi"] == "windows"
    target = "windows" if windows and build["client"].startswith("clang") else "mingw" if windows else "linux"
    parts, ast, record = reading(build, row["caller"], target)
    lines = [bytes.fromhex(s["hex"]) for s in row["lines"]]
    require(b"".join(lines) == bytes.fromhex(row["prefix"]), "wrong prefix split")
    code = ",\n        ".join("Frame::line(" + literal(b) + ").get(Triv)" for b in lines)
    decl = "\n\n".join(source_text(k, v) for k, v in parts.items())
    aliases = ", ".join("Expanded::" + k for k in parts if k.startswith("alias"))
    extra = "⟨Refl(), Refl()⟩" if windows else "()"
    record.update(scope=f"Caller{i}", instructions=[line.hex() for line in lines])
    return f"""namespace C::Object::Scalar::Forward::Caller{i} {{
{decl}

    fn source → Source::Scalar::UnitText {{
        Source::Scalar::UnitText::mk([{aliases}], Expanded::declaration, Expanded::body)
    }}

    fn caller → Source::Scalar::Caller {{ {ast} }}

    theorem parsed: source.read() = Some(caller) {{ Refl() }}

    theorem defined: Arguments(caller) {{ Arguments::mk(λ x y => by bv_decide, λ x y => by bv_decide) }}

    fn abi → Target {{ Target::{build["abi"]} }}

    fn features → List<Feature> {{ [Feature::cmov] }}

    fn code → Code {{ [
        {code},
    ] }}

    theorem decoded: Code::RightWith(features, code) {{ Code::encoded(features, code, Refl()) }}

    theorem starts: Prefix(abi, caller, code, features) {{
        Prefix::mk(defined, decoded, λ own v p =>
            Program::run(own := own, base := v.rip, lines := code, p, [],
                Sent(abi, caller, code.bytes().length(), v), 0, v, Linear::plus_zero(v.rip).symm, λ us =>
                    Sent::mk(by bv_decide, Refl(), Refl(), Refl(), Refl(), Refl(), Refl(), {extra},
                        by bv_decide, by bv_decide)))
    }}
}}""", record


def connection(i, scope, row, callee):
    item = row["theorem"].removesuffix("::accepted")
    unit = item.split("::")[0]
    cpu = "λ _ f => f" if callee["machine"]["cmov"] else "λ _ f => impossible_ft(f)"
    return f"""namespace C::Object::Scalar::Forward::Run{i} {{
    fn path → Path {{
        Path::mk({scope}::abi, {row["entry"]}, {scope}::code, {scope}::features, Route{i}::site)
    }}

    theorem input: Connected({scope}::source, {scope}::caller, {item}::definition) {{
        Connected::mk({scope}::parsed, Refl(), Refl(), Refl())
    }}

    theorem placed: Placed(path.image()) {{
        Placed::mk(Refl(), Refl(), le_of_leb(Refl()), le_of_leb(Refl()))
    }}

    theorem checked: Checked(path, {scope}::source, {scope}::caller, {item}::input, {item}::definition) {{
        Checked::mk(input, {scope}::starts, Refl(), placed, {unit}::object, {item}::code,
            {item}::features, Route{i}::linked, {cpu})
    }}
}}"""


def criterion(scope, name):
    value = {"bounded": "true",
             "one_extra": "! (x.eq_bit(2147483648) && (2147483648: u32).unsigned_lt_bit(y))"}[name]
    return f"""namespace C::Object::Scalar::Forward::{scope} {{
    fn agrees(x, y: u32) → Bool {{ {value} }}

    theorem condition(x, y: u32):
        Gate::tree.evaluate(Gate::input.mode, caller.a(x, y).bits, caller.b(x, y).bits).truth() = agrees(x, y)
    {{
        by bv_decide
    }}
}}"""


def pairing(i, a, b, scope, old, new, j):
    return f"""namespace C::Object::Scalar::Forward::Pair{i} {{
    theorem answers: Comparison(Run{a}::path, Run{b}::path, {scope}::caller,
        {old}::input, {new}::input, {scope}::agrees)
    {{
        compare(Run{a}::checked, Run{b}::checked, Refl(), {old}::total, {new}::total, Change{j}::exhaustive,
            {scope}::agrees, {scope}::condition)
    }}
}}"""


def compose(provider, calls, clients):
    """Use the recorded order of sites that the linked proof just checked."""
    from linked_image import Image

    require(calls["condition"] == provider["condition"] and calls["condition"]["exact"],
            "need an exact condition for comparing the two callers")
    terms, parsed, runs, pairs = [], [], [], []
    definitions = {f["theorem"]: f for unit in provider["units"] for f in unit["functions"]}
    ids = {(p["before"], p["after"]): j for j, p in enumerate(provider["replacements"])}
    seen = {}
    builds = {row["client"]: row for row in clients}
    for image in calls["images"]:
        build = builds[image["client"]]
        file = Image(Path(image["image"]), "linux" if build["abi"] == "sysv" else "windows")
        require(file.identity()["sha256"] == image["sha256"], "changed executable")
        for site in image["sites"]:
            i = len(runs)
            name = site["caller"]
            pc, stop = site["entry"], site["pc"]
            pre = bytes.fromhex(site["prefix"])
            require(site["linked"] == f"C::Object::Scalar::Route{i}::linked" and pc == file.address(name)
                    and stop == pc + len(pre) and file.block(pc, len(pre), b"CODE") == (site["entry_offset"], pre),
                    "wrong prefix or jump site")
            key = (image["client"], name, pre)
            if key not in seen:
                text, facts = prefix(len(parsed), build, site)
                scope = facts["scope"]
                parsed.append(facts)
                terms += [text, criterion(scope, name)]
                seen[key] = scope
            scope = seen[key]
            terms.append(connection(i, scope, site, definitions[site["theorem"]]))
            runs.append(dict(client=image["client"], caller=name, image_sha256=image["sha256"], scope=scope,
                             entry=pc, pc=stop, provider=site["theorem"], linked=site["linked"],
                             theorem=f"C::Object::Scalar::Forward::Run{i}::checked"))
    for a, old in enumerate(runs):
        for b, new in enumerate(runs):
            key = old["provider"], new["provider"]
            if key in ids and old["caller"] == new["caller"]:
                left, right = (x.removesuffix("::accepted") for x in key)
                i = len(pairs)
                terms.append(pairing(i, a, b, old["scope"], left, right, ids[key]))
                pairs.append(dict(before=a, after=b, caller=old["caller"], comparison=ids[key],
                                  theorem=f"C::Object::Scalar::Forward::Pair{i}::answers"))
    require(pairs and {r[k] for k in ("before", "after") for r in pairs} == set(range(len(runs))),
            "a linked caller has no comparison")
    return "\n\n".join(terms), dict(parsed=parsed, runs=runs, pairs=pairs)


def prove(folder, clients, out):
    """Replay the linked proof together with the caller entry and both comparisons."""
    from k1 import check, heather, verify_replay
    from scalar_link import load

    _, digest = load(folder)
    data = (clients / "calls.json").read_bytes()
    calls = json.loads(data)
    verify_replay(clients, "calls", calls["proof"])
    builds = (clients / "clients.json").read_bytes()
    saved = json.loads(builds)
    require(calls["receipt_sha256"] == saved["receipt_sha256"] == digest, "links from different objects")
    provider = json.loads((folder / "receipt.json").read_bytes())
    terms, record = compose(provider, calls, saved["clients"])
    out.mkdir(parents=True)
    proof = out / "forward.hthr"
    wire = proof.with_suffix(".k1")
    proof.write_text(HEADER + (clients / "calls.hthr").read_text() + "\n" + terms + "\n")
    heather("fmt", "--write", "--quiet", proof, seconds=600)
    result = check(proof, wire=wire, seconds=1800, arena_fuel=3_000_000_000)
    result.update(certificate_sha256=sha256(proof.read_bytes()), wire_sha256=sha256(wire.read_bytes()))
    record.update(receipt_sha256=digest, calls_sha256=sha256(data), clients_sha256=sha256(builds), proof=result)
    (out / "receipt.json").write_text(json.dumps(record, indent=2) + "\n")
    print(len(record["runs"]), "caller paths through RET,", len(record["pairs"]), "pairs of full calls", flush=True)


def controls(clients, out):
    """Hold the proposed caller fixed while changing the declaration, C or linked instructions."""
    from field_checks import refuses
    from k1 import check
    from scalar_proof import IMPORTS

    out.mkdir(parents=True)
    data = json.loads((clients / "clients.json").read_bytes())
    build = data["clients"][0]
    bounded, other = data["links"][0]["sites"]
    require(bounded["caller"] == "bounded" and other["caller"] == "one_extra", "expected the two callers")
    src = HEADER + IMPORTS + prefix(0, build, bounded)[0] + "\n"
    path = out / "positive.hthr"
    path.write_text(src)
    check(path, seconds=600)
    changed = src.replace("int in_range(int32_t", "unsigned in_range(int32_t")
    refuses(out / "declaration.hthr", changed, "parsed")
    changed = src.replace("2147483648u", "2147483649u")
    refuses(out / "expression.hthr", changed, "parsed")
    swapped = dict(bounded, prefix=other["prefix"], lines=other["lines"])
    changed = HEADER + IMPORTS + prefix(0, build, swapped)[0] + "\n"
    refuses(out / "instructions.hthr", changed, "starts", marker="bv_decide: the goal can be false")
    print("Refused a changed prototype, length cap and linked instruction sequence", flush=True)
