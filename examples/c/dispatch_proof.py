"""Join parsing, dispatch, table access and return proofs for each compiler."""

from check import bytes_term, literal
from dispatch_client import client
from dispatch_coff import checks
from dispatch_route import route
from dispatch_source import MAIN, plan, source
from dispatch_paths import IMPORTS as BRANCHES, control, program, direct_path
from dispatch_exits import decoding, exits
from dispatch_grid import grid
from dispatch_mask import masks
from k1 import require

IMPORTS = BRANCHES + """import examples::c::dispatch::read;
import examples::c::dispatch::compare;
import examples::c::dispatch::chunks;
import examples::c::dispatch::shifted;
import x86::Thread::Image;
"""


def search(data):
    windows = data["windows"]
    body = data["main"]
    pieces = [exits(data)]
    areas, valid = [], []
    for i, w in enumerate(windows):
        if w.get("bitset"):
            pieces.append(masks(w, body))
            areas.append("Region::mask(Mask::group)")
            valid.append("ViaBits::mk(Refl(), Refl(), Mask::shifts)")
        else:
            pieces.append(grid(i, w))
            areas.append(f"Region::array(Array{i}::table)")
            valid.append(f"ViaTable::mk(Array{i}::valid, Array{i}::reaches)")
    terms = "".join(f"({h},\n            " for h in valid) + "()" + ")" * len(valid)
    pieces.append(f"""    fn regions → List<Region> {{ [{', '.join(areas)}] }}

    theorem agreement: plan.Agrees(reference) {{ Plan::Agrees::mk(Refl(), Refl()) }}

    theorem complete: Search(code, reference, plan, regions) {{
        Search::mk(agreement, Refl(),
            {terms}, dispatch)
    }}""")
    return "\n\n".join(pieces)


def body(label, name, item):
    raw = literal(bytes.fromhex(item["code"]))
    return f"""    fn {label} → Body {{ Body::mk({item["pc"]}, {raw}, {name}features, {name}code) }}

    theorem checked_{label}: {label}.Checked() {{
        Body::Checked::mk({name}decoded, Refl(), λ own pc pg =>
            Program::begins(own := own, base := pc, lines := {name}code, pg, ()))
    }}"""


def certificate(compiler):
    return f"""    fn pair → Pair {{ Pair::mk(generalBody, writeBody, Write::distance, plan, regions) }}

    theorem accepted: Proof(Source::Dispatch::{compiler}::file, Source::Dispatch::Cases::program, pair) {{
        Proof::mk(Source::Dispatch::{compiler}::parsed, checked_generalBody, checked_writeBody, Refl(),
            complete, Write::forwards)
    }}"""


def exchange(i, a, b):
    def invocation(c):
        return (f"Invocation::mk(Source::Dispatch::{c}::file, {c}::Client::mapped, "
                f"{c}::pair, {c}::Client::call{i})")

    require(a["name"] == b["name"] and 0 <= a["within"] == b["within"],
            "relinked client used a different name or site")
    f = "Function::general" if a["name"] == MAIN else "Function::write"
    return f"""    fn before{i} → Invocation {{ {invocation("Gcc")} }}

    fn after{i} → Invocation {{ {invocation("Clang")} }}

    theorem changed{i}: Exchange(before{i}, after{i}, {f}) {{
        exchange(before{i}, after{i}, {f}, shared, Gcc::Client::test{i}, Clang::Client::test{i})
    }}

    theorem relinked{i}: Relink(clientObject, Gcc::Input::object, Clang::Input::object,
        {a["within"]}, {a["main"]}, {b["main"]}, Source::Dispatch::Cases::program, {f}, before{i}, after{i})
    {{
        Relink::mk(Rel32::Bound::mk(Refl(), Refl(), Refl()), Rel32::Bound::mk(Refl(), Refl(), Refl()),
            Gcc::Client::link{i}, Clang::Client::link{i}, changed{i})
    }}"""


def modules(inputs, caller):
    left, right = [record["switch"] for record, _, _ in inputs]
    require(all(left[k] == right[k] for k in ("entries", "overrides", "default")),
            "the two expansions did not give the same switch")
    require([record["label"] for record, _, _ in inputs] == ["Gcc", "Clang"], "expected GCC then Clang")
    result = {"inputs": IMPORTS + "\n" + plan("Cases", left) + "\n"}
    common = IMPORTS + "import self::inputs;\n"
    imports = common
    for record, expansion, obj in inputs:
        label, data = record["label"], record["image"]
        name = label.lower()
        previous = "inputs"

        def emit(filename, *blocks, preamble=""):
            nonlocal previous
            result[filename] = "\n\n".join([
                IMPORTS + f"export import self::{previous};", preamble,
                f"namespace C::Object::Dispatch::{label} {{", *blocks, "}\n"])
            previous = filename

        states, paths = direct_path(data)
        emit(name + "_code", "    fn reference → Source::Dispatch::Table { Source::Dispatch::Cases::main }",
             control(data, record["switch"]), program(data["main"]), decoding(data["main"]), states,
             preamble=source(label, "Cases", expansion, record["switch"]))
        # Each group of path proofs can be elaborated and cached independently.
        for start in range(0, len(paths), 16):
            emit(f"{name}_path{start}", *paths[start:start+16])
        emit(name, search(data), route(data), body("generalBody", "", data["main"]),
             body("writeBody", "Write::", data["caller"]), certificate(label))
        emit(name + "_object", checks(label, data, obj, record["link"]), client(label, data, record["sites"]))
        imports += f"import self::{name}_object;\n"
    pairs = [bytes_term("clientObject", caller)]
    for i, (a, b) in enumerate(zip(*(r["sites"] for r, _, _ in inputs), strict=True)):
        pairs.append(exchange(i, a, b))
    result["comparison"] = imports + """import examples::c::dispatch::relink;

namespace C::Object::Dispatch {
    theorem shared: SameSource(Source::Dispatch::Gcc::file, Source::Dispatch::Clang::file) {
        same_source(Gcc::accepted, Clang::accepted)
    }

""" + "\n\n".join(pairs) + "\n}\n"
    return result
