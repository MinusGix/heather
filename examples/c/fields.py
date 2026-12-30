"""Propose direct member reads and address calculations across one compilation.

The field type and layout are observations. Heather checks the actual C
definition, the observed bounds, the symbol, bytes, decoding and execution.
Group the leaves from a single object to share its proof dependencies.
"""

from pathlib import Path
import re
import subprocess

from accessors import ID, observations
from check import bytes_term
from k1 import check
from leaves import definition, offsets
from object_tables import directory, leaf
from read import Unsupported, sha256, source_text


GET = re.compile(rb"(?P<const>const\s+)?(?P<result>" + ID + rb")(?P<sep>\s*\*\s*|\s+)(?P<name>" + ID +
                 rb")\s*\(\s*(?P<readonly>const\s+)?(?P<record>" + ID + rb")\s*\*\s*(?P<arg>" + ID +
                 rb")\s*\)\s*\{\s*return\b\s*(?P<address>&)?\s*(?P=arg)\s*->\s*(?P<field>" + ID +
                 rb")\s*;\s*\}")
WIDTH = 7


def candidates(unit, expanded):
    if "unavailable" in unit:
        return
    index = offsets(unit, expanded, (GET,)) if "gcc_info" in unit else {}
    for i, fn in enumerate(unit["definitions"]):
        if "certificate" in fn or "attempt" in fn or not fn["symbol"] or fn["symbol"]["binding"] != "T":
            continue
        loc = definition(fn, index)
        if not loc:
            continue
        data = expanded[slice(*loc)]
        m = GET.fullmatch(data)
        if not m or m["name"].decode() != fn["function"]:
            continue
        # The first-field pair rule, when enabled, has priority. This rule
        # also accepts individual getters, but never looks for a setter.
        detail = fn["attempt"] = {"rule": "field", "definition": loc, "definition_sha256": sha256(data)}
        pointer = b"*" in m["sep"]
        if m["address"] and not pointer or m["const"] and not pointer:
            detail["outside"] = "expected an explicit pointer result"
            continue
        aliases = list(re.finditer(rb"\btypedef\s+struct\s+" + ID + rb"\s+" + m["record"] + rb"\s*;", expanded))
        if len(aliases) != 1:
            detail["outside"] = "expected one typedef for a named struct"
            continue
        info = {k: m[k].decode() for k in ("name", "record", "field", "result")}
        info.update(const=bool(m["const"]), readonly=bool(m["readonly"]), address=bool(m["address"]),
                    pointer=pointer, alias=aliases[0].span())
        detail["selection"] = info
        yield i, fn, info


def query(info):
    """Require compatible pointer-to-member types to reject volatile or atomic reads."""
    rec, name, field = (info[k] for k in ("record", "name", "field"))
    prefix = "const " if info["const"] else ""
    source = ("const " if info["readonly"] else "") + rec
    ty = prefix + info["result"] + (" *" if info["pointer"] else "")
    member = f"((({rec} *)0)->{field})"
    expression = ("&" if info["address"] else "") + member
    if info["address"]:
        compatible = f"__builtin_types_compatible_p(__typeof__({expression}), {ty})"
        kind = "4"
    else:
        compatible = f"__builtin_types_compatible_p(__typeof__(&{member}), {ty} *)"
        kind = "3" if info["pointer"] else (
            f"_Generic({expression}, int: 1, unsigned: 2, long: 1, unsigned long: 2,"
            " long long: 1, unsigned long long: 2, unsigned char: 2, default: 0)")
    function = f"__builtin_types_compatible_p(__typeof__(&{name}), {ty} (*)({source} *))"
    return f"""
    sizeof({rec}), _Alignof({rec}), __builtin_offsetof({rec}, {field}),
    sizeof({member}), _Alignof(__typeof__({member})),
    ({compatible} && {function}) ? {kind} : 0, sizeof({ty}),"""


def measure(dest, unit, expanded, rows):
    queries = "".join(query(info) for _, _, info in rows)
    data = f"""
_Static_assert((unsigned char)-1 == 255 && sizeof(void *) == 8, "target");
__attribute__((used, aligned(8), section(".hprobe")))
const unsigned long long heather_member_probe[] = {{{queries}
}};
""".encode()
    return observations(dest, unit, expanded, data, WIDTH * len(rows))


def operation(info, values):
    size, align, off, extent, alignment, tag, width = values
    if not (0 < alignment <= align and extent > 0 and off + extent <= size and off < 2**31
            and off % alignment == size % align == align % alignment == 0):
        raise Unsupported("field is outside the natural alignment and size rules")
    if info["address"] and tag == 4 and width == 8:
        return "address"
    if extent != width or alignment != width:
        raise Unsupported("expected a full, naturally aligned member of the result type")
    if info["pointer"] and tag == 3 and width == 8:
        return "pointer"
    if tag == 2 and width == 1 and not info["pointer"]:
        return "uchar"
    if tag in (1, 2) and width in (4, 8) and not info["pointer"]:
        return f"word{8 * width}({str(tag == 1).lower()})"
    raise Unsupported("expected compatible member and return types")


def code_length(values):
    # ModRM and RET add one byte each. A dword uses 8b, a byte 0f b6,
    # and a qword or address uses a REX prefix followed by 8b or 8d.
    _, _, off, _, _, _, width = values
    return 3 + int(width != 4) + (0 if off == 0 else 1 if off < 128 else 4)


def declarations(fn, info, expanded):
    detail = fn["attempt"]
    values = detail["values"]
    size, align, off, extent, alignment, _, _ = values
    kind = operation(info, values)
    needed = 0 if info["address"] else values[6]
    alias = expanded[slice(*info["alias"])]
    data = expanded[slice(*detail["definition"])]
    names = ", ".join(f'b"{info[k]}"' for k in ("name", "record", "field", "result"))
    qualifiers = ", ".join(str(info[k]).lower() for k in ("const", "readonly"))
    return f"""{source_text("declaration", alias)}

{source_text("body", data)}

    fn input → Field::Input {{ Field::Input::mk(Expanded::declaration, Expanded::body) }}

    fn spec → Field::Definition {{
        Field::Definition::mk({names}, {qualifiers}, Field::Kind::{kind})
    }}

    fn selected → Field::Selection(spec.kind) {{
        Field::Selection::mk({size}, {align}, {off}, {extent}, {alignment},
            by omega, by omega, {{ have h: {needed} <= {extent} := by omega; h }})
    }}"""


def item(i, fn, info, expanded, namespace="MemberProof"):
    values = fn["attempt"]["values"]
    return f"""
namespace C::{namespace}::item{i} {{
{declarations(fn, info, expanded)}

{leaf(info['name'], fn["symbol"]["offset"], "Field::code(spec.kind.op(), abi, selected.offset).bytes()")}

    theorem length_checked: instructions.len() = {code_length(values)} {{ Refl() }}

    theorem checked: Field::Certificate(object, abi, input, spec, selected, {values}) {{
        Field::Certificate::mk(Refl(), Refl(), present,
            Code::encoded([], Field::code(spec.kind.op(), abi, selected.offset), Refl()))
    }}
}}
"""


IMPORTS = """// Generated by examples/c/audit.py --prove-fields.
import examples::c::field::file;
import std::core::option;
import std::data::list::list;
import std::data::list::window;
import x86::Thread::Encoded;
"""


def bodies(target, file, terms, namespace="MemberProof"):
    abi = "sysv" if target == "linux" else "windows"
    return f"""
namespace C::{namespace} {{
    fn abi → Object::Target {{ Object::Target::{abi} }}

{bytes_term("object", file)}

{directory(target, file)}
}}
""" + "".join(terms)


def certify(dest, target, file, group):
    """Share one object literal, but isolate failures so unrelated leaves keep their verdicts."""
    source, wire = dest / "proof.hthr", dest / "proof.k1"
    try:
        source.write_text(IMPORTS + bodies(target, file, [term for _, _, term in group]))
    except Unsupported as exc:
        for _, fn, _ in group:
            fn["attempt"]["outside"] = str(exc)
        return
    try:
        report = check(source, wire=wire, seconds=1200, arena_fuel=2_000_000_000)
    except (subprocess.CalledProcessError, RuntimeError) as exc:
        if len(group) == 1:
            fn = group[0][1]
            message = str(exc) + "\n" + (getattr(exc, "stdout", None) or "")[:2000]
            fn["attempt"].update(proof=str(source), unchecked=message)
            return
        half = len(group) // 2
        for key, part in [("left", group[:half]), ("right", group[half:])]:
            (dest / key).mkdir()
            certify(dest / key, target, file, part)
        return
    digest = sha256(wire.read_bytes())
    for i, fn, _ in group:
        detail = fn["attempt"]
        detail["proof"] = str(source)
        fn["certificate"] = {"kind": "field body", "theorem": f"C::MemberProof::item{i}::checked",
                             "contract": "C::Field::Certificate::get", "code_bytes": code_length(detail["values"]),
                             "verification": report, "wire_sha256": digest}


def prove(out, unit, expanded):
    rows = list(candidates(unit, expanded))
    if not rows:
        return
    dest = out / f"{unit['entry']}-fields"
    dest.mkdir(parents=True)
    try:
        file = Path(unit["object"]).read_bytes()
        if sha256(file) != unit["object_sha256"]:
            raise Unsupported("object changed since inventory")
        (dest / "unit.i").write_bytes(expanded)
        (dest / ("unit.o" if unit["profile"] == "linux" else "unit.obj")).write_bytes(file)
        probe = measure(dest, unit, expanded, rows)
    except (ValueError, subprocess.TimeoutExpired) as error:
        for _, fn, _ in rows:
            fn["attempt"]["outside"] = str(error)
        return
    unit["field_probe"] = {**probe, "path": str(dest)}
    group = []
    for pos, (i, fn, info) in enumerate(rows):
        fn["attempt"].update(probe_row=pos, values=probe["values"][WIDTH * pos:WIDTH * (pos + 1)])
        try:
            group.append((i, fn, item(i, fn, info, expanded)))
        except Unsupported as error:
            fn["attempt"]["outside"] = str(error)
    if group:
        certify(dest, unit["profile"], file, group)
