"""Use four flag proofs together, including the two platform differences."""

import re

from field_checks import refuses
from k1 import check, heather, require
from read import sha256

DIFFERENCES = {
    "uv_is_active": ("(x & 5) == 5", 5),
    "uv_udp_using_recvmmsg": ("(x & 0x04000000) == 0x04000000", 0x04000008),
}


def side(out, role, info, folder):
    # Put the declarations in distinct namespaces. Even the two build
    # directories with the same CMake indices must have their own proofs.
    report = (folder / "flags.hthr").read_bytes()
    require(sha256(report) == info["proof_sha256"], "a proof changed")
    text, count = re.subn(r"^namespace C::Object::Flag::Unit", "namespace C::Object::Flag::" + role + "::Unit",
                          report.decode(), flags=re.M)
    require(count, "missing declarations")
    dest = out / (role + ".hthr")
    dest.write_text(text)
    return sha256(dest.read_bytes())


def function(role, name, d):
    target = "windows" if role.startswith("windows") else "sysv"
    theorem = d["functions"][name]["theorem"]
    require(re.fullmatch(r"Unit[0-9]+::Entry[0-9]+::accepted", theorem), "invalid theorem path")
    key = f'{role}::{theorem}'
    # The checker infers the file, input and operation from the actual
    # proof. The name and ABI given here have to agree with it.
    if "constant" in d["functions"][name]:
        value = f'independent(Target::{target}, b"{name}", {key}, x)'
    else:
        value = f'value(Target::{target}, b"{name}", {key}, Refl(), x)'
    return f"    fn {role}_result(x: u32) → u32 {{ {value} }}"


def pair(name, sources):
    definitions = "\n\n".join(function(k, name, info) for k, info in sources.items())
    cond = DIFFERENCES.get(name, ("false", None))[0]
    return f"""namespace C::Object::Flag::Comparison::{name} {{
{definitions}

    theorem linux(x: u32): linux_gcc_result(x) = linux_clang_result(x) {{ by bv_decide }}
    theorem windows(x: u32): windows_gcc_result(x) = windows_clang_result(x) {{ by bv_decide }}
    theorem targets(x: u32): linux_gcc_result(x) - windows_gcc_result(x) = (if {cond} {{ 1 }} else {{ 0 }}) {{
        by bv_decide
    }}
}}"""


def compare(out, sources, folders, negative=False):
    inputs = {role: side(out, role, sources[role], folder) for role, folder in folders.items()}
    items = list(sources["linux_gcc"]["functions"])
    imports = "import examples::c::flags::result;\n" + "".join("import self::" + r + ";\n" for r in folders)
    path = out / "compare.hthr"
    wire = path.with_suffix(".k1")
    path.write_text(imports + "\n" + "\n\n".join(pair(name, sources) for name in items) + "\n")
    heather("fmt", "--write", "--quiet", path, seconds=600)
    report = check(path, wire=wire, seconds=3200, arena_fuel=3_000_000_000)
    if negative:
        for name, (_, value) in DIFFERENCES.items():
            ns = "C::Object::Flag::Comparison::" + name + "::"
            wrong = f"theorem wrong: {ns}linux_gcc_result({value}) = {ns}windows_gcc_result({value}) {{ Refl() }}"
            refuses(out / ("wrong_" + name + ".hthr"), "import self::compare;\n\n" + wrong + "\n", "wrong")
            print("Refused equal results for", name, "at", hex(value))
    return {**report, "files": inputs, "sha256": sha256(path.read_bytes()), "wire_sha256": sha256(wire.read_bytes())}
