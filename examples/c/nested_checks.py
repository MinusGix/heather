"""Negative claims that still use well-formed x86 instructions."""

from copy import deepcopy

from field_checks import refuses
from grow_proof import IMPORTS, fields
from k1 import require
from nested_proof import provider


def controls(folder, rows):
    folder.mkdir()
    start = IMPORTS + "\nimport examples::c::nested::link;\n"
    source = "namespace C::Store::Dynamic::Bank::Machine::Grow::Nested"
    bad = deepcopy(rows[0])
    code = bytearray.fromhex(bad["body"])
    delta = bad["call"]
    require(code[57] == 0xe8 and code[58:62] == delta.to_bytes(4, "little"), "unexpected call")
    # The changed call is one byte into the provider. Update the plan
    # along with it, so byte equality and decoding both succeed.
    bad["call"] += 1
    code[58:62] = bad["call"].to_bytes(4, "little")
    bad["body"] = code.hex()
    body = fields(bad) + "\n\n" + provider(bad)
    refuses(folder / "landing.hthr", start + source + "::Redirect {\n" + body + """
    theorem quoted: external.clang().bytes() = q.body { Refl() }

    theorem decoded: Code::RightWith([Feature::cmov], external.clang()) {
        Code::encoded([Feature::cmov], external.clang(), Refl())
    }

    theorem landing: external.target(bv(q.callback, 64)) = bv(provider.address, 64) { Refl() }
}
""", "landing", "external.target")
    # Swap the proposed provider without changing its actual code.
    wrong = dict(rows[1], version="loop")
    require(rows[1]["version"] == "repeated", "expected rep movsb")
    refuses(folder / "provider.hthr", start + source + "::Different {\n" + provider(wrong) + """
    theorem implementation: provider.routine.code().bytes() = provider.body { Refl() }
}
""", "implementation", "provider.body")
    refuses(folder / "length.hthr", start + source + "::Count {\n" + """
    theorem too_long: amount(17, 9) = 17 { Refl() }
}
""", "too_long", "amount")
    print("Refused a shifted CALL, swapped copy routines and reading past the old allocation", flush=True)
    return ["landing", "provider", "length"]
