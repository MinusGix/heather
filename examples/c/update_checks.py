"""Check that stale source, layout, stores and getter identities are rejected separately."""

from copy import deepcopy
from pathlib import Path
import re

from field_checks import refuses
from k1 import require
from read import source_text
from update_proof import IMPORTS, pairs, part, setter


def controls(out, builds):
    out.mkdir()
    # Exercise both forms, retaining one proposal per test, so that
    # every rejection is attributable to the intended theorem.
    indexed = [(u, a) for b in builds.values() for u in b["units"] for a in u["assignments"]]
    arg = next(((u, a) for u, a in indexed if a["getters"] and "literal" not in a), None)
    literal = next(((u, a) for u, a in indexed if "literal" in a), None)
    require(arg and literal, "controls require a literal assignment and an argument with a getter")
    unit, row = arg
    raw = Path(unit["expansion"]).read_bytes()
    member = raw[slice(*row["spans"]["member"])]
    claim = setter(unit, raw, deepcopy(row), 0).split("    theorem store_checked:")[0] + "}\n"
    edited = member.replace(row["field"].encode(), b"another_member")
    require(edited != member, "expected a member name")
    wrong = claim.replace(source_text("member", member), source_text("member", edited))
    refuses(out / "field.hthr", IMPORTS + wrong, "source")
    values = row["measurement"]["values"]
    shifted = list(values)
    shifted[2] += 1
    wrong = claim.replace(f"slot.matches({values})", f"slot.matches({shifted})")
    refuses(out / "position.hthr", IMPORTS + wrong, "measured")

    # Update the C and the proposed parse together. Keep the old store.
    unit, row = literal
    expanded = Path(unit["expansion"]).read_bytes()
    body = expanded[slice(*row["spans"]["body"])]
    old = row["literal"]
    new = 0 if old else 1
    replacement = re.sub(rb"=\s*[0-9]+\s*;", f"= {new};".encode(), body)
    require(body != replacement, "expected a literal assignment")
    text = part({**unit, "assignments": [deepcopy(row)]})
    wrong = text.replace(source_text("body", body), source_text("body", replacement))
    wrong = wrong.replace(f"Right::literal({old})", f"Right::literal({new})")
    refuses(out / "old_store.hthr", IMPORTS + wrong, "store_checked", marker="::accepted")

    unit, row = arg
    one = {**unit, "assignments": [deepcopy(row)]}
    info, statement = next(pairs([one]))
    wrong = statement.replace(f'b"{info["getter"]}"', 'b"another_getter"')
    text = IMPORTS + part(one) + "\nnamespace C::Source::Update::Tests {\n" + wrong + "\n}\n"
    refuses(out / "other.hthr", text, info["theorem"].split("::")[-1], marker="::checked")
    print("Rejected a changed field, a different offset, a stale store and a different getter")
