"""Exercise semantic and address checks independently of decoding."""

from copy import deepcopy

from field_checks import refuses
from grow_proof import IMPORTS, fields, proposal
from k1 import require


def shift(row, address, at, i):
    raw = bytearray.fromhex(row[address])
    delta = row["relative"][i] if address == "body" else row["slot"]
    require(raw[at:at + 4] == delta.to_bytes(4, "little"), "unexpected relative operand")
    raw[at:at + 4] = (delta - 8).to_bytes(4, "little")
    row[address] = raw.hex()
    if address == "body":
        row["relative"][i] -= 8
    else:
        row["slot"] -= 8


def controls(folder, original):
    folder.mkdir()
    prefix = IMPORTS + "\nnamespace C::Store::Dynamic::Bank::Machine::Grow::Changed {\n"
    # A valid branch to the wrong allocator slot. Keep the description
    # in sync with the edited instruction.
    wrapper = deepcopy(original)
    require(wrapper["library"] == "gcc", "expected GCC wrapper")
    shift(wrapper, "head", 7, None)
    head = fields(wrapper).split("    theorem wrapper:")[0]
    refuses(folder / "table.hthr", prefix + head + """
    theorem quoted: route.prefix().bytes() = q.head { Refl() }

    theorem decoded: Code::AllRight(route.prefix()) {
        Code::decoded(route.prefix(), Refl(), λ _ _ => Refl(), λ _ _ => Refl())
    }

    theorem offset: route.slot(bv(q.wrapper, 64)) = bv(q.allocator, 64) + bv(8, 64) { Refl() }
}
""", "offset", "route.slot")
    # The load should pick the spare block. Moving back one field
    # selects the current front instead.
    body = deepcopy(original)
    shift(body, "body", 50, 1)
    refuses(folder / "spare.hthr", prefix + fields(body) + "\n" + proposal(body) + """
    theorem quoted: plan.gcc().bytes() = q.body { Refl() }

    theorem decoded: Code::RightWith([Feature::cmov], plan.gcc()) {
        Code::encoded([Feature::cmov], plan.gcc(), Refl())
    }

    theorem offset: plan.next(bv(q.callback, 64)) = bv(q.storage, 64) + bv(16, 64) { Refl() }
}
""", "offset", "plan.next")
    # A much weaker size check would be enough to prove this false
    # claim if the nonzero high bits had disappeared before checking.
    refuses(folder / "width.hthr", prefix + """
    theorem in_range: fits(4294967297) = true { Refl() }
}
""", "in_range", "fits")
    print("Refused wrong callback, front instead of spare and a narrowed request", flush=True)
    return ["table", "spare", "width"]
