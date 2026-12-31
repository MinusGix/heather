"""Demand a diagnostic at each altered registration proof, after checking the original."""

from field_checks import refuses, theorem_lines
from k1 import require
from owner_linked import SITE
from owner_setup import assembly, headers


def corrupt(pair):
    name = pair["name"]
    program = pair["programs"]["original"]
    linux = program["async_init"]["abi"] == "sysv"
    text = headers([pair]) + assembly(pair, "original")
    namespace = f"C::Object::Work::Observed::{name}::Before"
    names = []
    parts = [text]

    def begin(space):
        parts.append(f"namespace {namespace}::{space} {{")

    def change(goal, label, before, after):
        # Preserve exactly the proof and change just one proposed parameter.
        marker = f"    theorem {goal}"
        span = theorem_lines(text, goal)
        start = text.count("\n", 0, text.index(marker))
        proof = "\n".join(text.splitlines()[start:span.stop - 1])
        require(proof.startswith(marker), f"missing proof of {goal}")
        content = proof[len(marker):]
        require(before in content and before != after, (goal, before, label))
        altered = "wrong_" + label
        parts.append(f"    theorem {altered}" + content.replace(before, after))
        names.append(altered)

    begin("Parent")
    change("to_init", "name", SITE + ".reg.init", 'b"uv_async_send"')
    change("to_init", "site", "sender.next", "sender.next + 1")
    change("to_init", "destination", "sender.delta", "sender.delta + 1")
    parts.append("""    fn other → Sender { sender with { work = sender.work + 1 } }
    fn shifted → Sender { sender with { at = sender.at + 1 } }
    fn register → Sender { sender with { owner = λ v => v.gpr.rax } }
""")
    change("delivery", "function", "Delivery(sender,", "Delivery(other,")
    change("delivery", "lea", "Delivery(sender,", "Delivery(shifted,")
    change("send", "owner", "sender", "register")
    parts.append("}")
    begin("Async")
    parts.append("""    fn moved → Source::Owner::Layout { layout with { saved = layout.saved + 8 } }
    fn broken → Initializer { init with { next = init.next + 1 } }
    fn conflict → Source::Owner::Layout { layout with { write = 16 } }
""")
    change("save", "callback", "layout", "moved")
    change("save", "limit", "Written(init,", "Written(broken,")
    change("geometry", "overlap", "layout", "conflict")
    parts.append("}")
    if linux:
        begin("Start")
        for edge, target in (("event", "eventfd"), ("io", "uv__io_init_start")):
            change(edge, edge + "_name", f'b"{target}"', 'b"uv__close"')
            for parameter in ("next", "delta", "dest", "symbol", "index"):
                field = f"watch.{edge}"
                other = f"{edge}_{parameter}"
                parts.append(f"    fn {other} → Reloc::Edge {{ {field} with {{ {parameter} = {field}.{parameter} + 1 }} }}")
                change(edge, other, field, other)
        parts.append("""    fn reversed(v,w,u: View) → Sort {
        Linux::Failed(watch.error,v,w,u) ∨ (Linux::result(w).sign_bit() = true ∧ u = good(v,w,u))
    }

    fn swapped → Linux::Watch { watch with { close = watch.error } }
""")
        change("errno", "sign", "passed(v,w)", "reversed(v,w)")
        change("finish", "close", "Linux::Check(watch,", "Linux::Check(swapped,")
        parts.append("}")
    return names, "\n".join(parts) + "\n"


def controls(folder, pairs):
    folder.mkdir()
    rejected = {}
    for p in pairs:
        # One proof per caller/initializer build suffices here. The callback
        # edits and the other combinations have their own tests.
        if not p["name"].endswith("Gcc"):
            continue
        names, text = corrupt(p)
        refuses(folder / (p["name"] + ".hthr"), text, names)
        rejected[p["name"]] = names
        print(p["name"], "rejected", len(names), "registration changes", flush=True)
    require(rejected, "no registration controls")
    return rejected
