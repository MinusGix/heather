"""False claims about the same shutdown paths, relocations and sources."""

from field_checks import refuses
from k1 import require
from lift_libuv import digest
import owner_linked
import submit_assembly as front
import threadpool_assembly as asm
import threadpool_exit as ex


def transfers(bad, scope, instruction, name, other):
    route = scope + "::route"
    kind = scope.lower()
    raw = bytes.fromhex(instruction["bytes"])
    disp = int.from_bytes(raw[1:], "little", signed=True) % 2**64

    def reject(label, reason, r=route, k=kind, target=name, d=disp):
        claim = f'Reloc::External({r}, b"worker", Reloc::Transfer::{k}, b"{target}", {d})'
        bad(kind + "_" + label, claim, f"by c_external({scope}::inside)", reason)

    reject("order", "wrong external function", target=other)
    reject("op", "different unlinked instruction", k="tail" if kind == "call" else "call")
    reject("relocation", "wrong relocation on external transfer", r=f"{route} with {{index={route}.index+1}}")
    reject("destination", "wrong address for external symbol", r=f"{route} with {{dest={route}.dest+1}}")
    reject("offset", "different linked instruction", d=disp ^ 1)


def arguments(bad, row, arg, name, other):
    z, item, _ = ex.argument_data(row, arg, name)
    op = front.relative(z)
    field = front.access(item)
    term = f'by c_bss(b"{name}")'
    bad(name + "_name", f'Reloc::InBss(body,{op},b"{other}",{name},0,{field})',
        f'by c_bss(b"{other}")', "wrong static object or section")
    bad(name + "_index", f'Reloc::InBss(body,{op},b"{name}",{name},0,{field} with {{index={item["index"] + 1}}})',
        term, "wrong field, symbol, offset or section placement")
    bad(name + "_delta", f'Reloc::InBss(body,{op} with {{disp={op}.disp + bv(1,64)}},b"{name}",{name},0,{field})',
        term, "address misses the static object")


def mutations(pair, rows):
    parts = [ex.IMPORTS, "import self::paths;", "import self::shutdown;"]
    tests = {}
    for tag, row in rows.items():
        label = pair + asm.LABELS[tag]
        parts.append(f"namespace C::Object::Pool::{label} {{")

        def bad(key, claim, proof, reason):
            title = "wrong_" + tag + "_" + key
            require(title not in tests, title)
            tests[title] = reason
            parts.append(f"    theorem {title}: {claim} {{ {proof} }}")

        one, two = asm.shutdown(row)
        (a, first), (b, last) = ex.services(tag)
        transfers(bad, "Call", one[-1], first, last)
        transfers(bad, "Tail", two[-1], last, first)
        ret, second = ex.epilogue(two)
        arguments(bad, row, one[0], a, b)
        arguments(bad, row, second, b, a)

        # Keep all instructions and external names. Claim that the
        # pointer passed to one of the services is the path start.
        parts.append("""
    fn false_arg → Work::Argument { Work::Argument::address(Reloc::Relative::mk(0,0,bv(0,64))) }
    fn wrong_first → Work::Handover { path with {leading=path.leading with {arg=false_arg}} }
    fn wrong_last → Work::Handover { path with {trailing=path.trailing with {arg=false_arg}} }
""")
        bad("first", "wrong_first.Calls(paths)",
            "λ own pc z up room us => by c_offer(by c_keep_call(by c_unary(up,room,arg:=by c_argument)))",
            "unexpected address calculation")
        setup, steps = ex.restoration(row, ex.frame(row)[1], ret)
        bad("last", "wrong_last.Jumps(paths)",
            f"λ own pc v z sp up h stay => {{ {setup} λ us => {owner_linked.pair(steps)} }}", "unexpected address calculation")
        opposite = "late" if tag == "original" else "original"
        bad("source", f"example.order = Source::Worker::Monitor::Order::{opposite}", "Refl()", "Refl()")
        parts.append("}")

    return "\n".join(parts) + "\n", tests


def check(pair, tests, reasons):
    # Some Linux symbol-name changes get a diagnostic from K1
    # instead of the elaborator. The positive objects_distinct
    # theorem rules out either wrong name for the same symbol.
    require(set(tests) == set(reasons), f"different negative tests in {pair}")
    for title, reason in tests.items():
        message = reasons[title]
        lookup = pair.startswith("Linux") and title.endswith(("_cond_name", "_mutex_name"))
        require(reason in message or (lookup and message == "K1 rejected declaration"), f"{title}: {message}")


def controls(folder, pair, rows):
    path = folder / "negative.hthr"
    text, tests = mutations(pair, rows)
    messages = refuses(path, text, list(tests), marker="c_external")
    reasons = dict(zip(tests, messages, strict=True))
    check(pair, tests, reasons)
    print("  rejected", len(tests), "false claims", flush=True)
    return dict(sha256=digest(path), reasons=reasons)
