"""Exercise the file-to-file tactic independently of a C compiler."""

from field_checks import refuses
from k1 import check, require
from record_proof import client
from record_text import read

SOURCE = b"""typedef struct Node Node;
struct Node {
    Node *next;
    unsigned int count;
};

void link_nodes(Node *head, Node *tail, unsigned int n) {
    head->next = tail;
    head->count = n;
}
"""

POINTER = ("pointer", "Node")
COUNT = ("unsigned", "uint")
# Each candidate offset and type in this fixture must be derivable
# from SOURCE. The ordinary command gets a proposal from Clang.
PROPOSAL = dict(aliases={"Node": ("record", "Node")}, enums={}, function="link_nodes",
                params=[("head", POINTER), ("tail", POINTER), ("n", COUNT)],
                records={"Node": dict(size=16, align=8, fields=[
                    dict(name="next", at=0, type=POINTER), dict(name="count", at=8, type=COUNT)])})


def change(text):
    return SOURCE[:SOURCE.index(b"    head")] + text + b"\n}\n"


def proof(a, b):
    return client(read(a), read(b), {"lp64": PROPOSAL})[0]


def schedule(tmp):
    cases = [
        ("displaced", "p", "p", "map.at(p) + bv(4, 64)", "4", "true", "different field displacement"),
        ("width", "p", "p", "map.at(p) + bv(8, 64)", "8", "true", "there is no instance"),
        ("direction", "p", "p", "map.at(p) + bv(8, 64)", "4", "false", "there is no instance"),
        ("overlap", "p", "offset(p, 8)", "map.at(p) + bv(8, 64)", "4", "true", "possibly overlapping"),
        ("alias", "q", "p", "map.at(q) + bv(8, 64)", "4", "true", "possibly overlapping"),
    ]
    sections = ["""import examples::c::tactic::emit;
import std::data::list::list;
import x86::Thread::Pieces;

namespace C::Store::Writes::BadOrder {"""]
    for name, base, dst, address, width, up, _ in cases:
        post = f"bump(offset({base}, 8), 4, true)"
        first = f"set(word({dst}, 4, 7))"
        sections.append(f"""
    theorem {name}({{ s: Space }}, map: Object::Transfer::Layout(s), p, q: Address):
        map.Models([{first}, {post}], [
            Object::Effect::Update::adjust({address}, {width}, {up}),
            Object::Effect::Update::write(Object::Effect::Put::mk(map.at({dst}), 4, 7))])
    {{
        by c_schedule([{post}, {first}])
    }}""")
    sections.append("}\n")
    errors = refuses(tmp / "bad_order.hthr", "\n".join(sections), [row[0] for row in cases], marker="c_schedule")
    for row, error in zip(cases, errors, strict=True):
        require(row[-1] in error, error)
    return len(cases)


def linkage(tmp):
    for spelling in (b"static", b"static inline", b"inline static"):
        tag = spelling.decode("ascii").replace(" ", "_")
        src = SOURCE.replace(b"void link_nodes", spelling + b" void link_nodes")
        text = proof(src, src)
        path = tmp / f"{tag}.hthr"
        path.write_text(text)
        check(path)
        # Keep the token stream but lie about the definition in its header.
        claim = text.split("    namespace New {", 1)[0] + "}\n"
        spec = read(src).header.spec
        wrong = claim.replace("FunctionSpec::" + spec, "FunctionSpec::ordinary")
        errors = refuses(tmp / f"wrong_{tag}.hthr", wrong, "parsed", marker="c_record")
        require("different declarations, signature or body" in errors[0], errors)
    return 3


def exercise(tmp):
    edit = change(b"head->count = n; (head)->next = (tail);")
    positive = proof(SOURCE, edit)
    path = tmp / "nodes.hthr"
    path.write_text(positive)
    check(path)
    # Distinguish an impossible exchange from a different list of actions.
    cases = [
        ("alias", change(b"head->count=0; tail->count++;"), change(b"tail->count++; head->count=0;"),
         "possibly overlapping"),
        ("overwrite", change(b"head->count=n; head->count++;"), change(b"head->count++; head->count=n;"),
         "possibly overlapping"),
        ("pointer", SOURCE, edit.replace(b"(tail)", b"(head)"), "there is no instance"),
        ("adjust", change(b"head->count++;"), change(b"head->count--;"), "there is no instance"),
        ("drop", SOURCE, change(b"head->next=tail;"), "there is no instance"),
    ]
    for goal, a, b, expected in cases:
        code = proof(a, b).split("    fn revision", 1)[0].replace("theorem same(", f"theorem {goal}(")
        errors = refuses(tmp / f"{goal}.hthr", code + "}\n}\n", goal, marker="c_reorder")
        require(expected in errors[0], errors)

    invalid = [
        ("name", b"head->next=tail; head->missing=n;", 2),
        ("argument", b"head->count=other;", 1),
        ("operand", b"head->next=n;", 1),
        ("arithmetic", b"head->count=n; tail->next++;", 2),
    ]
    for goal, statements, position in invalid:
        code = proof(SOURCE, change(statements)).split("    fn old", 1)[0]
        code += f"""    theorem {goal}(w: Words): Bool::IsTrue(plan(interface, New::statements, w).is_some()) {{
        by c_record_body(w)
    }}
}}
}}
"""
        errors = refuses(tmp / f"{goal}.hthr", code, goal, marker="c_record_body")
        require(f"assignment {position}" in errors[0], errors)
    return len(cases) + len(invalid) + schedule(tmp) + linkage(tmp)
