#!/usr/bin/env python3
"""Prove the inline queue contracts directly on the selected preprocessed C."""

import argparse
from pathlib import Path
import subprocess

from field_checks import refuses
from k1 import ROOT, require, verify_replay
from lift_libuv import digest, save
from owner import prove
from queue_evidence import METHODS, CLIENTS, collect
from read import sha256, source_text


IMPORTS = """// Parsed source and executable contracts from queue_proof.py.
import examples::c::queue::interface;
import examples::c::queue::witness;
import std::core::option;
import std::core::bool;
import std::core::result;

namespace C::Source::Links::Queue::Observed {
"""


def verification(prefix=""):
    """Discharge all ten inline helper contracts in their caller's namespace."""
    return f"""        {prefix}Verified::mk(
            λ w env m h => by c_links_post(h),
            λ w env m h => by c_links_test(h,[0]),
            λ w env m h => by c_links_test(h,[0]),
            λ w env m h => by c_links_value(h,[0]),
            λ w env m h => by c_links_value(h,[0]),
            λ w env m h => by c_links_post(h),
            λ w env m h => by c_links_post(h),
            {prefix}Movement::mk(λ w env m h => by c_links_post(h), λ w env m h => by c_links_post(h)),
            λ w env m h => by c_links_post(h),
            λ w env m h => by c_links_post(h),
            λ w env m h => by c_links_post(h))"""


PROOFS = """
    fn lib → Library { checked(input) }
    fn api → Routines { checked(routines(lib)) }
    fn variants → Clients { checked(clients(lib)) }

    theorem shape:lib.layout = Shape::mk(b"uv__queue",[b"next",b"prev"]) { by compute }

    theorem established:Verified(api) {
""" + verification() + """
    }

    theorem via:Same(api.move,variants.via_library) {
        Same::mk(λ w env m h => by c_links_same(h,[0,1]), λ w env m h => by c_links_same(h,[0,1]))
    }

    theorem detach:Same(api.move,variants.detach_first) {
        Same::mk(λ w env m h => by c_links_same(h,[0,1]), λ w env m h => by c_links_same(h,[0,1]))
    }

    theorem different:CompareEnds(api.move,variants.equal_links) {
        CompareEnds::mk(λ w env m h => by c_links_same(h,[0,1]), λ w env m h => by c_links_post(h),
                λ w env m h => by c_links_same(h,[0,1]))
    }

    // The replacement reads prev even when the old routine did not.
    theorem extra_read:
        variants.equal_links.run(empty.memory(),[0,1],[]) = Err(Issue::unknown(0,8))
    { by compute }

    theorem edits:Edits(api,variants) { Edits::mk(via,detach,different) }

    theorem original(w:World,m:Store::Pointers::Heap,h,n:Store::Address,xs:Nodes,layout:Layout(w),
        queue:Ring(w,m,h,xs),free:Fresh(w,h,n,xs)):
        Moved(w,m,h,n,xs,api.move)
    { established.move.run(layout,queue,free) }

    theorem replacement(w:World,m:Store::Pointers::Heap,h,n:Store::Address,xs:Nodes,layout:Layout(w),
        queue:Ring(w,m,h,xs),free:Fresh(w,h,n,xs)):
        Moved(w,m,h,n,xs,variants.detach_first)
    { detach.replace(established.move).run(layout,queue,free) }

    theorem identical(w:World,m:Store::Pointers::Heap,h,n:Store::Address,xs:Nodes,layout:Layout(w),
        queue:Ring(w,m,h,xs),free:Fresh(w,h,n,xs)):
        Equivalent(w,[Some(h),Some(n)],m,api.move,variants.detach_first)
    { detach.all(layout,queue,free) }

    theorem exact(w:World,m:Store::Pointers::Heap,h,n:Store::Address,xs:Nodes,layout:Layout(w),
        queue:Ring(w,m,h,xs),free:Fresh(w,h,n,xs)):
        Equivalent(w,[Some(h),Some(n)],m,api.move,variants.equal_links) ↔ xs.len() ≠ 1
    { different.exact(established.move,layout,queue,free) }

    theorem difference:Difference(Example::objects.world(),Example::heap,Example::head,Example::dest,
        Example::node,api.move,variants.equal_links)
    { different.fails(established.move,Example::objects.layout,Example::ring,Example::free) }

    theorem minimal:Executes(Example::objects.world(),Example::env,Example::partial,api.move,[0,1],self_links(1)) {
        established.move.none(_,_,_,Example::minimal)
    }

    theorem missing:
        variants.equal_links.run(Example::objects.world().memory(),[Some(Example::head),Some(Example::dest)],Example::partial)
            = Err(Issue::fragments(0,(0,8)))
    { by compute }
}
"""


NAMES = METHODS + CLIENTS


def inputs(text):
    """Parse whole definitions in declaration order. No AST or call graph is supplied."""
    sources = "\n".join(source_text("src_" + k, text[k]) for k in ["node", *NAMES])
    functions = ", ".join("Expanded::src_" + k for k in NAMES)
    return sources + f"""
    fn input → Option<Library> {{ library(Expanded::src_node,[{functions}]) }}
"""


def common(results):
    """Share a proof only if the expanded bytes agree."""
    base = next(iter(results.values()))["text"]
    for key, record in results.items():
        require(record["text"] == base, f"{key} needs a separate source proof")
        values = record["layout"]
        require([values[k] for k in ["size", "align", "next", "prev", "pointer", "align_ptr"]] ==
                [16, 8, 0, 8, 8, 8], f"{key} differs from the two-pointer layout")
    return base


def report(result):
    g = result["group"]
    return dict(layout=result["layout"], source={k: sha256(v) for k, v in result["text"].items()},
                spans={k: g[k] for k in ("client", "pool", "edit")}, observed=g["observed"],
                hashes={k: g[k] for k in ("input", "expanded", "object_sha256", "image_sha256", "map_sha256")},
                probe={k: g["probe"][k] for k in ("input_sha256", "object_sha256", "values")})


def propose(results):
    return IMPORTS + inputs(common(results)) + PROOFS


def controls(dest, text):
    """Re-parse edited definitions against the original claims."""
    changes = [
        ("init", b"q->prev = q", b"q->next = q", "two_next"),
        ("empty", b"q == q->next", b"q == q->prev", "extra_field"),
        ("head", b"q->next", b"q->prev", "wrong_neighbor"),
        ("split", b"h->prev = q->prev", b"h->prev = q->next", "wrong_cut"),
        ("move", b"h->next", b"h->prev", "move_last"),
        ("remove", b"q->next->prev", b"q->prev->prev", "wrong_repair"),
        ("detach_first", b"uv__queue_init(h)", b"uv__queue_init(n)", "clear_destination"),
        ("equal_links", b"h->next == h->prev", b"h->next == h", "erase_difference"),
    ]
    names = []
    blocks = []
    for k, old, new, label in changes:
        require(text[k].count(old) == 1, f"cannot target {label}")
        raw = text[k].replace(old, new)
        args = ', '.join('Expanded::altered' if name == k else 'Observed::Expanded::src_' + name for name in NAMES)
        defs = source_text("altered", raw)
        goal = {
            "init": "on(vacant,test.init,[0],self_links(0))",
            "empty": "tests(is_empty,test.empty,true)",
            "head": "follows(test.head)",
            "split": "on(split,test.split,[0,2,1],halves)",
            "move": "on(occupied,test.move,[0,1],moved)",
            "remove": "on(remove,test.remove,[0],removed)",
            "detach_first": "equivalent(occupied,Observed::api.move,test.detach_first,[0,1])",
            "equal_links": "on(singleton,test.equal_links,[0,1],self_links(1))",
        }[k]
        proof = {
            "empty": "c_links_test(h,[0])",
            "head": "c_links_value(h,[0])",
            "detach_first": "c_links_same(h,[0,1])",
        }.get(k, "c_links_post(h)")
        kind, ty = ("clients", "Clients") if k in CLIENTS else ("routines", "Routines")
        names.append(label)
        blocks.append(f"""
    namespace Change{len(names)} {{
        {defs}
        fn selected → Library {{ checked(library(Observed::Expanded::src_node, [{args}])) }}
        fn test → {ty} {{ checked({kind}(selected)) }}
        theorem {label}:{goal} {{
            λ w env m h => by {proof}
        }}
    }}
""")
    src = "import self::source;\nnamespace C::Source::Links::Queue {\n" + "".join(blocks) + "}\n"
    refuses(dest / "negative.hthr", src, names, marker="error: K1 rejected declaration")
    print("Rejected", len(names), "altered queue definitions", flush=True)
    return names


def run(args):
    stamp, results, _ = collect(args.inputs, args.clients)
    args.out.mkdir()
    path = args.out / "receipt.json"
    report_data = {k: report(r) for k, r in results.items()}
    data = dict(status="checking", experiment=stamp, builds=report_data)
    save(path, data)
    data["source"] = prove(args.out, "source", propose(results))
    if args.controls:
        data["rejected"] = controls(args.out, common(results))
    current, final, _ = collect(args.inputs, args.clients)
    require(stamp == current and report_data == {k: report(r) for k, r in final.items()}, "observations changed")
    require(sha256(propose(final).encode()) == data["source"]["proposal_sha256"], "proposal changed")
    verify_replay(args.out, "source", data["source"])
    data["status"] = "checked"
    save(path, data)
    print("Checked", path, flush=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("inputs", type=Path, help="trusted queue_inputs.py output")
    cli.add_argument("clients", type=Path, help="trusted owner_clients.py output")
    cli.add_argument("--out", type=Path, required=True)
    cli.add_argument("--controls", action="store_true", help="also require rejection of altered C bodies")
    args = cli.parse_args()
    args.inputs = args.inputs.resolve()
    args.clients = args.clients.resolve()
    args.out = args.out.resolve()
    if Path.cwd() != ROOT or not args.out.is_relative_to(ROOT) or args.out.exists():
        cli.error("run at the checkout root with a fresh output directory")
    try:
        run(args)
    except (KeyError, OSError, RuntimeError, ValueError, subprocess.SubprocessError) as exc:
        cli.error(str(exc))


if __name__ == "__main__":
    main()
