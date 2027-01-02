"""Check the forwarding pattern, compile it, and link every compatible triple."""

from dataclasses import asdict
from itertools import product
from pathlib import Path

from k1 import require
from read import sha256
from record_build import BUILDS, selected
from record_layout import name
import record_caller_proof
import record_link as link
import record_link_proof
import record_images
import record_image_checks
import record_driver_checks
from record_text import declarations
from spelling import propose


def names(data, first, second, plans):
    """Match all tokens, including both prototypes, before invoking a compiler."""
    items, tokens = declarations(propose(data))
    require(items == first.items == second.items and not first.local and not second.local,
            "use the same declarations and two external callees")
    f, g = first.name, second.name
    preamble = [b"void", f.encode(), *first.arguments.split(), b";",
                b"void", g.encode(), *second.arguments.split(), b";"]
    require(tokens[:len(preamble)] == preamble, "use the two callee prototypes in order")
    rest = tokens[len(preamble):]
    require(len(rest) > 2, "missing caller")
    caller = name(rest[1].decode("ascii"))
    require(len({caller, f, g}) == 3, "expected three different functions")
    for p in plans.values():
        params = [arg.encode() for arg, _ in p.info["params"]]
        require(len(params) >= 3 and params[2] == p.first.root.encode(),
                "the record must be the third parameter of the first function")
        arguments = b" , ".join(params).split()
        expected = [b"void", rest[1], *first.arguments.split(), b"{",
                    f.encode(), b"(", *arguments, b")", b";",
                    g.encode(), b"(", params[2], b")", b";", b"}"]
        require(rest == expected, "pass all arguments in order, then the third argument alone")
    return [caller, f, g]


def checked_input(args, first, second, plans):
    data = args.caller.read_bytes()
    labels = names(data, first.file.header, second.file.header, plans)
    keys = selected(args.compile, plans)
    for key, p in plans.items():
        require([arg for arg, _ in second.models[key]["params"]] == [p.second.root],
                "the second function needs one parameter")
    return data, labels, keys


def build(args, inputs, plans, first, second, generated):
    data, labels, keys = inputs
    callers = [link.compile_caller(data, key, args.out, args.opt) for key in keys]
    items, libraries = [], []
    for c, one, two in product(callers, first["objects"], second["objects"]):
        linux = BUILDS[c["build"]] == "linux"
        model = "lp64" if linux else "llp64"
        if one["model"] != model or two["model"] != model:
            continue
        i = len(items)
        image = link.library(args.out, f"link{i}", linux, labels, (c, one, two))
        r = link.locate(image, labels, c, one, two)
        items.append((model, i, image, r, one["label"], two["label"]))
        libraries.append(dict(**image, caller=c["build"], first=one["label"], second=two["label"],
                              model=model, routine=asdict(r), theorem=plans[model].name + f"::Image{i}::returned"))
    require({c["build"] for c in callers} == {x["caller"] for x in libraries}, "unlinked caller")
    main = args.out / "caller.hthr"
    source, roots = record_caller_proof.caller(data, labels[0], plans)
    main.write_text(source)
    generated[main] = source
    if items:
        image_file = args.out / "images.hthr"
        source, checked, links = record_images.proof(labels, items, first["objects"] + second["objects"])
        image_file.write_text(source)
        generated[image_file] = source
        roots.extend(checked)
        for i, im in enumerate(libraries):
            im["directory"] = links[i] + "::intact"
            im["installed"] = im["theorem"].removesuffix("returned") + "installed"
        main = args.out / "driver.hthr"
        source, extra = record_link_proof.proof(plans, items, links)
        main.write_text(source)
        generated[main] = source
        roots.extend(extra)
    report = dict(function=labels[0], sha256=sha256(data), callers=callers, libraries=libraries)
    return main, roots, report, items


def controls(out, report, data, plans, items):
    report["rejected_callers"] = record_driver_checks.caller(out, data, plans)
    report["rejected_bindings"] = record_driver_checks.bindings(out, plans)
    if items:
        report["rejected"] = record_driver_checks.rejected(out, plans, items)
        report["rejected_directory"] = record_image_checks.rejected(out, report)


def unchanged(path, driver):
    require(sha256(path.read_bytes()) == driver["sha256"], "caller source changed during proof")
    for key, field in [("callers", "path"), ("libraries", "image")]:
        for item in driver[key]:
            require(sha256(Path(item[field]).read_bytes()) == item["sha256"], f"changed {item[field]}")
