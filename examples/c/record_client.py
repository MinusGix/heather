"""Include user-supplied Heather claims in a record comparison and replay."""

import csv
from dataclasses import dataclass
from pathlib import Path

from k1 import ROOT, require
from read import sha256
from record_proof import PREFIX


def options(cli):
    cli.add_argument("--client", type=Path, action="append", default=[],
                     help="include this Heather module in the client proof (repeatable)")
    cli.add_argument("--prove", action="append", default=[], metavar="NAME",
                     help="replay a fully qualified client declaration in both kernels (repeatable)")
    cli.add_argument("--each-object", type=Path, action="append", default=[],
                     help="include these Heather declarations in each object namespace (repeatable)")
    cli.add_argument("--prove-each", action="append", default=[], metavar="NAME",
                     help="replay a local declaration from --each-object for every object (repeatable)")


def image(sample, skip=0):
    return (f'Call::Image::mk(Object::Lift::{sample.label}::object, {sample.row["offset"] + skip}, '
            f'{sample.row["length"]}, Object::{sample.original}::features)')


def scope(sample):
    return PREFIX + sample.model.upper() + "::" + sample.label


@dataclass
class Client:
    inputs: dict
    common: list
    each: list

    def sections(self, kind):
        return [raw.decode() for (group, _), (_, raw) in self.inputs.items() if kind == group]

    def proof(self, samples, *, inferred=None):
        parts = ["import self::comparison;"]
        if samples:
            parts.append("import self::objects;")
        if inferred:
            parts.append(f"import self::{inferred};")
        if self.each:
            parts.append("import examples::c::tactic::fulfill;")
        # Each common client is a real module, so it can have its own
        # imports. The last one also contains the per-object proofs.
        modules = {}
        clients = self.sections("client")
        for i, section in enumerate(clients[:-1], 1):
            name = f"claims{i}"
            modules[name + ".hthr"] = "\n".join([*parts, section]) + "\n"
            parts.append(f"import self::{name};")
        if clients:
            parts.append(clients[-1])
        roots = list(self.common)
        if self.each:
            require(samples, "no objects for the requested proofs")
            require(not {"target", "selected"}.intersection(self.each), "select a claim from --each-object")
            local = "\n\n".join(s.rstrip() for s in self.sections("each_object"))
            for s in samples:
                parts.append(f"""namespace {scope(s)} {{
    fn target → Object::Target {{ Object::{s.abi} }}

    fn selected → Call::Image {{ {image(s)} }}

{local}
}}""")
                roots.extend(scope(s) + "::" + name for name in self.each)
        require(len(roots) == len(set(roots)), "repeated client declaration")
        modules["client.hthr"] = "\n".join(parts) + "\n"
        return modules, roots

    def report(self, out, modules, roots):
        # A misspelled request must not silently select a library declaration
        # or one of the proof generator's existing object certificates.
        folder = out.resolve().relative_to(ROOT)
        clients = {"::".join((folder / name).with_suffix("").parts) for name in modules}
        with (out / "client" / "slots.tsv").open() as stream:
            rows = csv.DictReader(stream, delimiter="\t")
            local = {r["declaration"] for r in rows if r["module"] in clients}
        require(set(roots) <= local, f"expected client declarations, got {sorted(set(roots) - local)}")
        supplied = {}
        for (group, index), (path, raw) in self.inputs.items():
            key = group if index == 1 else f"{group}_{index}"
            require(path.read_bytes() == raw, f"changed proof input {path}")
            supplied[key] = dict(path=str(path), sha256=sha256(raw))
        return dict(inputs=supplied, roots=roots)


def read(args):
    if not any((args.client, args.prove, args.each_object, args.prove_each)):
        return None
    require(not args.prove or args.client, "--prove needs --client")
    require(bool(args.each_object) == bool(args.prove_each), "use --each-object and --prove-each together")
    require(args.prove or args.prove_each, "name at least one client declaration to replay")
    require(not args.each_object or args.compile or args.object, "--each-object needs --compile or --object")
    inputs = {(k, i): (p, p.read_bytes()) for k, paths in (("client", args.client), ("each_object", args.each_object))
              for i, p in enumerate(paths, 1)}
    return Client(inputs, args.prove, args.prove_each)
