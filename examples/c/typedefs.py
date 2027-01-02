"""Collect declaration intervals for the independent unsigned typedef reader."""

from hashlib import sha256
import json
import re

from compile_commands import Unsupported

KINDS = {"unsigned char": "uchar", "unsigned short": "ushort", "unsigned int": "uint",
         "unsigned long": "ulong", "unsigned long long": "ullong"}


def lines(records):
    return "[" + ", ".join("b" + json.dumps(d["text"]) for d in records) + "]"


def scope(records):
    # The reader prepends each new binding to its scope.
    types = ", ".join(f'(b"{d["name"]}", Source::Typedef::Kind::{KINDS[d["type"]]})' for d in reversed(records))
    return f"Source::Typedef::Header::mk([{types}], Refl())"


class Declarations:
    """Select earlier file-scope definitions. Heather checks each interval and the complete chain."""

    def __init__(self, reader, expanded):
        self.model = "lp64" if reader.target == "linux" else "llp64"
        self.expanded = expanded
        self.widths = reader.widths
        self.named = {}
        self.known = {}
        for node in reader.typedefs:
            self.known[node["id"]] = node
            self.named.setdefault(node["name"], []).append(node)

    def interval(self, node, before):
        name = node["name"]
        span = node["range"]
        if any("offset" not in span[part] for part in ("begin", "end")):
            raise Unsupported(f"need the explicit typedef for {name}")
        begin = span["begin"]["offset"]
        stop = span["end"]["offset"] + span["end"]["tokLen"]
        end = re.compile(rb"\s*;").match(self.expanded, stop, before)
        if not end or begin >= stop:
            raise Unsupported(f"need a complete, separate typedef for {name} at byte {begin}")
        text = self.expanded[begin:end.end()]
        if not re.fullmatch(rb"[\x20-\x7e\r\n\t]+", text):
            raise Unsupported(f"need an ASCII typedef for {name}")
        ty = node["type"]
        canonical = ty.get("desugaredQualType", ty["qualType"])
        if canonical not in KINDS:
            raise Unsupported(f"need an unsigned type for {name}, found {canonical}")
        return {"name": name, "type": canonical, "bits": self.widths[name], "span": [begin, end.end()],
                "text": text.decode("ascii"), "sha256": sha256(text).hexdigest()}

    def select(self, before, data):
        """Use Clang's alias edges to find fragments, without supplying those edges to Heather."""
        needed = set(re.findall(r"[A-Za-z_][A-Za-z0-9_]*", data.decode("ascii"))) & self.named.keys()
        found = {}
        for name in sorted(needed):
            candidates = [d for d in self.named[name] if not d.get("isImplicit")
                          and d["range"]["begin"].get("offset", before) < before]
            if len(candidates) != 1:
                raise Unsupported(f"expected one explicit typedef for {name}, found {len(candidates)}")
            node = candidates[0]
            limit = before
            while node["id"] not in found:
                part = self.interval(node, limit)
                found[node["id"]] = part
                previous = node["type"].get("typeAliasDeclId")
                if previous is None:
                    break
                if previous not in self.known:
                    raise Unsupported(f"no declaration for the base type of {node['name']}")
                limit = part["span"][0]
                node = self.known[previous]
        return sorted(found.values(), key=lambda d: d["span"][0])

    def annotate(self, detail, data):
        start = detail.get("with_prototypes", detail["definition"])[0]
        records = self.select(start, data)
        detail["type_source"] = {"model": self.model, "declarations": records}
        return records

    def header(self, detail, data):
        records = self.annotate(detail, data)
        return (f'    fn Header::{detail["function"]} → Source::Typedef::Header(DataModel::{self.model},\n'
                f'        {lines(records)})\n    {{\n'
                f'        {scope(records)}\n    }}')
