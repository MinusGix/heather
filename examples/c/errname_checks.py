"""Recheck provenance, link coverage and refusals for the error-name comparison."""

from pathlib import Path

import errname_clients as clients
import errname_arms
import errname_default
import errname_header
import errname_input as names
import errname_link
import errname_proof
from field_checks import refuses
from flag_clients import digest
from k1 import check, require
from read import sha256


def confirm(report, items):
    require(digest(clients.CLIENT) == report["client_sha256"], "changed public API client")
    rows = report["callers"]
    require(len(rows) == len(items) and len({r["source_sha256"] for r in rows}) == 1, "different sources")
    for i, (row, provider) in enumerate(zip(rows, items, strict=True)):
        require(row["profile"] == provider["profile"] and row["driver"] == provider["driver"]
                and row["archive"] == provider["archive"], "different build")
        for key in ("object", "source", "archive"):
            require(digest(Path(row[key])) == row[key + "_sha256"], "changed " + key)
        data = Path(row["expansion"]).read_bytes()
        require(all(row[k] == v for k, v in names.inspect(data).items()), "changed switch input")
        inputs, answers, counts = clients.vectors(row["cases"])
        require(sha256(inputs) == row["inputs_sha256"] and sha256(answers) == row["responses_sha256"]
                and counts == row["counts"], "different vectors")
        for j, other in enumerate(rows[:i]):
            if row["profile"] == other["profile"]:
                require(row["cases"] == other["cases"] and row["values"] == other["values"],
                        f"callers {i} and {j} disagree on a case or value")
    expected = {(i, j, v) for i, r in enumerate(rows) for j, s in enumerate(items)
                for v in ("forward", "scan") if r["profile"] == s["profile"]}
    for item in report["links"]:
        i, j, version = item["caller"], item["copy"], item["version"]
        require((i, j, version) in expected, "duplicate or unrequested link")
        expected.remove((i, j, version))
        image, row = item["image"], rows[i]
        require(item["platform"] == items[j]["function"]["target"]
                and item["responses_sha256"] == row["responses_sha256"] and item["calls"] == row["counts"]["calls"],
                "different platform or responses")
        fresh = clients.observed(Path(image["image"]), item["platform"], items[j], version)
        require(image == fresh, "changed client, destination or call instruction")
        item["source_theorem"] = f"C::Source::ErrName::Caller{i}Copy{j}::equivalent"
        if version == "forward":
            item["routes"] = [errname_link.label(item, items[j], k) + "::returns" for k in range(len(image["calls"]))]
            measured = errname_arms.inspect(item, row, image)
            require(item.setdefault("paths", measured) == measured, "changed error-name interval")
            header = errname_header.measure(item)
            require(item.setdefault("header", header) == header, "changed error-name entry")
            formatter = errname_default.measure(item)
            require(item.setdefault("print", formatter) == formatter, "changed formatting call")
            item["named"] = errname_link.group(item, items[j]) + "::named"
            item["dispatch"] = errname_link.group(item, items[j]) + "::dispatch"
            item["cases"] = errname_link.group(item, items[j]) + "::covered"
            item["destinations"] = errname_link.group(item, items[j]) + "::destinations"
    require(not expected, "missing client")
    return sum(len(link.get("routes", [])) for link in report["links"])


def compare(rows):
    """Summaries by input number and by name. Heather proves the two rules separately."""
    builds = {r["profile"]: dict(r["cases"]) for r in rows}
    if set(builds) != {"linux", "mingw"}:
        return None
    left, right = builds["linux"], builds["mingw"]
    common = sorted(left.keys() & right.keys())
    require(all(left[k] == right[k] for k in common) and set(left.values()) == set(right.values()),
            "the two profiles need a new comparison")
    reverse = {name: k for k, name in right.items()}
    return dict(shared=common, linux_only=sorted(left.keys() - right.keys()),
                windows_only=sorted(right.keys() - left.keys()),
                by_name=[dict(name=v, linux=k, windows=reverse[v]) for k, v in left.items()])


def controls(out, row):
    data = Path(row["expansion"]).read_bytes()
    out.mkdir()

    def input_text(change=None):
        part = names.source(data, row, row["profile"] == "mingw", change=change)
        return errname_proof.HEADER + "namespace C::Source::ErrName::Control {\n" + part + "\n}\n"

    positive = out / "original.hthr"
    positive.write_text(input_text())
    check(positive, seconds=600)
    changes = {
        "enum": ("group0", "enum0", b"UV_E2BIG", b"UV_OTHER"),
        "type": ("prototype_ok", "proto", b"const char", b"char"),
        "argument": ("header_ok", "opening", b"int err", b"long err"),
        "case": ("piece0", "part0", b"UV_E2BIG", b"UV_EACCES"),
        "literal": ("piece0", "part0", b'"E2BIG"', b'"E BIG"'),
        "callee": ("piece0", "part0", b"uv__strscpy", b"copy"),
        "count": ("piece0", "part0", b", buflen)", b", err)"),
        "fallthrough": ("piece0", "part0", b"break;", b""),
        "format": ("closing_ok", "end", b"system error %d", b"system error %u"),
        "returned": ("closing_ok", "end", b"return buf", b"return buf+1"),
    }
    for label, (thm, key, old, new) in changes.items():
        refuses(out / (label + ".hthr"), input_text((key, old, new)), thm)
    print("Rejected", len(changes), "changes to the expanded caller", flush=True)
    return list(changes)
