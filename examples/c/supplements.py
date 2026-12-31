"""Join additional proof receipts to the exact object and source observations of an audit.

Like report.py, this reads trusted local evidence. It verifies the join
and the saved artifacts. The index itself is outside the kernel.
"""

import json
import re
from functools import lru_cache
from pathlib import Path

from footprint import hints
from frame_diff import footprint
from k1 import require, verify_replay
from read import sha256


def prefix(path, offset, code):
    data = bytes.fromhex(code)
    require(offset >= 0 and data and path.read_bytes()[offset:offset + len(data)] == data,
            f"code changed at offset {offset} in {path}")
    return data.hex(" ")


def definition(expanded, span, digest):
    first, last = span
    data = expanded[first:last]
    require(0 <= first < last <= len(expanded) and sha256(data) == digest, "changed C definition")
    # Keep line markers in the proof. Hide local paths in the display
    # and rejoin tokens that the preprocessor put on separate lines.
    text = data.decode("utf-8")
    text = re.sub(r'(?m)^# [0-9]+ "[^"\n]*"[^\n]*\n(?=\})', "", text)
    return re.sub(r'[ \t]*\n# [0-9]+ "[^"\n]*"[^\n]*\n[ \t]*', " ", text)


@lru_cache(maxsize=4)
def disassembly(obj):
    return hints(obj)


def show_code(unit, fn, cell):
    """Render the checked intervals. Disassembly is a reading aid, independent of the decoder proof."""
    if fn.get("certificate"):
        item = fn["attempt"]
        d = Path(item["proof"]).parent if "proof" in item else Path(item.get("accessors", item)["path"])
        data = (d / "unit.i").read_bytes()
        require(sha256(data) == unit["input_sha256"], f"different C expansion in {d}")
        cell["definition"] = definition(data, item["definition"], item["definition_sha256"])
        if "link" in item:
            link = item["link"]
            cell["linked"] = prefix(Path(link["image"]), link["instruction_offset"], link["code"])
    code = cell.get("frame_code") or cell.get("code")
    if not code or fn["symbol"].get("section", ".text") != ".text":
        return
    lines = disassembly(Path(unit["object"]))
    start = fn["symbol"]["offset"]
    rest = bytes.fromhex(code)
    instructions = []
    while rest:
        if start not in lines:
            return
        raw, asm = lines[start]
        if not raw or not rest.startswith(raw):
            return
        instructions.append(asm)
        rest = rest[len(raw):]
        start += len(raw)
    cell["assembly"] = "\n".join(instructions)


def flag_result(f):
    if "constant" in f:
        return f"Returns {f['constant']} without reading the handle"
    a, *rest = f["masks"]
    field = f["type"] + "." + f["field"]
    test = f"({field} & {a | rest[0]:#x}) == {a:#x}" if rest else f"({field} & {a:#x}) != 0"
    return "Returns 1 when " + test + " and 0 otherwise"


class Supplements:
    def __init__(self, frames, flags, aggregates, show=False, updates=(), timers=(), scalars=(), dispatch=()):
        self.show = show
        self.reports = set()
        self.frames = {}
        self.bodies = {}
        for path in frames:
            self.read_frames(path)
        for path in flags:
            self.read_flags(path)
        for path in aggregates:
            self.read_buffer(path)
        for path in updates:
            self.read_updates(path)
        for path in timers:
            self.read_timers(path)
        for path in scalars:
            self.read_scalars(path)
        for path in dispatch:
            self.read_dispatch(path)

    def read_frames(self, path):
        data = path.read_bytes()
        report = json.loads(data)
        require("proofs" in report, f"no replay results in {path}")
        fingerprint = sha256(data)
        self.reports.add(fingerprint)
        checks = {k: verify_replay(path.parent, k, v) for k, v in report["proofs"].items()}
        for item in report["files"]:
            obj = Path(item["file"]).resolve()
            require(sha256(obj.read_bytes()) == item["sha256"], f"frame object changed for {obj}")
            for row in item["symbols"]:
                require(row["status"] != "unchecked", f"unfinished frame report in {path}")
                if row["status"] != "frame checked":
                    continue
                key = obj, row["name"]
                require(key not in self.frames, f"two frame proofs for {key}")
                code = prefix(obj, row["offset_in_file"], row["data"])
                full = dict(row, object=obj.name, abi=item["abi"])
                self.frames[key] = (item, full, code, checks[row["proof"]], fingerprint)

    def read_flags(self, path):
        report = json.loads(path.read_bytes())
        require("proof" in report, f"no replay result in {path}")
        frames = report["frames_sha256"]
        require(frames in self.reports, f"supply the original frame report for {path}")
        entries = verify_replay(path.parent, "flags", report["proof"])
        for unit in report["units"]:
            obj = Path(unit["object"]).resolve()
            expanded = Path(unit["expansion"]).read_bytes()
            require(sha256(expanded) == unit["input_sha256"], f"flag expansion changed for {obj}")
            for f in unit["functions"]:
                key = obj, f["id"]
                require(key in self.frames and key not in self.bodies, f"missing or ambiguous frame for {key}")
                item, row, code, _, source = self.frames[key]
                machine = f["machine"]
                require(source == frames and unit["abi"] == item["abi"] and machine["start"] == row["offset"]
                        and machine["read"] == row["reads"] and not row["writes"]
                        and "".join(machine["instructions"]) == row["data"], f"different frame for {key}")
                require({k: sha256(expanded[slice(*v)]) for k, v in f["spans"].items()} == f["sha256"],
                        f"flag selection changed for {key}")
                body = dict(
                    status="flag test", operation=flag_result(f), entries=entries,
                    theorem="C::Object::Flag::" + f["theorem"], code=code)
                if self.show:
                    body["definition"] = definition(expanded, f["spans"]["body"], f["sha256"]["body"])
                self.bodies[key] = unit, machine["start"], body

    def read_updates(self, path):
        report = json.loads(path.read_bytes())
        require("proof" in report, f"no replay result in {path}")
        entries = verify_replay(path.parent, "updates", report["proof"])
        for build in report["builds"].values():
            inv = Path(build["inventory"])
            require(sha256(inv.read_bytes()) == build["sha256"], f"update inventory changed for {inv}")
            for unit in build["units"]:
                obj = Path(unit["object"]).resolve()
                expanded = Path(unit["expansion"]).read_bytes()
                require(sha256(expanded) == unit["input_sha256"], f"assignment expansion changed for {obj}")
                for f in unit["assignments"]:
                    key = obj, f["name"]
                    require(key in self.frames and key not in self.bodies, f"missing or ambiguous frame for {key}")
                    item, row, code, _, _ = self.frames[key]
                    machine = f["machine"]
                    write = row["writes"]
                    size, _, offset, width, *_ = f["measurement"]["values"]
                    require(write and not row["reads"] and unit["abi"] == item["abi"]
                            and machine["start"] == row["offset"] and "".join(machine["lines"]) == row["data"]
                            and machine["offset"] == write["offset"] == offset
                            and machine["size"] == write["size"] == width and machine["value"] == write["value"],
                            f"different store for {key}")
                    require({k: sha256(expanded[slice(*v)]) for k, v in f["spans"].items()} == f["sha256"],
                            f"assignment selection changed for {key}")
                    field = f["record"] + "." + f["field"]
                    value = str(f["literal"]) if "literal" in f else "the second argument"
                    body = dict(status="field assignment", operation=f"Stores {value} in {field}",
                                member=f"{field} at offset {offset} in {size} bytes",
                                entries=entries, theorem=f["theorem"], code=code)
                    if self.show:
                        body["definition"] = definition(expanded, f["spans"]["body"], f["sha256"]["body"])
                    self.bodies[key] = unit, machine["start"], body

    def read_buffer(self, path):
        report = json.loads(path.read_bytes())
        require("proofs" in report, f"no replay results in {path}")
        checks = {k: verify_replay(path.parent, k, v) for k, v in report["proofs"].items()}
        for unit in report["rows"]:
            obj = Path(unit["object"]).resolve()
            key = obj, "uv_buf_init"
            require(key not in self.bodies, f"two body proofs for {key}")
            expanded = (path.parent / unit["tag"] / "unit.i").read_bytes()
            require(sha256(expanded) == unit["input_sha256"], f"constructor expansion changed for {obj}")
            for k, item in unit["proof_inputs"].items():
                require(sha256(expanded[slice(*item["span"])]) == item["sha256"], f"{k} changed for {key}")
            machine = unit["code"]
            code = prefix(obj, machine["file_offset"], "".join(machine["lines"]))
            result = "in RAX and RDX" if unit["profile"] == "linux" else "through the hidden result pointer"
            body = dict(
                status="struct result", operation="Returns the base and count " + result,
                entries=checks[unit["profile"]], theorem=f"C::Object::Aggregate::{unit['tag']}::checked", code=code)
            if self.show:
                src = unit["proof_inputs"]["definition"]
                body["definition"] = definition(expanded, src["span"], src["sha256"])
            self.bodies[key] = unit, machine["start"], body

    def read_timers(self, path):
        from due import checked

        report = json.loads(path.read_bytes())
        entries = checked(path.parent, report)
        for unit in report["builds"]:
            obj = Path(unit["object"]).resolve()
            key = obj, unit["name"]
            require(key not in self.bodies, f"two timer proofs for {key}")
            machine = unit["machine"]
            code = prefix(obj, machine["offset"], "".join(machine["instructions"]))
            x, link, y = unit["measurement"]["values"][2::7]
            body = dict(status="timer delay", entries=entries, theorem=unit["theorem"], code=code,
                        operation="Returns zero when time reaches timeout, otherwise timeout minus time",
                        member=f"timeout at +{x}, loop pointer at +{link}, time at loop +{y}")
            if self.show:
                selected = unit["source_fields"]
                body["definition"] = definition(Path(unit["expansion"]).read_bytes(),
                                                selected["spans"]["body"], selected["sha256"]["body"])
            self.bodies[key] = unit, machine["start"], body

    def read_scalars(self, path):
        from scalar_select import checked

        report = json.loads(path.read_bytes())
        entries = checked(path.parent, report)
        for unit in report["units"]:
            obj = Path(unit["object"]).resolve()
            data = Path(unit["expansion"]).read_bytes()
            for f in unit["functions"]:
                key = obj, f["id"]
                require(key not in self.bodies and "witnesses" not in f, f"need one total scalar result for {key}")
                machine = f["machine"]
                code = bytes.fromhex("".join(machine["lines"])).hex(" ")
                if key in self.frames:
                    _, row, text, _, _ = self.frames[key]
                    require(text == code and not row["reads"] and not row["writes"]
                            and row["offset"] == machine["start"], f"different scalar frame for {key}")
                policy = "signed overflow wraps" if unit["mode"] == "wrap" else "no signed overflow"
                body = dict(status="scalar expression", entries=entries,
                            theorem="C::Object::Scalar::" + f["theorem"], code=code,
                            operation=f"Returns the C expression for every 32-bit input ({policy})")
                if self.show:
                    body["definition"] = "\n".join(definition(data, span, f["sha256"][k])
                                                   for k, span in f["spans"].items())
                self.bodies[key] = unit, machine["start"], body

    def read_dispatch(self, path):
        from dispatch import checked
        from object_tables import coff

        report = json.loads(path.read_bytes())
        entries = checked(path.parent, report)
        for i, unit in enumerate(report["builds"]):
            label = unit["label"]
            client = report["clients"][i]
            link = client["images"][i]
            require(client["name"] == label.lower() and label == link["label"], "different Windows pair")
            obj = Path(unit["object"]).resolve()
            raw = obj.read_bytes()
            section = coff(raw)[2]
            expanded = Path(unit["expansion"]).read_bytes()
            switch = unit["switch"]
            for field, start in zip(("main", "caller"), unit["starts"], strict=True):
                f = link["image"][field]
                key = obj, f["name"]
                require(key not in self.bodies and key not in self.frames, f"duplicate switch result for {key}")
                linked = bytes.fromhex(f["code"])
                pos = section + start
                data = raw[pos:pos+len(linked)]
                require(len(data) == len(linked), "incomplete COFF body")
                if field == "main":
                    amount = len(switch["entries"])
                    status = "Windows error switch"
                    op = f"Preserves nonpositive inputs. Uses {amount} cases, default {switch['default']}"
                    op += f". Checks {link['link']['rows']} relocated table words"
                else:
                    status = "override and tail call"
                    op = "Returns " + ", ".join(f"{v} for {k}" for k, v in switch["overrides"])
                    op += ". Otherwise forwards to uv_translate_sys_error"
                body = dict(status=status, operation=op, entries=entries[client["name"]], code=data.hex(" "),
                            linked=linked.hex(" "), theorem=f"C::Object::Dispatch::{label}::Input::checked")
                if self.show:
                    body["definition"] = definition(expanded, switch["spans"][field], switch["sha256"][field])
                self.bodies[key] = unit, start, body

    def attach(self, unit, fn, cell):
        """Consume each claim once. Never upgrade a frame to a result theorem."""
        key = Path(unit["object"]).resolve(), fn["function"]
        if key not in self.frames and key not in self.bodies:
            return
        sym = fn["symbol"]
        require(sym and sym["binding"] == "T", f"expected global text symbol for {key}")
        if key in self.frames:
            item, row, code, entries, _ = self.frames.pop(key)
            abi = {"linux": "sysv", "mingw": "windows"}[unit["profile"]]
            require(item["abi"] == abi and item["sha256"] == unit["object_sha256"]
                    and sym["offset"] == row["offset"], f"different object, ABI or address for {key}")
            info = footprint(row)
            op = info["access"]
            if info["bytes"]:
                op += f" {info['bytes']} B at argument 1 + {info['argument_offset']}"
                if info["access"] == "write":
                    op += " from " + str(info["value"])
            cell.update(frame=op, frame_entries=entries, frame_code=code,
                        frame_theorem="C::Object::Frame::" + row["entry"] + "::accepted",
                        frame_file=row["proof"] + ".hthr")
        if key in self.bodies:
            extra, offset, body = self.bodies.pop(key)
            require("theorem" not in cell, f"two body proofs for {key}")
            if "abi" in extra:
                expected = {"linux": "sysv", "mingw": "windows"}[unit["profile"]]
                require(extra["abi"] == expected, f"target ABI differs for {key}")
            if "profile" in extra:
                require(extra["profile"] == unit["profile"], f"target profile differs for {key}")
            for field in ("object_sha256", "input_sha256", "std", "preprocess"):
                require(extra[field] == unit[field], f"{field} differs for {key}")
            require(offset == sym["offset"], f"symbol offset differs for {key}")
            if "linked" in body:
                raw = bytes.fromhex(body["code"])
                if "raw_sha256" in sym:
                    require(sha256(raw) == sym["raw_sha256"] and len(raw) == sym["size"],
                            f"unwind and decoded spans differ for {key}")
                else:
                    body.update(range=str(len(raw)), basis="checked REL32 span")
            cell.pop("reason", None)
            cell.update(body)

    def complete(self):
        for group in (self.frames, self.bodies):
            if group:
                raise ValueError(f"proof has no matching audited definition for {next(iter(group))}")
