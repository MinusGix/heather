"""Combine the two complete enum experiments into a self-contained comparison.

Use fresh, trusted enums.py --prove outputs with --compcert on Linux and
--target-pair on Windows. This checks consistency. Use enum_proofs.py to
actually run the checker and replay the proof.
"""

import argparse
import csv
from itertools import product
import json
from pathlib import Path
import re

from enum_interface import CALLERS, GETTER, load
from read import Unsupported, sha256


PAIR = ("clang_gnu", "clang_msvc")
BASE = ("gcc", "clang")


def require(test, message):
    if not test:
        raise ValueError(message)


def linked(path, digest, parts):
    data = path.read_bytes()
    require(sha256(data) == digest, f"image changed in {path}")
    for part in parts:
        offset, code = part["offset"], bytes.fromhex(part["bytes"])
        require(code and offset >= 0 and data[offset:offset + len(code)] == code, f"stale code in {path}")


def expected(platform):
    plus = ("ccomp",) if platform == "linux" else ()
    extra = () if platform == "linux" else (*PAIR, "clang_cl")
    return set(product(["default"], BASE + plus + extra, BASE + plus)) | set(product(["short"], BASE, BASE))


def combine(folder, platform):
    out = folder / "proofs"
    result = json.loads((out / "receipt.json").read_bytes())
    check = result["verification"]
    replay = check["arena"]
    require(check["axioms"] == replay["axioms"] == 0 and replay["entries"] > 0 and check["declarations"] > 0
            and replay["unfinished"] == replay["dependent"] == [] and result["comparison"] == "C::EnumTest::same_register"
            and result["contract"] == "C::EnumTest::Evidence::run"
            and result["example"] == "C::EnumTest::Example::Checks", f"incomplete replay in {out}")
    for ext, field in [("hthr", "source_sha256"), ("k1", "wire_sha256")]:
        require(sha256((out / ("clients." + ext)).read_bytes()) == result[field], f"stale {ext} in {out}")
    verified = (out / "clients.hthr").read_text()
    if platform == "windows":
        require(verified.count("theorem change: EnumTest::Example::Change(") == 2, "missing target comparisons")
    with (folder / "comparisons.csv").open(newline="") as fp:
        rows = list(csv.DictReader(fp))
    clients = {(c["mode"], c["compiler"], c["getter"], c["name"]): c for c in result["clients"]}
    pending = expected(platform)
    require(len(clients) == len(result["clients"]) == 2 * len(rows) == 2 * len(pending), f"missing clients in {folder}")
    answers, sources = [], {}
    for row in rows:
        key = mode, caller, getter = tuple(row[k] for k in ("mode", "caller", "getter"))
        require(key in pending, f"unexpected client {key}")
        pending.remove(key)
        a, b = [clients[(*key, name)] for name in CALLERS]
        for c in (a, b):
            ns = c["certificate"].removesuffix("::linked")
            require(c["execution"] == ns + "::runs" and c["timer"] == ns + "::timer"
                    and f"namespace {ns} {{" in verified, f"missing example in {key}")
        profile = a["measurement"]
        caller_inputs = json.loads((folder / mode / "inputs.json").read_bytes())["callers"]
        require(profile == caller_inputs[caller], f"caller changed in {folder}")
        if (mode, caller) not in sources:
            _, sources[mode, caller] = load(profile)
        record = sources[mode, caller]
        link = a["link"]
        image = folder / mode / (caller + "-" + getter + (".exe" if platform == "windows" else ""))
        for c, name in zip((a, b), CALLERS):
            info = c["link"]
            require(c["measurement"] == profile and c["source"] == record and c["entry"] == a["entry"]
                    and info["caller"]["function"] == name and info["getter"]["function"] == GETTER
                    and info["getter"] == link["getter"] and info["sha256"] == link["sha256"]
                    and Path(info["image"]) == image, f"mixed inputs in {image}")
        raw, cast, fn = link["caller"], b["link"]["caller"], link["getter"]
        linked(image, link["sha256"], [raw, cast, fn])
        kind = profile["profile"]
        signed = kind != "unsigned_int"
        width = 1 if mode == "short" else 4
        require(kind in ("signed_int", "unsigned_int", "unsigned_char")
                and (kind == "unsigned_char") == (width == 1)
                and a["entry"]["values"][2:4] == [16, width], f"unknown layout in {image}")
        sample = [int(row[k]) for k in ("bytes", "offset", "timer", "above_minus_one", "cast_above_minus_one",
                                         "cases", "different")]
        require(row["profile"] == ("signed" if signed else "unsigned")
                and sample == [width, 16, 13, int(signed), 1, 73854, 0 if signed else 36901],
                f"unexpected native comparison in {image}")
        answers.append({"platform": platform, **row, "compatible": kind, "above_proof": a["execution"],
                        "cast_proof": b["execution"], "above_address": hex(raw["address"]),
                        "getter_address": hex(fn["address"]), "above_code": raw["bytes"],
                        "cast_code": cast["bytes"], "getter_code": fn["bytes"]})
    return answers, replay["entries"]


def pair(folder, rows):
    """Guard every fixed statement about the displayed pair and its single differing byte."""
    directory = folder / "default"
    callers = json.loads((directory / "inputs.json").read_bytes())["callers"]
    cmds = json.loads((directory / "commands.json").read_bytes())
    source = directory / "selection.i"
    data = source.read_bytes()
    gnu, msvc = PAIR
    args = []
    for name, triple in zip(PAIR, ("x86_64-w64-windows-gnu", "x86_64-pc-windows-msvc")):
        parts, record = load(callers[name])
        require(Path(record["path"]) == source and "selected" in callers[name], "inconsistent selection")
        obj = directory / (name + "-caller.obj")
        cmd, = [c for c in cmds if c[-1] == str(obj)]
        require(cmd[1:] == ["--target=" + triple, "-std=gnu11", "-O3", "-fno-strict-aliasing",
                            "-c", str(source), "-o", str(obj)], "unexpected build options")
        args.append(cmd[0])
    require(args[0] == args[1], "different compilers")
    tags = re.findall(r"\bUV_[A-Z_]+\b", parts["enumeration"].decode("ascii"))
    require(len(tags) == 19 and tags[13] == "UV_TIMER" and tags[-1] == "UV_HANDLE_TYPE_MAX",
            "unexpected handle enumeration")
    selected = {r["caller"]: r for r in rows if r["getter"] == "gcc" and r["caller"] in PAIR}
    left, right = selected[gnu], selected[msvc]
    a, b = [bytes.fromhex(r["above_code"]) for r in (left, right)]
    require(len(a) == len(b) == 27 and a[:17] == b[:17] and a[18:] == b[18:]
            and a[14:19].hex() == "39f00f97c1" and b[14:19].hex() == "39f00f9fc1"
            and all(left[k] == right[k] for k in ("above_address", "getter_address", "getter_code", "cast_code"))
            and left["getter_code"] == "8b4110c3" and left["cast_code"][28:38] == "39f00f9fc1"
            and (left["profile"], right["profile"]) == ("unsigned", "signed"), "different comparison sequence")
    return {"tags": tags[:-1], "selection": data.decode("ascii"), "digest": sha256(data), "pair": [left, right]}


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    for name in ("linux", "windows", "out"):
        cli.add_argument("--" + name, type=Path, required=True)
    opt = cli.parse_args()
    try:
        linux, elf = combine(opt.linux.resolve(), "linux")
        windows, pe = combine(opt.windows.resolve(), "windows")
        rows = linux + windows
        report = {"rows": rows, "elf": elf, "pe": pe, **pair(opt.windows.resolve(), windows)}
        page = Path(__file__).with_suffix(".html").read_text()
        content = page.replace("<!--DATA-->", json.dumps(report, separators=(",", ":")).replace("<", "\\u003c"))
        opt.out.mkdir(parents=True)
        (opt.out / "index.html").write_text(content)
        with (opt.out / "clients.csv").open("w", newline="") as fp:
            table = csv.DictWriter(fp, fieldnames=rows[0].keys(), lineterminator="\n")
            table.writeheader()
            table.writerows(rows)
        print(f"{len(rows)} binaries, {sum(int(r['cases']) for r in rows)} comparisons in {opt.out}")
    except (ValueError, Unsupported, KeyError, OSError) as exc:
        cli.error(str(exc))


if __name__ == "__main__":
    main()
