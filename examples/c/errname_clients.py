"""Exercise the actual public caller with either copy object on each ABI."""

from argparse import Namespace
import json
from pathlib import Path
import struct

from due_select import compile_expanded
from errname_input import COPY, FORMAT, NAME, inspect
import errname_path
from flag_clients import digest
from k1 import HERE, require, verify_replay
from libuv import Build
from linked_image import Image
from move_clients import text
from read import invoke, sha256
from scalar_link import call_sites
import strings_proof


CLIENT = HERE / "errname/client.c"
SIZE_MAX = 2**64 - 1


def providers(folder):
    path = folder / "receipt.json"
    data = json.loads(path.read_bytes())
    require(data["status"] == "checked" and data["runs"], "need checked strings.py output")
    verify_replay(folder, "strings", data["proof"])
    rows = strings_proof.confirm(data)
    require(sha256(strings_proof.proposal(rows).encode()) == data["proof"]["proposal_sha256"],
            "different copy proof inputs")
    return rows


def collect(cc, provider):
    path = Path(provider["inventory"])
    unit, = [u for u in json.loads(path.read_bytes()) if Path(u["source"]).name == "uv-common.c"]
    src, obj, lib = Path(unit["source"]), Path(unit["object"]), Path(provider["archive"])
    directory = Path(unit["build"]["directory"])
    require(src == cc.source / "src/uv-common.c" and directory / "libuv.a" == lib
            and unit["profile"] == provider["profile"] and unit["std"] == provider["std"]
            and Path(unit["preprocess"][0]).resolve() == Path(cc.cc).resolve(), "wrong translation unit")
    require(digest(src) == unit["source_sha256"] and digest(obj) == unit["object_sha256"], "changed input")
    require(invoke(["ar", "t", lib]).splitlines().count(obj.name.encode()) == 1
            and invoke(["ar", "p", lib, obj.name]) == obj.read_bytes(), "different archive member")
    data = invoke(unit["preprocess"], cwd=directory)
    require(sha256(data) == unit["input_sha256"], "preprocessing changed")
    cc.dest.mkdir()
    path = cc.dest / "caller.i"
    path.write_bytes(data)
    rebuilt, command = compile_expanded(unit, path)
    original = text(obj, cc.dest)
    require(text(rebuilt, cc.dest) == original, "different .text on recompilation")
    probe = cc.dest / "types.i"
    probe.write_bytes(data + b"""
_Static_assert(sizeof(int) == 4 && sizeof(char *) == 8 && sizeof(size_t) == 8, "x64");
_Static_assert(__builtin_types_compatible_p(__typeof__(&uv_err_name_r), char *(*)(int, char *, size_t)), "caller");
_Static_assert(__builtin_types_compatible_p(__typeof__(&uv__strscpy),
                                           ssize_t (*)(char *, const char *, size_t)), "copy");
_Static_assert(__builtin_types_compatible_p(__typeof__(&snprintf),
                                           int (*)(char *, size_t, const char *, ...)), "formatter");
""")
    _, types = compile_expanded(unit, probe)
    row = {k: unit[k] for k in ("source", "source_sha256", "entry", "profile", "std", "preprocess",
                                "object", "object_sha256")}
    return dict(**row, **inspect(data), driver=cc.name, expansion=str(path), text_sha256=original,
                archive=str(lib), archive_sha256=digest(lib), compile=command, rebuilt_sha256=digest(rebuilt),
                check_types=types, probe_sha256=digest(probe))


def vectors(cases):
    labels = dict(cases)
    inputs, answers = bytearray(), bytearray()
    counts = dict(known=0, default=0, null=0, size_max=0, truncated=0)
    keys = [*range(-4100, 5), -(2**31), 2**31 - 1]
    require(set(labels) <= set(keys), "untested error")
    for key in keys:
        known = key in labels
        label = (labels[key] if known else FORMAT % key).encode("ascii")
        options = [(k, False) for k in range(33)]
        if known:
            options.extend([(0, True), (SIZE_MAX, False)])
        for n, null in options:
            inputs.extend(struct.pack("<iQB", key, n, null))
            data = bytearray([0xa5] * 40)
            if n:
                used = min(len(label) + 1, n)
                data[4:4 + used] = label[:used - 1] + b"\0"
            answers.extend(data)
            counts["known" if known else "default"] += 1
            counts["truncated"] += 0 < n <= len(label)
            counts["size_max"] += n == SIZE_MAX
            counts["null"] += null
    return bytes(inputs), bytes(answers), dict(counts, calls=len(answers) // 40, keys=len(keys))


def observed(exe, platform, provider, version):
    image = Image(exe, platform)
    entry, copy = image.address(NAME), image.address(COPY)
    main = call_sites(image, "main").get(entry)
    calls = call_sites(image, NAME).get(copy)
    require(main and calls, "expected calls to both functions")
    record = dict(**image.identity(), entry=entry, copy=copy, main=main, calls=calls)
    if version == "forward":
        info = provider["function"]
        offset, code = image.block(copy, info["length"], b"CODE")
        require(sha256(code) == info["bytes_sha256"], "different copy after linking")
        record.update(body_offset=offset, body=code.hex())
        record["exit"] = errname_path.returns(image, calls, platform)
    return record


def responses(cmd, inputs, answers):
    result = invoke(cmd, inputs)
    require(len(result) == len(answers), "unexpected number of responses")
    if result != answers:
        offset = next(i for i, (a, b) in enumerate(zip(result, answers, strict=True)) if a != b)
        i, j = divmod(offset, 40)
        args = struct.unpack_from("<iQB", inputs, i * 13)
        raise ValueError(f"caller returned different bytes for {args} at offset {j}")
    return sha256(result)


def build(cfg, index, items, ids, platform, report):
    provider = items[index]
    cc = Build(cfg, provider["driver"] == "clang")
    row = collect(cc, provider)
    inputs, answers, counts = vectors(row["cases"])
    row.update(counts=counts, inputs_sha256=sha256(inputs), responses_sha256=sha256(answers))
    report["callers"].append(row)
    obj = cc.dest / ("main" + cc.object)
    command = [cc.cc, *cc.flags, "-std=gnu11", "-Wall", "-Wextra", "-Werror", "-O2",
               "-I" + str(cc.source / "include"), "-c", str(CLIENT), "-o", str(obj)]
    invoke(command)
    client = digest(obj)
    for j in ids:
        other = items[j]
        for version, v in other["versions"].items():
            exe = cc.dest / ("_".join((other["driver"], version)) + cc.suffix)
            # Explicit members precede the archive. Other libuv dependencies
            # come from the caller's own build.
            extra = []
            mapped = report.get("mapped") and version == "forward"
            if mapped:
                map_file = exe.with_name(exe.name + ".map")
                extra = ["-Wl,--discard-none", "-Xlinker", "-Map=" + str(map_file)]
            link = [cc.cc, *cc.flags, str(obj), row["object"], v["object"], row["archive"],
                    *cc.link, *cc.libraries, *extra, "-o", str(exe)]
            invoke(link)
            picture = observed(exe, platform, other, version)
            answer = responses([*cc.runner, exe], inputs, answers)
            require(digest(obj) == client and digest(exe) == picture["sha256"]
                    and digest(Path(row["object"])) == row["object_sha256"]
                    and digest(Path(row["archive"])) == row["archive_sha256"]
                    and digest(Path(v["object"])) == v["object_sha256"], "changed link inputs")
            entry = dict(caller=index, copy=j, version=version, platform=platform,
                         command=command, client_sha256=client, link=link, image=picture,
                         responses_sha256=answer, calls=counts["calls"])
            if mapped:
                entry.update(map=str(map_file), map_sha256=digest(map_file))
            report["links"].append(entry)
            print(platform, cc.name, other["driver"], version, counts["calls"], "calls,",
                  len(picture["calls"]), "copy sites", flush=True)


def run(items, out, sysroot, report):
    report.update(client_sha256=digest(CLIENT), callers=[], links=[])
    for i, provider in enumerate(items):
        platform = provider["function"]["target"]
        folder = out / platform
        folder.mkdir(exist_ok=True)
        cfg = Namespace(out=folder, libuv=Path(provider["source"]).parents[1], windows=platform == "windows",
                        sysroot=sysroot)
        ids = [j for j, row in enumerate(items) if provider["profile"] == row["profile"]]
        build(cfg, i, items, ids, platform, report)
