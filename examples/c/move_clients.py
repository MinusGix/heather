"""Exercise the overlapping shift in four ordinary builds of libuv's inet.c."""

import json
from pathlib import Path

from due_select import compile_expanded
from flag_clients import digest
from k1 import HERE, require
from libuv import Build
from matrix import indexed
from read import invoke, sha256


def select(data):
    """Record the selected bytes. A separate reader checks what they say."""
    start = data.rfind(b"static int inet_pton6(")
    local = data.find(b"unsigned char tmp[sizeof(", start)
    end = data.find(b";", local)
    init = data.find(b"memset((tp = tmp)", start)
    stop = data.find(b"colonp =", init)
    lo = data.find(b"const int n = tp - colonp;", stop)
    hi = data.find(b"tp = endp;", lo)
    require(0 < start < local < end < init < stop < lo < hi and data.count(b"const int n = tp - colonp;") == 1,
            "expected the buffer initialization and compressed IPv6 suffix")
    return dict(declaration=[local, end + 1], initialize=[init, len(data[:stop].rstrip())],
                suffix=[lo, hi + len(b"tp = endp;")])


def revise(data, spans, clearing):
    lo, hi = spans["suffix"]
    part = data[lo:hi]
    begin = part.index(b"for (")
    end = part.index(b"tp = endp;")
    require(part.count(b"int i;") == 1 and part.count(b"for (") == 1 and begin < end,
            "expected the original reverse loop")
    edit = (part[:begin].replace(b"int i;", b"") +
            b"if (n != 0)\n      memmove(endp - n, colonp, (size_t)n);\n"
            b"    memset(colonp, 0, (size_t)(" + clearing + b"));\n    " + part[end:])
    return data[:lo] + edit + data[hi:]


def case_bytes(k):
    yield bytes(k)
    yield bytes(range(1, k + 1))
    for i in range(k):
        for x in range(1, 256):
            yield bytes(i) + bytes([x]) + bytes(k - i - 1)


def cases():
    """All 36 splits. Vary each occupied byte through every value."""
    inputs = bytearray()
    wanted = bytearray()
    wrong = bytearray()
    layouts = []
    for left in range(0, 16, 2):
        for n in range(0, 16 - left, 2):
            gap = 16 - left - n
            count = differs = 0
            for raw in case_bytes(left + n):
                text = raw[:left].hex(":", 2) + "::" + raw[left:].hex(":", 2)
                answer = raw[:left] + bytes(gap) + raw[left:]
                # Clearing n instead of the gap clears some of the new
                # destination exactly when the source and target overlap.
                other = answer[:left] + bytes(n) + answer[left + n:]
                inputs.extend((text + "\n").encode())
                wanted.extend((answer.hex() + "\n").encode())
                wrong.extend((other.hex() + "\n").encode())
                count += 1
                differs += answer != other
            require(bool(differs) == (n > gap), "the negative control needs a nonzero moved byte")
            layouts.append(dict(prefix=left, suffix=n, gap=gap, calls=count, changed=differs))
    return bytes(inputs), bytes(wanted), bytes(wrong), layouts


def text(path, folder):
    section = folder / (path.name + ".text")
    invoke(["objcopy", "-O", "binary", "--only-section=.text", path, section])
    return digest(section)


def collect(path, folder, cc):
    record = path.read_bytes()
    units = indexed(json.loads(record))
    (unit, functions), = [(u, f) for u, f in units.values() if Path(u["source"]).name == "inet.c"]
    original = Path(unit["object"])
    project = Path(unit["source"]).parents[1]
    directory = Path(unit["build"]["directory"])
    require(unit["profile"] == ("mingw" if cc.suffix else "linux") and project == cc.source
            and Path(unit["preprocess"][0]).resolve() == Path(cc.cc).resolve()
            and "uv_inet_pton" in functions and "inet_pton6" in functions, "different source, target or provider")
    require(digest(Path(unit["source"])) == unit["source_sha256"] and digest(original) == unit["object_sha256"],
            "changed source or object")
    archive = directory / "libuv.a"
    require(invoke(["ar", "t", archive]).splitlines().count(original.name.encode()) == 1 and
            sha256(invoke(["ar", "p", archive, original.name])) == digest(original), "changed archive member")
    data = invoke(unit["preprocess"], cwd=directory)
    require(sha256(data) == unit["input_sha256"], "changed expansion")
    spans = select(data)
    rows = {}
    folder.mkdir()
    probe = folder / "types.i"
    probe.write_bytes(data + b"""
_Static_assert((unsigned char)-1 == 255 && sizeof(struct in6_addr) == 16, "address bytes");
_Static_assert(sizeof(int) == 4 && (int)2147483647 == 2147483647, "count");
_Static_assert(sizeof(size_t) == 8 && (size_t)-1 > 0, "size_t");
_Static_assert(sizeof((unsigned char*)0 - (unsigned char*)0) == 8, "ptrdiff_t");
""")
    _, check_types = compile_expanded(unit, probe)
    for label, clearing in [("loop", None), ("gap", b"endp - tp"), ("count", b"n"),
                            ("shorter", b"n < endp - tp ? n : endp - tp")]:
        expanded = data if clearing is None else revise(data, spans, clearing)
        source = folder / (label + ".i")
        source.write_bytes(expanded)
        obj, command = compile_expanded(unit, source)
        section = text(obj, folder)
        if clearing is None:
            require(text(original, folder) == section, "recompiling the original expansion changed .text")
        actual = obj if clearing else original
        rows[label] = dict(expansion=str(source), input_sha256=sha256(expanded), ranges=select(expanded),
                           object=str(actual), object_sha256=digest(actual), command=command,
                           recompiled_sha256=digest(obj), text_sha256=section)
    return dict(inventory=str(path), inventory_sha256=sha256(record), directory=str(directory),
                driver=cc.name, profile=unit["profile"], source=unit["source"], source_sha256=unit["source_sha256"],
                entry=unit["entry"], preprocess=unit["preprocess"], archive=str(archive), archive_sha256=digest(archive),
                versions=rows, check_types=check_types, probe_sha256=digest(probe))


def run_builds(cfg, report):
    inputs, wanted, wrong, layouts = cases()
    report.update(layouts=layouts, inputs_sha256=sha256(inputs), expected_sha256=sha256(wanted),
                  control_sha256=sha256(wrong), providers=[], clients=[])
    calls = sum(row["calls"] for row in layouts)
    changed = sum(row["changed"] for row in layouts)
    compilers = [Build(cfg, clang) for clang in (False, True)]
    for cc in compilers:
        path = cfg.build / cc.name / "extended/inventory.json"
        report["providers"].append(collect(path, cfg.out / cc.name, cc))
    src = HERE / "move/client.c"
    for caller in compilers:
        obj = cfg.out / ("call_" + caller.name + caller.object)
        command = [caller.cc, *caller.flags, "-std=gnu11", "-Wall", "-Wextra", "-Werror", "-O2",
                   "-I" + str(caller.source / "include"), "-c", str(src), "-o", str(obj)]
        invoke(command)
        client = digest(obj)
        for row in report["providers"]:
            for label, item in row["versions"].items():
                exe = cfg.out / ("_".join((caller.name, row["driver"], label)) + caller.suffix)
                replacement = [] if label == "loop" else [item["object"]]
                link = [caller.cc, *caller.flags, str(obj), *replacement, row["archive"], *caller.link,
                        *caller.libraries, "-o", str(exe)]
                invoke(link)
                require(digest(obj) == client and digest(Path(row["archive"])) == row["archive_sha256"]
                        and digest(Path(item["object"])) == item["object_sha256"], "changed link inputs")
                image = digest(exe)
                answer = invoke([*caller.runner, exe], inputs).replace(b"\r\n", b"\n")
                require(answer == (wrong if label == "count" else wanted) and digest(exe) == image,
                        f"unexpected answer or executable at {exe}")
                changes = changed if label == "count" else 0
                report["clients"].append(dict(caller=caller.name, provider=row["driver"], version=label,
                                              source_sha256=digest(src), compile=command, client_sha256=client,
                                              link=link, image_sha256=image, result_sha256=sha256(answer),
                                              calls=calls, changes=changes))
                print(caller.name, row["driver"], label, calls, "calls", changes, "changes", flush=True)
