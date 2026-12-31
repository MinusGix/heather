"""Cross-link each compatible client and provider, checking calls and linked bytes."""

from argparse import Namespace
from pathlib import Path

from due_select import NAME
from flag_clients import digest, direct
from k1 import HERE, require
from libuv import Build
from read import invoke, sha256


def providers(rows, windows, sysroot, folder):
    roots = {Path(r["source"]).parents[1] for r in rows}
    root, = roots
    cfg = Namespace(libuv=root, out=folder, windows=windows, sysroot=sysroot)
    for clang, r in zip((False, True), rows, strict=True):
        cc = Build(cfg, clang)
        require(Path(cc.cc).resolve() == Path(r["preprocess"][0]).resolve(), "unexpected provider compiler")
        library = Path(r["directory"]) / "libuv.a"
        obj = Path(r["object"])
        members = invoke(["ar", "t", library]).splitlines()
        require(members.count(obj.name.encode()) == 1 and digest(obj) == r["object_sha256"]
                == sha256(invoke(["ar", "p", library, obj.name])), "changed timer in archive")
        yield cc, r, library, digest(library)


def clients(folder, rows, sysroot):
    folder.mkdir()
    windows = rows[0]["abi"] == "windows"
    sources = list(providers(rows, windows, sysroot, folder))
    outcomes = []
    src = HERE / "due/client.c"
    for caller, _, _, _ in sources:
        obj = folder / (caller.name + caller.object)
        command = [caller.cc, *caller.flags, "-std=gnu11", "-fno-strict-aliasing", "-Wall", "-Wextra", "-Werror",
                   "-O1", "-I" + str(caller.source / "include"), "-c", str(src), "-o", str(obj)]
        invoke(command)
        before = digest(obj)
        for cc, provider, library, archive_hash in sources:
            choices = [("before", provider, [])]
            if "edit" in provider:
                choices.append(("after", provider["edit"], [provider["edit"]["object"]]))
            for when, row, replacement in choices:
                # The edited member precedes the archive. Check the linked
                # destination and its actual bytes for both link choices.
                exe = folder / (f"{caller.name}_{cc.name}_{when}" + caller.suffix)
                link = [caller.cc, *caller.flags, str(obj), *replacement, str(library), *caller.link,
                        *caller.libraries, "-o", str(exe)]
                invoke(link)
                require(digest(obj) == before and digest(library) == archive_hash
                        and digest(Path(row["object"])) == row["object_sha256"], "changed link inputs")
                image = direct(exe, windows, {"functions": {NAME: row}}, {NAME: 1})
                answer = invoke([*caller.runner, exe.resolve()]).decode("ascii").strip()
                require(answer == "65792 synthetic pairs and 3 live timers" and digest(exe) == image["sha256"],
                        "unexpected execution")
                outcomes.append(dict(**image, caller=caller.name, provider=cc.name, version=when, compile=command,
                                     source_sha256=digest(src), client_sha256=before, link=link, library=str(library),
                                     archive_sha256=archive_hash, object_sha256=row["object_sha256"], calls=65795,
                                     stdout=answer))
                print(caller.name, "calls", cc.name, when, answer, flush=True)
    return outcomes
