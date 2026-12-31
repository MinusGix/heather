"""Relink one Clang reference. Compare the original and linked code for bank_realloc."""

from pathlib import Path

from grow_proof import select
from k1 import HERE, require
from linked_image import Image
from pool_build import measure, relative, trials
from read import invoke, sha256


VERSIONS = {"loop": (HERE / "transfer/memcpy.S", 24), "repeated": (HERE / "nested/repeated.S", 9)}
RENAME = ["objcopy", "--redefine-sym", "memcpy=bank_copy"]
# (displacement offset, end of instruction, offset of storage field).
# Include the two branches that cannot execute for a live, positive call.
DATA = [(33, 37, 0), (47, 51, 16), (65, 69, 16), (72, 76, 8), (79, 83, 0),
        (106, 111, 0), (116, 120, 0), (123, 127, 8), (132, 140, 0)]


def commands(out, data):
    hooks = data["inputs"]["clang"]["allocator"]
    gcc = data["inputs"]["gcc"]["caller"]["compile"][0]
    return [list(map(str, args)) for args in (
        [*RENAME, hooks["object"], out / "banks.o"],
        [gcc, "-c", VERSIONS["loop"][0], "-o", out / "memcpy.o"],
        [*RENAME, out / "memcpy.o", out / "loop.o"],
        [gcc, "-c", VERSIONS["repeated"][0], "-o", out / "repeated.o"])]


def binding(out, data):
    old = Path(data["inputs"]["clang"]["allocator"]["object"])
    new = out / "banks.o"

    def text(path):
        table = invoke(["objdump", "-h", path]).splitlines()
        row, = (line.split() for line in table if line.split()[1:2] == [b".text"])
        n, start = int(row[2], 16), int(row[5], 16)
        code = path.read_bytes()[start:start + n]
        require(len(code) == n > 0, "missing allocator text")
        return code

    def relocations(path):
        dump = invoke(["objdump", "-r", path])
        return dump[dump.index(b"RELOCATION RECORDS"):]

    code, refs = text(old), relocations(old)
    require(text(new) == code, "rebinding changed the allocator instructions")
    require(refs.count(b"memcpy-") == 1 and b"bank_copy" not in refs
            and refs.replace(b"memcpy-", b"bank_copy-") == relocations(new), "unexpected relocation edit")
    return {"commands": commands(out, data), "text_sha256": sha256(code), "original_relocs": sha256(refs),
            "relocs": sha256(relocations(new)), "inputs": {str(path): sha256(path.read_bytes())
            for path in [new, out / "memcpy.o", *(v[0] for v in VERSIONS.values()),
                         *(out / (v + ".o") for v in VERSIONS)]}}


def select_external(image, facts, version):
    pc, table = facts["callback"], facts["storage"]
    at, code = image.block(pc, 152, b"CODE")
    slots = [relative(pc, code, i, end, table + field) for i, end, field in DATA]
    target = image.address("bank_copy")
    where, provider = image.block(target, VERSIONS[version][1], b"CODE")
    call = relative(pc, code, 58, 62, target)
    return dict(**facts, version=version, body=code.hex(), body_offset=at, relative=slots[:5],
                other=slots[5:], call=call, target=target, provider=provider.hex(), copy_offset=where)


def unchanged(old, new):
    # The original direct call can resolve to a PLT entry. Compare
    # instructions modulo their measured four-byte relative operands.
    a, b = select(old)
    i, code = a.block(b["callback"], 152, b"CODE")
    for off, end, field in DATA:
        relative(b["callback"], code, off, end, b["storage"] + field)
    require(code[57] == 0xe8, "expected a direct call")

    def mask(raw, offsets):
        result = bytearray(raw)
        for start in offsets:
            result[start:start + 4] = bytes(4)
        return result

    changes = [58, *(d[0] for d in DATA)]
    head = [8 if old["library"] == "clang" else 7]
    require(mask(code, changes) == mask(bytes.fromhex(new["body"]), changes), "callback instructions changed")
    require(mask(bytes.fromhex(b["head"]), head) == mask(bytes.fromhex(new["head"]), head),
            "wrapper instructions changed")
    return {"exe": b["exe"], "offset": i, "callback": b["callback"], "body": code.hex(),
            "head": b["head"], "call_target": b["callback"] + 62 + int.from_bytes(code[58:62], "little", signed=True)}


def pairs(out, data, build):
    hooks = data["inputs"]["clang"]["allocator"]
    rows = []
    for old in data["images"]:
        if old["allocator"] != "clang":
            continue
        caller = old["library"]
        lib = data["inputs"][caller]["library"]
        for version in VERSIONS:
            name = caller + "_" + version
            exe, log = out / name, out / (name + ".txt")
            cmd = old["link"]
            at = cmd.index(hooks["object"])
            require(cmd[-2:] == ["-o", old["exe"]["image"]] and cmd.count(hooks["object"]) == 1
                    and lib["archive"] in cmd, "wrong link inputs")
            link = [*cmd[:at], str(out / "banks.o"), str(out / (version + ".o")), *cmd[at + 1:-1], str(exe)]
            if build:
                invoke(link)
            image = Image(exe, "linux")
            new = dict(old, site=measure(image, lib, hooks), exe=image.identity())
            row = select_external(*select(new), version)
            original = unchanged(old, row)
            if build:
                log.write_bytes(invoke([exe]))
            result = log.read_bytes()
            seen = trials(result)
            require(sha256(result) == old["trials_sha256"], "different client result")
            if build:
                print(name, seen, flush=True)
            rows.append(dict(**row, original=original, link=link, trials=seen, trials_sha256=sha256(result)))
    require(len(rows) == 4, "expected both wrappers with both copy providers")
    return rows


def rebuild(out, data):
    out.mkdir(parents=True)
    steps = commands(out, data)
    for cmd in steps:
        invoke(cmd)
    receipt = binding(out, data)
    return receipt, pairs(out, data, True)
