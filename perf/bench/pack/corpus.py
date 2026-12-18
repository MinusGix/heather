"""Generate two local, blob-only Git pack workloads. Only read Git's own output."""
import hashlib
import io
import json
from pathlib import Path
import struct
import subprocess
import sys
import zlib

REV = "cc9d4249573760da79cdbc240546608e2adbc316"


def git(*args, data=None):
    return subprocess.check_output(["git", *args], input=data)


def objects(history):
    if history:
        lines = git("rev-list", "--objects", "-n", "512", REV, "--", "lib").splitlines()
        rows = [line for line in lines if line.endswith(b".hthr")]
        kinds = git("cat-file", "--batch-check=%(objecttype)",
                    data=b"".join(row.split()[0] + b"\n" for row in rows))
        return [row for row, kind in zip(rows, kinds.splitlines()) if kind == b"blob"]
    lines = git("ls-tree", "-r", REV, "lib").splitlines()
    return [row.split()[2] + b" " + row.split(b"\t", 1)[1]
            for row in lines if row.endswith(b".hthr")]


def apply_delta(raw, base, stats):
    stream = iter(raw)

    def size():
        value = shift = 0
        while True:
            b = next(stream)
            value |= (b & 127) << shift
            if not b & 128:
                return value
            shift += 7

    def fields(mask, width):
        # Each presence bit selects a byte in its original little-endian position.
        return sum(next(stream) << (8 * i) for i in range(width) if mask & (1 << i))

    assert size() == len(base)
    target = size()
    result = bytearray()
    for op in stream:
        assert op != 0
        if op & 128:
            start = fields(op, 4)
            length = fields(op >> 4, 3) or 65536
            assert start + length <= len(base)
            result.extend(base[start:start + length])
            stats["copied"] += length
        else:
            result.extend(next(stream) for _ in range(op))
            stats["inserted"] += op
    assert len(result) == target
    return result


def generate(path, history):
    rows = objects(history)
    expected = {row.split()[0] for row in rows}
    pack = git("pack-objects", "--stdout", "--delta-base-offset", "--no-reuse-delta",
               "--no-reuse-object", "--threads=1", data=b"\n".join(rows) + b"\n")
    assert hashlib.sha1(pack[:-20]).digest() == pack[-20:]
    source = io.BytesIO(pack)
    magic, version, count = struct.unpack(">4sII", source.read(12))
    assert magic == b"PACK" and version == 2 and count == len(expected) > 0
    stats = dict(objects=count, compressed=0, inflated=0, blobs=0, deltas=0,
                 instructions=0, depth=0, copied=0, inserted=0)
    blobs = {}

    def byte():
        return source.read(1)[0]

    with path.open("wb") as output:
        for _ in range(count):
            entry = source.tell()
            b = byte()
            kind, size, shift = (b >> 4) & 7, b & 15, 4
            while b & 128:
                b = byte()
                size |= (b & 127) << shift
                shift += 7
            assert kind in (3, 6)  # blob or OFS_DELTA
            if kind == 6:
                b = byte()
                offset = b & 127
                while b & 128:
                    b = byte()
                    offset = ((offset + 1) << 7) | (b & 127)

            start = source.tell()
            decoder = zlib.decompressobj()
            raw = bytearray()
            while not decoder.eof:
                chunk = source.read(16384)
                assert chunk
                raw.extend(decoder.decompress(chunk))
            assert len(raw) == size
            source.seek(-len(decoder.unused_data), 1)
            stream = pack[start:source.tell()]
            output.write(struct.pack("<II", len(stream), size))
            output.write(stream)
            stats["compressed"] += len(stream)
            stats["inflated"] += size

            blob, depth = raw, 0
            if kind == 6:
                base, depth = blobs[entry - offset]
                depth += 1
                blob = apply_delta(raw, base, stats)
                stats["deltas"] += 1
                stats["instructions"] += size
            blobs[entry] = blob, depth
            stats["depth"] = max(stats["depth"], depth)
            stats["blobs"] += len(blob)
            oid = hashlib.sha1(b"blob %d\0" % len(blob) + blob).hexdigest().encode()
            expected.remove(oid)
        assert not expected and source.tell() == len(pack) - 20
    print(path.stem, json.dumps(stats), file=sys.stderr)


if __name__ == "__main__":
    if not __debug__:
        sys.exit("Run without -O. This diagnostic requires assertions.")
    if git("rev-parse", "--is-shallow-repository").strip() != b"false":
        sys.exit("The pinned history workload requires a full Heather checkout.")
    out = Path(sys.argv[1])
    generate(out / "snapshot.bin", False)
    generate(out / "history.bin", True)
