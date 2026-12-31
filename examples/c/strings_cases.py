"""Generate defined calls to two versions of strscpy and predict both answers."""

from collections import Counter
import struct

from k1 import require


def cases():
    # Every placement of two capacity-byte ranges, including one-past
    # at zero, and every pattern of NULs in an eight-byte allocation.
    for n in range(9):
        for s in range(9 - n):
            for d in range(9 - n):
                for mask in range(256):
                    data = bytes(129 + i if mask & (1 << i) else 0 for i in range(8))
                    yield d, s, n, 0, data
                # Periodic and nearly periodic data distinguish length
                # agreement from agreement of the surviving prefix.
                for gap in range(1, 8):
                    yield d, s, n, 0, bytes(1 + i % gap for i in range(8))
    for k in range(256):
        yield 0, 0, 8, 1, bytes([1 + k % 255] * 7 + [k])
    for i in range(8):
        for d in range(i + 1):
            data = b"A" * i + bytes(8 - i)
            for kind in (0, 2):
                yield d, d, 255, kind, data
    yield 0, 0, 0, 3, bytes(8)
    yield 1, 0, 4, 0, b"AB\0CDxyz"
    yield 0, 1, 4, 0, b"AB\0CDxyz"


def observe(d, s, n, kind, data, err, forward):
    """Use the original cells and the proved periodic index, without iterating the C stores."""
    if not n:
        return 0, data if kind == 0 else bytes(8)
    gap = d - s if forward and kind == 0 and d > s else 0
    source = bytes(data[s + (i % gap if gap else i)] for i in range(min(n, 8 - s)))
    k = source.find(0)
    require(k >= 0 or len(source) == n, "test would require an inaccessible byte")
    size = n if k == -1 else k + 1
    require(d + size <= 8, "test would require an inaccessible destination")
    dst = data if kind == 0 else b"\xa5" * 8
    out = dst[:d] + source[:size - 1] + b"\0" + dst[d + size:]
    return (err if k == -1 else k), out


def safe(d, s, n, kind, data, keep):
    """Call.Safe on the incoming cells, independently of either result."""
    if not n or kind != 0 or d <= s:
        return True
    gap = d - s
    if n <= gap or 0 in data[s:d]:
        return True
    if n == 255 or s + n > len(data):
        return False
    # The shared buffers in this test are completely initialized.
    # All indices fit ssize_t, so a last-position NUL changes the return.
    return data[s:s + n - 1 - gap] == data[d:s + n - 1] and (not keep or data[s + n - 1] != 0)


def vectors(windows):
    inputs, forward, scan = bytearray(), bytearray(), bytearray()
    counts = Counter()
    err = -4093 if windows else -7
    for d, s, n, kind, data in cases():
        inputs.extend(bytes([d, s, n, kind]) + data)
        a, x = observe(d, s, n, kind, data, err, True)
        b, y = observe(d, s, n, kind, data, err, False)
        require(safe(d, s, n, kind, data, True) == ((a, x) == (b, y)), "replacement rule mismatch")
        require(safe(d, s, n, kind, data, False) == (x == y), "memory rule mismatch")
        forward.extend(struct.pack("<q8s", a, x))
        scan.extend(struct.pack("<q8s", b, y))
        counts["calls"] += 1
        counts["truncated"] += a == err
        counts["fresh"] += kind == 1
        counts["null"] += kind == 3
        counts["size_max"] += n == 255
        counts["right_overlap"] += kind == 0 and 0 < d - s < n
        counts["accepted_overlap"] += kind == 0 and 0 < d - s < n and (a, x) == (b, y)
        counts["return_only"] += a != b and x == y
        counts["memory_only"] += a == b and x != y
        counts["both"] += a != b and x != y
        if a != b or x != y:
            require(kind == 0 and 0 < d - s < n, "unexpected difference without forward overlap")
        if data == b"AB\0CDxyz" and d == 1:
            require((a, x) == (err, b"AAAA\0xyz") and (b, y) == (2, b"AAB\0Dxyz"), "wrong overlap example")
    return inputs, {"forward": forward, "scan": scan}, dict(counts)
