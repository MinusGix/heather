"""Independent release CLI audit. Run from the workspace root after cargo build."""

import hashlib
import json
from pathlib import Path
import re
from statistics import median
import subprocess
from tempfile import TemporaryDirectory

CLI = Path("target/release/heather-k1").resolve()
KERNELS = """
sum count_zero find_zero fill_u64 add_inplace copy_slice reverse_inplace
axpy_inplace clamp_inplace scale_inplace square_inplace zero_u64 cap_inplace
floor_inplace dot_product memcmp_u64
""".split()


def call(*args, error=None):
    result = subprocess.run([CLI, *args], text=True, capture_output=True)
    if error is None:
        result.check_returncode()
    elif result.returncode == 0 or error not in result.stderr:
        raise AssertionError((args, result))
    return result.stdout


def measure(proof, entries):
    samples = [[], []]
    for i in range(5):
        for arena in (i % 2, 1 - i % 2):
            line = call("replay", proof, *(["--arena"] if arena else []))
            assert f"replayed {entries} entries" in line and "axioms" not in line
            samples[arena].append(float(re.search(r"\(([0-9.]+) ms", line)[1]))
    return tuple(map(median, samples))


def audit(prefix, other):
    obj = prefix.with_suffix(".o")
    cert = prefix.with_suffix(".cert")
    proof = prefix.with_suffix(".cert.k1w")
    verify = ["verify-cert", "--obj", obj, "--emit-c", prefix.with_suffix(".c"),
              "--cert", cert, "--json"]
    report = json.loads(call(*verify))
    assert report["verified"] and report["kernel"] == prefix.name
    assert report == json.loads(call(*verify, "--oracle"))
    assert subprocess.check_output(["nm", "-u", obj]) == b""
    text = subprocess.check_output(
        ["objcopy", "-O", "binary", "-j", ".text", obj, "/dev/stdout"]
    )
    raw = obj.read_bytes()
    start = raw.index(text)
    wire = proof.read_bytes()
    assert "declaration_sha256=" + hashlib.sha256(wire).hexdigest() in cert.read_text()
    oracle, arena = measure(proof, report["theorem"] + 1)

    def reject(path, replacement, error):
        original = path.read_bytes()
        try:
            path.write_bytes(replacement)
            call(*verify, error=error)
        finally:
            path.write_bytes(original)

    for offset in (start, start + len(text) - 1):
        bad = bytearray(raw)
        bad[offset] ^= 1
        reject(obj, bad, "object mismatch")
    reject(obj, other.with_suffix(".o").read_bytes(), "object mismatch")
    reject(proof, other.with_suffix(".cert.k1w").read_bytes(), "proof mismatch")
    reject(proof, wire[:-1] + bytes([wire[-1] ^ 1]), "proof mismatch")
    print(prefix.name, report["coverage"], report["nodes"], len(text),
          oracle, arena, f"{oracle / arena:.2f}x", "5/5", flush=True)


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        paths = [Path(directory) / kernel for kernel in KERNELS]
        for path in paths:
            call("build", "--owned", path.name, "--obj", path.with_suffix(".o"),
                 "--emit-c", path.with_suffix(".c"), "--cert", path.with_suffix(".cert"))
        for index, path in enumerate(paths):
            audit(path, paths[index - 1])
