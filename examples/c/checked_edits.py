"""Time checked edits and verify recovery against an independent proof export."""

import os
from pathlib import Path
from statistics import median
import subprocess
import tempfile

from k1 import ROOT, require
from lift_libuv import digest
from rapid import EXAMPLES


def exercise(dest, proof, rounds, ok, bad, sequence, errors):
    """Replay the initial buffer, alternate errors with repairs, export only the final repair."""
    require(rounds >= 1 and set(sequence) == set(ok) | set(bad) and len(sequence) == len(ok) + len(bad)
            and not set(ok) & set(bad) and bad.keys() == errors.keys(), "wrong edit schedule")
    require(len(set((*ok.values(), *bad.values()))) == len(ok) + len(bad), "duplicate edit")
    final = sequence[-1]
    require(final in ok and sequence[-2] in bad, "must finish with a repair")
    template = dest / "client.hthr"
    require(digest(template) == proof["sha256"], "unexpected client")
    with tempfile.TemporaryDirectory(dir=dest) as tmp:
        folder = Path(tmp)
        paths = {}
        for key, src in {**ok, **bad}.items():
            item = folder / (key + ".hthr")
            item.write_text(src)
            paths[key] = item
        # The last submission is the formatted and independently replayed template.
        # Check that no earlier edit or rejected buffer produces a file.
        order = [final] + sequence * rounds
        requests = [paths[k] for k in order[:-1]] + [template]
        saved = folder / "saved"
        response = subprocess.run(["scripts/capped", EXAMPLES / "proof_edit", template,
                                   "--out", saved, "--only", template],
                                  input="".join(f"{path}\n" for path in requests), cwd=ROOT,
                                  env={**os.environ, "CPU_SECONDS": "1800"},
                                  capture_output=True, text=True)
        for key, error in errors.items():
            require(response.stderr.count(f"{paths[key]}: {error}") == rounds,
                    f"expected {error} for {key}: {response.stderr[:1600]}")
        lines = response.stdout.splitlines()
        require(response.returncode == 1 and len(lines) == len(order) + 1
                and response.stderr.rstrip().endswith(f"{rounds * len(bad)} buffers rejected"),
                response.stderr[:1600] or "unexpected proof_edit response")
        ready, shared, opening = lines[0].split("\t")
        require(ready == "ready" and int(shared) > 0, "wrong startup response")
        timings = {key: [] for key in ok}
        rejected = {key: 0 for key in bad}
        for i, (line, key) in enumerate(zip(lines[1:], order), 1):
            fields = line.split("\t")
            require(int(fields[1]) == i, f"wrong request at {key}")
            if key in bad:
                require(fields == ["rejected", str(i)], f"{key} was accepted")
                rejected[key] += 1
            else:
                require(len(fields) == 4 and fields[0] == "checked" and int(fields[2]) == 1, f"{key}: {line}")
                if i == 1:
                    first = int(fields[3])
                else:
                    timings[key].append(int(fields[3]))
        target = saved / f"{len(order)}.k1"
        require(list(saved.iterdir()) == [target] and digest(target) == proof["wire_sha256"],
                "post-error export differs from fresh proof")
        require(int(shared) + 1 == proof["arena"]["entries"], "mismatched client size")
        print("  repaired export matches the independently replayed proof", flush=True)
        samples = [v for values in timings.values() for v in values]
        print(f"  {len(samples)} changes {median(samples) / 1000:.3f} ms median, "
              f"{sum(rejected.values())} rejected", flush=True)
        return dict(imports=int(shared), startup_us=int(opening), first_us=first,
                    median_us=median(samples), times_us=timings, rejected=rejected, order=sequence)
