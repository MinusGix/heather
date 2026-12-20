"""Run with taskset -c CPU python3 examples/medians.py RELEASE_EXAMPLES [--parity]."""
import statistics
import subprocess
import sys
from collections import defaultdict
from pathlib import Path

binaries = Path(sys.argv[1]).resolve()
samples = defaultdict(list)
parity = "--parity" in sys.argv[2:]
engines = ["arena", "elab-v2"] if parity else ["master", "arena", "elab-v2"]


def sample(engine, workload, n):
    prefix = "master-" if engine == "master" else ""
    mode = "old" if engine == "elab-v2" else "new"
    if workload in ("single", "rollback"):
        if workload == "rollback":
            mode = "old-rollback" if mode == "old" else "rollback"
        command = [binaries / (prefix + "single"), mode, str(n)]
    elif workload == "wave1":
        command = [binaries / "wave1", mode, n, "11"]
    else:
        command = [binaries / (prefix + "features"), mode, workload, str(n)]
    result = subprocess.check_output(command, text=True).split()
    values = result[3:4] if workload == "rollback" else result[2:5]
    samples[workload, n, engine].append(list(map(float, values)))


for round_id in range(7):
    i = round_id % len(engines)
    order = engines[i:] + engines[:i]
    if not parity and round_id % 2:
        order.reverse()
    for n in (10000, 100000):
        for workload in ("single", "rollback"):
            for engine in order:
                sample(engine, workload, n)
    for workload in () if parity else ("nested", "match", "mutual", "observe", "coind"):
        for engine in order:
            sample(engine, workload, 5000)
    for module in ("pair", "erased", "location", "option_result",
                   "relation_function", "certified_lookup", "logic"):
        for engine in order:
            if engine != "master":
                sample(engine, "wave1", module)
    print("completed round", round_id + 1, flush=True)

for key, runs in samples.items():
    print(*key, *map(statistics.median, zip(*runs)))
