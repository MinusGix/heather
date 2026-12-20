"""Report arena benchmark medians from fresh example processes."""
import argparse
import statistics
import subprocess
from collections import defaultdict
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("binaries", type=Path, help="directory containing the built examples")
parser.add_argument("--parity", action="store_true",
                    help="run only the historical parity workloads (arena only)")
parser.add_argument("--quick", action="store_true",
                    help="run one round and skip the 100k size")
args = parser.parse_args()
binaries = args.binaries.resolve()
samples = defaultdict(list)


def sample(workload, size, binary, *arguments):
    command = [binaries / binary, *map(str, arguments)]
    result = subprocess.check_output(command, text=True).split()
    values = result[3:4] if workload == "rollback" else result[2:5]
    samples[workload, size].append(list(map(float, values)))


for round_id in range(1 if args.quick else 7):
    for n in (10000,) if args.quick else (10000, 100000):
        sample("single", n, "single", "new", n)
        sample("rollback", n, "single", "rollback", n)
    if not args.parity:
        for workload in ("nested", "match", "mutual", "observe", "coind"):
            sample(workload, 5000, "features", "new", workload, 5000)
    for module in ("pair", "erased", "location", "option_result",
                   "relation_function", "certified_lookup", "logic"):
        sample("wave1", module, "wave1", "new", module, 11)
    print("completed round", round_id + 1, flush=True)

for key, runs in samples.items():
    print(*key, "arena", *map(statistics.median, zip(*runs)))
