"""Check every converted lib/**/*.hthr with the debug heather-k1 CLI."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import runpy
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[3]
CLI = ROOT / "target/debug/heather-k1"
convert = runpy.run_path(str(ROOT / "scripts/k1-migrate.py"))["convert"]


def check(path):
    source = path.read_bytes().decode()
    converted, _, _ = convert(source)
    with TemporaryDirectory(dir=Path(__file__).parent) as directory:
        file = Path(directory) / path.name
        file.write_bytes(converted.encode())
        for stage, command in [("parse", ["parse", file]), ("fmt", ["fmt", file]),
                               ("reparse", ["parse", file]), ("check", ["fmt", file, "--check"])]:
            result = subprocess.run([CLI, *command], capture_output=True)
            if result.returncode:
                print(path, stage, result.stderr.decode(), flush=True)
                return None
            if stage == "fmt":
                file.write_bytes(result.stdout)
    return len(source.splitlines())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=4, help="parallel workers (default 4)")
    args = parser.parse_args()
    files = sorted((ROOT / "lib").rglob("*.hthr"))
    if not files or not CLI.is_file():
        parser.error("requires lib sources and cargo build --bin heather-k1")
    with ProcessPoolExecutor(args.jobs) as pool:
        results = list(pool.map(check, files))
    if None in results:
        raise SystemExit(f"{results.count(None)}/{len(files)} failed")
    lines = sum(results)
    print(f"{len(files)}/{len(files)} files ({lines:,} source lines) passed parse, fmt, reparse, fmt --check")
