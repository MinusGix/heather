"""Validate full pinned inputs or regenerate a projection offline."""
import argparse
import hashlib
import json
from pathlib import Path


def facts(text, pins):
    sources = json.loads(text)
    if sources.keys() != pins.keys():
        raise ValueError("unexpected set of web sources")
    for name, (repo, revision, file, digest) in pins.items():
        entry = sources[name]
        if (entry["sha256"] != digest or entry["source"] != f"https://github.com/{repo}/blob/{revision}/{file}"):
            raise ValueError(f"unexpected pin for {name}")
    return {name: entry["facts"] for name, entry in sources.items()}


def snapshot(path, digest):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"changed {path.name}, compare upstream files")
    return data.decode("utf-8")


def check(description, pins, extract, path, digest, generate):
    parser = argparse.ArgumentParser(description=description)
    parser.add_argument("--write", action="store_true", help="write the derived files")
    for name, (repo, revision, file, _) in pins.items():
        parser.add_argument("--" + name, type=Path, help=f"{repo}@{revision}/{file}")
    args = parser.parse_args()
    paths = {name: getattr(args, name) for name in pins if getattr(args, name)}
    if paths and paths.keys() != pins.keys():
        parser.error("provide all sources together: " + ", ".join("--" + name for name in pins))
    text = extract({name: file.read_bytes() for name, file in paths.items()}) if paths else snapshot(path, digest)
    if hashlib.sha256(text.encode()).hexdigest() != digest:
        raise ValueError(f"unexpected projection for {path.name}")
    for file, contents in {path: text, **generate(text)}.items():
        if args.write:
            file.write_text(contents, encoding="utf-8")
        elif file.read_bytes() != contents.encode():
            raise ValueError(f"{file.name} is stale")
