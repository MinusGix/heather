#!/usr/bin/env python3
"""Run the one-request example in real libuv loops using both versions of each threadpool."""

import os
import re
import subprocess

from flags import unique
from k1 import HERE, require
from lift_libuv import digest, save
from owner_clients import load
import queue_completions
from read import sha256


CLIENT = HERE / "threadpool/delivery.c"


def callback(src):
    return list(unique(re.finditer(rb"^void delivered\([^;{}]*\)\s*\{[^{}]*\}", src, re.M),
                       "application callback").span())


def compile_client(cc, flags, source, caller):
    expanded = caller.with_suffix(".i")
    cc.run(*flags, "-E", source, "-o", expanded)
    cc.run(cc.cc, *cc.flags, "-std=gnu11", "-O2", "-fno-strict-aliasing",
           "-Wall", "-Wextra", "-Werror", "-Wno-unused-parameter", "-c", expanded, "-o", caller)
    data = expanded.read_bytes()
    start, end = callback(data)
    return dict(expanded=sha256(data), span=[start, end], application=sha256(data[start:end]))


def check_trace(image, lines):
    require(len(lines) == 128, f"incomplete run of {image}")
    for i, line in enumerate(lines):
        expected = f"{i + 1} {i % 2} 0 {'null' if i % 2 else 'token'}"
        require(line == expected, f"{image} got {line}, expected {expected}")


def observe(cc, image, mapping, platform, caller):
    row = load(caller, "delivered", image, mapping)
    require(row["object_sha256"] == digest(caller) and row["linked"]["sha256"] == digest(image)
            and row["linked"]["map_sha256"] == digest(mapping), "changed application image")
    record = image.with_suffix(".json")
    save(record, row)
    proc = subprocess.run([*cc.runner, image], capture_output=True, text=True,
                          timeout=90, env=dict(os.environ, UV_THREADPOOL_SIZE="1"))
    lines = proc.stdout.splitlines()
    require(proc.returncode == 0, (proc.returncode, proc.stderr, lines[-1:]))
    check_trace(image, lines)
    trace = image.with_suffix(".trace")
    trace.write_text(proc.stdout)
    print(platform, cc.name, image.stem, len(lines), "returns", *lines[:2], flush=True)
    return dict(returns=len(lines), trace=digest(trace), record=digest(record),
                delivered=row["bytes_sha256"], at=row["linked"]["address"])


def run(args):
    queue_completions.run(args, source=CLIENT, compile_client=compile_client, observe=observe)


if __name__ == "__main__":
    queue_completions.main(__doc__, run)
