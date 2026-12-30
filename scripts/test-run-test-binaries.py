#!/usr/bin/env python3
"""Offline checks for scripts/run-test-binaries, with shell commands as binaries."""

import contextlib
import importlib.machinery
import importlib.util
import io
import os
from pathlib import Path
import re
import sys
import tempfile
import time
import unittest
from unittest.mock import patch

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent


def script(name):
    loader = importlib.machinery.SourceFileLoader(name.replace("-", "_"), str(HERE / name))
    module = importlib.util.module_from_spec(importlib.util.spec_from_loader(loader.name, loader))
    loader.exec_module(module)
    return module


runner = script("run-test-binaries")
sentinel = script("sentinel")

PASS = "echo 'test result: ok. 2 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s'"
FAIL = "echo 'test result: FAILED. 1 passed; 1 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s'; exit 101"


def job(name, script):
    return dict(name=name, argv=["sh", "-c", script], cwd=os.getcwd(), env=dict(os.environ))


def run(scripts, width=2, times=None):
    out = io.StringIO()
    with contextlib.redirect_stdout(out):
        done = runner.run([job(name, script) for name, script in scripts.items()], width, {} if times is None else times)
        code = runner.verdict(done)
    return {j["name"]: j["state"] for j in done}, code, out.getvalue()


class Runner(unittest.TestCase):
    def test_live_pids_only_in_our_own_leaf_group(self):
        here = str(os.getpid())
        other = str(os.getpid() + 1)
        with tempfile.TemporaryDirectory() as d, patch.object(os, "listdir", return_value=["self", "1", "2"]):
            group = Path(d)
            self.assertEqual(set(runner.process_ids(group)), {"1", "2"})
            stat = group / "cgroup.stat"
            members = group / "cgroup.procs"
            stat.write_text("nr_descendants 0\n")
            members.write_text(f"{other}\n")
            self.assertEqual(set(runner.process_ids(group)), {"1", "2"})
            # A migrating task can occur twice. Do not count its RSS twice.
            members.write_text(f"{here}\n{other}\n{other}\n")
            self.assertCountEqual(runner.process_ids(group), [here, other])
            stat.write_text("nr_descendants 1\n")
            self.assertEqual(set(runner.process_ids(group)), {"1", "2"})

    def test_exit_status(self):
        self.assertEqual(run(dict(a=PASS, b=PASS))[:2], (dict(a="PASS", b="PASS"), 0))
        states, code, out = run({"a": PASS, "doc tests": FAIL})
        self.assertEqual((states, code), ({"a": "PASS", "doc tests": "FAIL"}, 101))
        self.assertIn("FAIL: doc tests", out)
        self.assertEqual(sentinel.read_suite(code, out)["failed_targets"], ["doc tests"])

    def test_a_binary_without_results_is_never_a_pass(self):
        # Killed, exiting early with success, and failing with no failed test.
        for script in ("kill -9 $$", "exit 0", PASS + "; exit 101"):
            states, code, _ = run(dict(a=script, b=FAIL))
            self.assertEqual((states["a"], code), ("INCOMPLETE", 102), script)

    def test_output_stays_together(self):
        text = run(dict(a="echo a1; sleep 0.3; echo a2;" + PASS, b="echo b1; sleep 0.3; echo b2;" + PASS))[2]
        self.assertIn("a1\na2\n", text)
        self.assertIn("b1\nb2\n", text)

    def test_longest_first_within_the_width(self):
        with tempfile.TemporaryDirectory() as d:
            step = f"echo $0 >> {d}/order; sleep 0.2; {PASS}"
            jobs = {name: step.replace("$0", name) for name in ("short", "long", "new")}
            times = dict(short=(1, 0), long=(9, 0))
            run(jobs, width=1, times=times)
            self.assertEqual(Path(d, "order").read_text().split(), ["new", "long", "short"])
            self.assertEqual(set(times), set(jobs))

    def test_memory_holds_a_binary_back(self):
        with tempfile.TemporaryDirectory() as d:
            step = f"mkdir {d}/busy && sleep 0.3 && rmdir {d}/busy && {PASS}"
            with patch.object(runner, "available", return_value=runner.RESERVE + runner.UNKNOWN):
                self.assertEqual(run(dict(a=step, b=step, c=step), width=3)[1], 0)
            # Together they do run at once: only one can make the directory.
            with patch.object(runner, "available", return_value=100 * runner.GIB):
                self.assertEqual(run(dict(a=step, b=step, c=step), width=3)[1], 102)

    def test_the_parts_are_the_whole(self):
        with contextlib.chdir(HERE.parent):
            files = [str(path) for path in Path("crates").glob("*/tests/*.rs")]
            parts = {part: {file for file in files if runner.part_of(file) == part} for part in runner.PARTS}
            self.assertTrue(all(parts.values()), parts)
            built = {part: runner.build_arguments(part) for part in runner.PARTS}
            # What a part runs, it builds.
            for part, mine in parts.items():
                words = built[part]
                for file in mine:
                    crate, _, name = file.partition("/tests/")
                    named = {words[i + 1] for i, word in enumerate(words) if word == "--test"}
                    crates = {words[i + 1] for i, word in enumerate(words) if word == ("--exclude" if part == "rest" else "-p")}
                    self.assertEqual(runner.package(crate) in crates, part != "rest", file)
                    self.assertTrue(name.removesuffix(".rs") in named or "--tests" in words, file)
            with patch.dict(runner.PARTS, race=["crates/k1-cli/tests/gone.rs"]), self.assertRaises(SystemExit):
                runner.build_arguments("race")
            # GitHub runs each of them.
            matrix = re.search(r"^ +part: \[(.*)\]$", Path(".github/workflows/web.yml").read_text(), re.M)[1]
            self.assertEqual(matrix.split(", "), list(runner.PARTS))

    def test_interrupt_stops_what_is_running(self):
        with tempfile.TemporaryDirectory() as d:
            began = time.time()
            real, first = runner.processes, [KeyboardInterrupt]

            def processes():
                if first:
                    raise first.pop()
                return real()

            out = io.StringIO()
            with patch.object(runner, "processes", processes), contextlib.redirect_stdout(out):
                with self.assertRaises(KeyboardInterrupt):
                    runner.run([job("a", f"(sleep 1; touch {d}/survived) & wait")], 1, {})
            self.assertIn("unfinished: a", out.getvalue())
            time.sleep(max(0, 1.2 - (time.time() - began)))
            self.assertFalse(Path(d, "survived").exists())


if __name__ == "__main__":
    unittest.main()
