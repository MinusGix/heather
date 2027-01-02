#!/usr/bin/env python3
"""Offline checks for scripts/run-test-binaries, with shell commands as binaries."""

import contextlib
import importlib.machinery
import importlib.util
import io
import os
from pathlib import Path
import re
import subprocess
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

    def test_runner_interrupted_after_a_failure(self):
        # The runner itself can die before printing the last binary's results.
        with tempfile.TemporaryDirectory() as d:
            scripts = Path(d) / "scripts"
            scripts.mkdir()
            (scripts / "test").write_bytes((HERE / "test").read_bytes())
            (scripts / "master-status").write_text("#!/bin/sh\nexit 0\n")
            (scripts / "master-status").chmod(0o755)
            stub = scripts / "run-test-binaries"
            for code in (101, 102, 137):
                stub.write_text('#!/bin/sh\n[ "$3" = --build ] && exit 0\n' + FAIL.replace("exit 101", f"exit {code}") + "\n")
                stub.chmod(0o755)
                run = subprocess.run(["bash", scripts / "test", "--part", "race"], cwd=d,
                                     text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
                self.assertEqual(run.returncode, code, run.stdout)
                self.assertEqual("== suite: 1 passed, 1 failed, 0 ignored ==" in run.stdout, code == 101, run.stdout)
                self.assertEqual("== suite: INCOMPLETE" in run.stdout, code != 101, run.stdout)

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

    def test_cold_heavy_binaries_go_first_and_light_binaries_parallelize(self):
        with tempfile.TemporaryDirectory() as d:
            heavy = "crates/k1-cli/tests/objects.rs"
            long_light = "crates/syntax-v2/tests/format_source.rs"
            very_heavy = "crates/k1-corpus/tests/k1_in_k1.rs"
            step = f"echo $0 >> {d}/order; {PASS}"
            jobs = {
                "light": step.replace("$0", "light"),
                long_light: step.replace("$0", "long_light"),
                heavy: step.replace("$0", "heavy"),
                "known": step.replace("$0", "known"),
            }
            run(jobs, width=1, times={"known": (99, 0)})
            self.assertEqual(Path(d, "order").read_text().split(), ["heavy", "long_light", "light", "known"])
            self.assertGreater(runner.cold_default(very_heavy)[1], runner.cold_default(heavy)[1])
            self.assertGreater(runner.cold_default(heavy)[1], runner.cold_default("light")[1])
            self.assertEqual(runner.cold_default(long_light)[1], runner.cold_default("light")[1])

    def test_samples_include_children_and_reused_pids(self):
        before = dict(runner.process_ids())
        parent = os.getpid()
        with subprocess.Popen(["cat"], stdin=subprocess.PIPE) as child:
            for reused in (False, True):
                if reused:
                    before[child.pid] = dict(runner.process_ids())[child.pid] + 1
                children, resident = runner.processes(before)
                self.assertNotIn(parent, resident)
                self.assertIn(child.pid, resident)
                self.assertIn(child.pid, runner.tree(parent, children))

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

            def processes(before):
                if first:
                    raise first.pop()
                return real(before)

            out = io.StringIO()
            with patch.object(runner, "processes", processes), contextlib.redirect_stdout(out):
                with self.assertRaises(KeyboardInterrupt):
                    runner.run([job("a", f"(sleep 1; touch {d}/survived) & wait")], 1, {})
            self.assertIn("unfinished: a", out.getvalue())
            time.sleep(max(0, 1.2 - (time.time() - began)))
            self.assertFalse(Path(d, "survived").exists())


if __name__ == "__main__":
    unittest.main()
