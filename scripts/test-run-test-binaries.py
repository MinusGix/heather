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

    def test_interrupted_runner_after_a_failure_leaves_the_suite_incomplete(self):
        # Exercise the real summary and sentinel with a stand-in for the
        # runner. The first binary completed, but the next one may not have.
        with tempfile.TemporaryDirectory() as d:
            scripts = Path(d, "scripts")
            scripts.mkdir()
            (scripts / "test").symlink_to(HERE / "test")
            report = scripts / "master-status"
            report.write_text("#!/bin/sh\nexit 0\n")
            report.chmod(0o755)
            stand_in = scripts / "run-test-binaries"
            for status, state in ((101, "red"), (102, "incomplete"), (137, "incomplete"), (143, "incomplete")):
                with self.subTest(status=status):
                    stand_in.write_text("#!/bin/sh\ncase $* in *--build) exit 0;; esac\n"
                                        f"({FAIL})\nexit {status}\n")
                    stand_in.chmod(0o755)
                    result = subprocess.run([scripts / "test", "--part", "rest"], capture_output=True, text=True)
                    self.assertEqual(result.returncode, status, result.stderr)
                    self.assertEqual(sentinel.read_suite(status, result.stdout)["state"], state, result.stdout)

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

    def test_live_pids_require_one_read_only_group_containing_the_runner(self):
        with tempfile.TemporaryDirectory() as d, patch.object(runner.os, "statvfs") as mount:
            group = Path(d)
            mount.return_value.f_flag = os.ST_RDONLY
            self.assertIsNone(runner.live_pids(group))
            (group / "cgroup.stat").write_text("nr_descendants 0\nnr_dying_descendants 0\n")
            me, other = str(os.getpid()), str(os.getpid() + 1)
            (group / "cgroup.procs").write_text(f"{other}\n")
            self.assertIsNone(runner.live_pids(group))
            (group / "cgroup.procs").write_text(f"{other}\n{me}\n{other}\n")
            self.assertEqual(runner.live_pids(group), {me, other})
            (group / "cgroup.stat").write_text("nr_descendants 1\nnr_dying_descendants 0\n")
            self.assertIsNone(runner.live_pids(group))
            (group / "cgroup.stat").write_text("nr_descendants 0\n")
            mount.return_value.f_flag = 0
            self.assertIsNone(runner.live_pids(group))

    def test_sampling_a_live_group_does_not_walk_proc(self):
        me = os.getpid()
        with patch.object(runner, "live_pids", return_value={str(me)}), patch.object(runner.os, "scandir") as scan:
            children, rss = runner.processes(set())
            self.assertIn(me, children[os.getppid()])
            self.assertGreater(rss[me], 0)
            scan.assert_not_called()
            runner.processes()
            scan.assert_called_once_with("/proc")

    def test_one_memory_read_per_choice(self):
        waiting = [dict(need=4), dict(need=3), dict(need=2)]
        with patch.object(runner, "available", return_value=runner.RESERVE + 5) as read:
            self.assertIs(runner.next_job(waiting, []), waiting[0])
            self.assertIs(runner.next_job(waiting, [dict(need=7, now=4)]), waiting[2])
            read.assert_called_once_with()

    def test_orphans_are_read_once_until_the_pid_is_reused(self):
        with tempfile.TemporaryDirectory() as d:
            def add(pid, state, parent, pages):
                entry = Path(d, str(pid))
                entry.mkdir(exist_ok=True)
                row = f"{pid} (program) {state} {parent} " + "0 " * 19 + str(pages)
                (entry / "stat").write_text(row)

            add(12, "Z", 1, 0)
            add(13, "S", 1, 5)
            add(14, "Z", 13, 0)
            scan = os.scandir
            dead = set()
            with patch.object(runner, "live_pids", return_value=None), patch.object(runner.os, "scandir", lambda _: scan(d)):
                children, rss = runner.processes(dead)
                self.assertEqual(children, {1: [13], 13: [14]})
                self.assertEqual(rss, {13: 5 * runner.PAGE, 14: 0})
                self.assertEqual(len(dead), 1)
                # The orphan's stat file is never opened again. Other
                # processes are still sampled on each pass.
                Path(d, "12/stat").write_text("not a stat record")
                add(13, "S", 1, 7)
                self.assertEqual(runner.processes(dead)[1][13], 7 * runner.PAGE)
                Path(d, "12").rename(Path(d, "gone"))
                add(12, "S", 13, 4)
                children, rss = runner.processes(dead)
                self.assertEqual(set(runner.tree(13, children)), {12, 13, 14})
                self.assertEqual(rss[12], 4 * runner.PAGE)
                self.assertFalse(dead)

    def test_interrupt_stops_what_is_running(self):
        with tempfile.TemporaryDirectory() as d:
            began = time.time()
            real, first = runner.processes, [KeyboardInterrupt]

            def processes(*args):
                if first:
                    raise first.pop()
                # The final snapshot can take longer than the child's
                # sleep. Interrupting the runner must still stop the child.
                time.sleep(1.15)
                return real(*args)

            out = io.StringIO()
            with patch.object(runner, "processes", processes), contextlib.redirect_stdout(out):
                with self.assertRaises(KeyboardInterrupt):
                    runner.run([job("a", f"(sleep 1; touch {d}/survived) & wait")], 1, {})
            self.assertIn("unfinished: a", out.getvalue())
            time.sleep(max(0, 1.2 - (time.time() - began)))
            self.assertFalse(Path(d, "survived").exists())


if __name__ == "__main__":
    unittest.main()
