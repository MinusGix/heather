"""Offline checks for sentinel evidence and publication boundaries."""
import contextlib
from importlib.machinery import SourceFileLoader
from importlib.util import module_from_spec, spec_from_loader
import io
import json
import os
from pathlib import Path
import signal
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.dont_write_bytecode = True
loader = SourceFileLoader("sentinel", str(Path(__file__).with_name("sentinel")))
s = module_from_spec(spec_from_loader(loader.name, loader))
loader.exec_module(s)

HEAD = "d" * 40
GREEN = "== suite: 10 passed, 0 failed, 3 ignored =="
RED = "[done  1/1] tests/example: FAIL (exit=101, 2 failed)\n== suite: 8 passed, 2 failed, 3 ignored =="
PREVIOUS = dict(commit="a" * 40, date="2026-12-08T08:53:25Z", suite=GREEN)


class SentinelTest(unittest.TestCase):
    def setUp(self):
        stack = contextlib.ExitStack()
        self.addCleanup(stack.close)
        root = Path(stack.enter_context(tempfile.TemporaryDirectory()))
        stack.enter_context(patch.multiple(s, ROOT=root, OUT=root / "target/sentinel", STORE_ROOT=root / "target"))
        stack.enter_context(contextlib.redirect_stdout(io.StringIO()))
        self.refs = f"{HEAD}\trefs/heads/master"
        self.remote = []
        stack.enter_context(patch.object(s, "git", side_effect=self.git))
        stack.enter_context(patch.object(s, "fetch_manifest", return_value=PREVIOUS))
        stack.enter_context(patch.object(s, "seed", return_value=1))
        self.audit_report = s.audit_report
        self.audit = stack.enter_context(patch.object(s, "audit_report", return_value=(0, "Audit done.")))
        stack.enter_context(patch.object(s, "push_status", side_effect=self.save))
        self.publish = stack.enter_context(patch.object(s, "publish", return_value=True))

    def git(self, *args, **kwargs):
        if args == ("rev-parse", "HEAD"):
            return HEAD
        if args[0] == "ls-remote":
            return self.refs
        if args[0] in ("status", "fetch"):
            return ""
        if args == ("rev-parse", "FETCH_HEAD"):
            return "parent"
        if args == ("show", "FETCH_HEAD:latest.json"):
            return json.dumps(self.prior)
        self.fail(f"unexpected Git command {args}")

    def latest(self):
        return json.loads((s.OUT / "latest.json").read_text())

    def save(self, parent):
        self.remote.append(self.latest())
        return "parent"

    def test_incomplete_evidence(self):
        for code, output in [
            (0, ""), (1, "build error"), (1, GREEN), (0, GREEN + "\n" + GREEN),
            (0, "== suite: 0 passed, 0 failed, 0 ignored =="),
            (-9, GREEN), (0, "[suite timeout: killed children]\n" + GREEN),
            (0, "[suite daemon exited unexpectedly: code=none, signal=SIGABRT]\n" + GREEN),
            (0, "[done  1/1] target: TERMINATED (signal=SIGTERM)\n" + GREEN),
            (101, "== suite: INCOMPLETE (7 passed before death, 0 failed) =="),
        ]:
            with self.subTest(output=output):
                self.assertEqual(s.verdict(code, output)["state"], "incomplete")

    def test_timeout_keeps_partial_failures_and_skips_bisect(self):
        output = ("[done  1/4] alpha: FAIL (exit=101, 2 failed)\n"
                  "[suite timeout: exceeded 1800s wall-clock ceiling]\n"
                  "[done  2/4] beta: TERMINATED (signal=SIGTERM)\n"
                  "== suite: INCOMPLETE (7 passed before death, 2 failed) ==")
        with patch.object(s, "run_suite", return_value=(101, output)), patch.object(s, "bisect") as bisect:
            self.assertEqual(s.run(), 2)
        bisect.assert_not_called()
        self.publish.assert_not_called()
        self.assertEqual(self.latest()["state"], "incomplete")
        self.assertEqual(self.latest()["failed"], 2)
        self.assertEqual(self.latest()["failed_targets"], ["alpha", "beta"])
        self.assertIn("1800s", self.latest()["reason"])
        self.assertEqual(self.remote[-1], self.latest())

    def test_marker_before_suite_and_interrupt(self):
        def interrupt(*args, **kwargs):
            marker = self.latest()
            self.assertEqual(marker["state"], "running")
            self.assertEqual(marker["phase"], "suite")
            self.assertEqual(marker["last_green"], PREVIOUS)
            self.assertEqual(marker["last_failure"]["failed"], 2)
            self.assertIn("Unfinished", (s.OUT / "report.md").read_text())
            (s.OUT / "suite.log").write_text("[done  1/5] example: FAIL (exit=101, 3 failed)\n")
            signal.raise_signal(signal.SIGTERM)
        self.refs += f"\nparent\t{s.STATUS_REF}"
        self.prior = dict(s.verdict(101, RED), commit="b" * 40, last_green=PREVIOUS, master=True)
        with patch.object(s, "run_suite", side_effect=interrupt):
            self.assertEqual(s.run(), 2)
        self.assertIn("SIGTERM", self.latest()["reason"])
        self.assertEqual(self.latest()["state"], "incomplete")
        self.assertEqual(self.latest()["failed"], 3)
        self.assertEqual(self.remote[-1]["last_failure"]["failed"], 2)

    def test_red_survives_interrupted_bisect(self):
        with patch.object(s, "run_suite", return_value=(101, RED)), \
                patch.object(s.Run, "investigate", side_effect=KeyboardInterrupt):
            self.assertEqual(s.run(), 2)
        self.assertEqual(self.remote[-2]["phase"], "bisect")
        self.assertEqual(self.remote[-2]["state"], "red")
        self.assertEqual(self.latest()["failed_targets"], ["tests/example"])
        self.assertIn("🔴 ALSO FAILING ON MASTER", (s.OUT / "report.md").read_text())
        self.publish.assert_not_called()

    def test_incomplete_probe_does_not_blame_a_commit(self):
        with patch.object(s, "git", side_effect=["x y", "master", "", ""]) as git, \
                patch.object(s, "target_args", return_value=[]), \
                patch.object(s, "run_suite", return_value=(1, "compiler crashed")):
            self.assertEqual(s.bisect(["alpha"], "base", HEAD), {})
        git.assert_called_with("checkout", "--quiet", "master")

    def test_interrupt_terminates_suite_group(self):
        with patch.object(s.subprocess, "Popen") as start, patch.object(s.os, "killpg") as kill:
            child = start.return_value
            child.poll.return_value = None
            child.wait.side_effect = [KeyboardInterrupt, -signal.SIGTERM]
            with self.assertRaises(KeyboardInterrupt):
                s.run_suite([], s.ROOT / "test.log")
            self.assertTrue(start.call_args.kwargs["start_new_session"])
            kill.assert_called_once_with(child.pid, signal.SIGTERM)

    def test_empty_cpu_and_old_samples(self):
        path = s.ROOT / "target/test-target-timings-full.tsv"
        path.parent.mkdir()
        path.write_text("2026-12-16T20:35:53.248Z\t600.135\told\t10.0\t3277.5\n")
        start = s.seconds("2026-12-17T00:00:00Z")
        self.assertEqual(s.target_cpu(start), {})
        path.write_text("2026-12-17T06:24:40.873Z\t600.135\tkilled\t\t3277.5\n"
                        "2026-12-17T06:24:40.873Z\t1.0\tfine\t1.234\t23\n")
        self.assertEqual(s.target_cpu(start), {"fine": 1.234})

    def test_success_only_publishes_completed_suite(self):
        with patch.object(s, "run_suite", return_value=(0, GREEN)):
            self.assertEqual(s.run(), 0)
        self.publish.assert_called_once()
        self.audit.assert_called_once_with(None)
        self.assertEqual(self.latest()["last_green"]["commit"], HEAD)
        self.assertEqual([d["phase"] for d in self.remote if d["state"] == "green"], ["done"])

    def test_audit_requires_a_comparison_for_the_controlled_edit(self):
        counts = dict.fromkeys(s.AUDIT_VERDICTS, 0)
        counts["refused"] = 1
        with patch.object(s, "relocation_audit", return_value=(counts, [])):
            self.assertEqual(self.audit_report(None)[0], 2)
            counts["same"] = 1
            self.assertEqual(self.audit_report(None)[0], 0)
        with patch.object(s, "relocation_audit", return_value=(counts, ["bool"])):
            self.assertEqual(self.audit_report(None)[0], 1)

    def test_audit_isolates_library_roots_but_shares_images(self):
        logic = s.ROOT / "lib/std/core/logic.hthr"
        logic.parent.mkdir(parents=True)
        logic.write_text("original")
        with patch.object(s.subprocess, "run") as run:
            run.return_value.returncode = 0
            self.assertIsNotNone(s.relocation_audit(None))
        work = s.OUT / "relocation-audit"
        self.assertEqual(logic.read_text(), "original")
        shifted = (work / "old/lib/std/core/logic.hthr").read_text()
        self.assertTrue(shifted.startswith("theorem sentinel_shift") and shifted.endswith("original"))
        old, new = [c for c in run.call_args_list if c.args[0][1] == "check"]
        for call, lib in [(old, work / "old/lib"), (new, s.ROOT / "lib")]:
            cmd = call.args[0]
            self.assertEqual([cmd[i + 1] for i, arg in enumerate(cmd) if arg == "-L"],
                             [str(lib / "std"), str(lib)])
            self.assertEqual(call.kwargs["env"]["HEATHER_LIB_DIR"], str(lib))
            self.assertEqual(cmd[cmd.index("--cache-dir") + 1], str(work / "images"))
        self.assertNotIn("HEATHER_RELOCATION_AUDIT", old.kwargs["env"])
        self.assertEqual(new.kwargs["env"]["HEATHER_RELOCATION_AUDIT"], str(work / "audit.tsv"))

    def test_failed_audit_keeps_suite_evidence(self):
        self.audit.return_value = (2, "check failed")
        with patch.object(s, "run_suite", return_value=(0, GREEN)):
            self.assertEqual(s.run(), 2)
        self.assertEqual(self.latest()["state"], "incomplete")
        self.assertEqual(self.latest()["phase"], "audit")
        self.assertEqual(self.latest()["last_green"]["commit"], HEAD)
        self.assertFalse(self.latest()["last_failure"])

    def test_failed_image_publication_keeps_suite_evidence(self):
        self.publish.return_value = False
        with patch.object(s, "run_suite", return_value=(0, GREEN)):
            self.assertEqual(s.run(), 2)
        self.assertEqual(self.latest()["state"], "incomplete")
        self.assertEqual(self.latest()["last_green"]["commit"], HEAD)
        self.assertIn("publication failed", self.latest()["reason"])

    def test_wrong_revision_cannot_publish(self):
        self.refs = "other\trefs/heads/master"
        with patch.object(s, "run_suite") as suite:
            self.assertEqual(s.run(), 2)
        suite.assert_not_called()
        self.publish.assert_not_called()
        self.assertFalse(json.loads((s.OUT / "local.json").read_text())["master"])
        self.assertEqual(self.remote, [])

    def test_local_run_uses_exact_policy_without_publishing(self):
        s.write_checkpoint("latest.json", json.dumps(PREVIOUS))
        test = s.ROOT / "scripts/test"
        test.parent.mkdir()
        test.write_text("#!/bin/sh\nset -e\ntest -z \"$HEATHER_SEMANTIC_IMAGES\"\n"
                        f"test \"$HEATHER_NO_SEED\" = 1\necho '{GREEN}'\n")
        test.chmod(0o700)
        with patch.dict(os.environ, HEATHER_SEMANTIC_IMAGES="accept-stale"):
            self.assertEqual(s.main(["run", "--local"]), 0)
        self.assertEqual(self.remote, [])
        self.publish.assert_not_called()
        self.assertEqual(self.latest(), PREVIOUS)
        self.assertFalse(json.loads((s.OUT / "local.json").read_text())["master"])


if __name__ == "__main__":
    unittest.main()
