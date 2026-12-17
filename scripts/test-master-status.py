#!/usr/bin/env python3
"""Offline checks for the session and scripts/test master report."""

import datetime as dt
import importlib.machinery
import importlib.util
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
loader = importlib.machinery.SourceFileLoader("master_status", str(HERE / "master-status"))
status = importlib.util.module_from_spec(importlib.util.spec_from_loader(loader.name, loader))
loader.exec_module(status)

NOW = dt.datetime(2026, 12, 17, 12, tzinfo=dt.timezone.utc)
HEAD = "a" * 40
GREEN = dict(commit="b" * 40, date="2026-12-08T09:00:00Z", suite="== suite: 30 passed, 0 failed, 1 ignored ==")
RED = dict(commit="c" * 40, date="2026-12-16T09:00:00Z", master=True, state="red",
           failed=2, failed_targets=["library"])


def render(manifests=(), statuses=(), manual=()):
    with patch.object(status, "git", side_effect=lambda *args: "" if args[2] in (HEAD, GREEN["commit"], RED["commit"]) else None):
        return "\n".join(status.report(HEAD, list(manifests), list(statuses), manual, NOW))


class Report(unittest.TestCase):
    def test_refresh_does_not_certify_current_master(self):
        text = render([dict(GREEN, images_commit=HEAD, images_date="2026-12-17T10:00:00Z")])
        self.assertIn("bbbbbbbbbbbb (2026-12-08 09:00 UTC, 9d 3h ago)", text)
        self.assertIn("Image refresh only — aaaaaaaaaaaa", text)
        self.assertIn("No green full suite recorded", text)
        self.assertNotIn("== suite:", text)

    def test_unfinished_run_keeps_previous_red(self):
        latest = dict(master=True, commit=HEAD, state="running", last_green=GREEN,
                      last_failure=RED, date="2026-12-17T11:00:00Z")
        text = render(statuses=[latest])
        self.assertIn("no completion recorded", text)
        self.assertIn("## 🔴 ALSO FAILING ON MASTER", text)
        self.assertIn("cccccccccccc", text)
        self.assertIn("2 failed", text)
        self.assertIn("library", text)
        partial = dict(latest, state="incomplete", failed=4, failed_targets=["other"], reason="timeout")
        text = render(statuses=[partial])
        self.assertIn("timeout", text)
        self.assertIn("Partial sentinel aaaaaaaaaaaa", text)
        self.assertIn("4 failed", text)
        self.assertIn("2 failed", text)

    def test_green_supersedes_partial_and_red(self):
        evidence = [dict(RED, summary="two failures")]
        self.assertIn("Partial check", render([GREEN], manual=evidence))
        fresh = dict(GREEN, commit=HEAD, date="2026-12-17T09:00:00Z")
        text = render([fresh], [RED], evidence)
        self.assertIn("3h ago", text)
        self.assertNotIn("🔴", text)

    def test_incomplete_audit_preserves_suite_evidence(self):
        audit = dict(GREEN, master=True, last_green=GREEN, state="incomplete", reason="audit interrupted")
        text = render(statuses=[audit])
        self.assertIn("9d 3h ago", text)
        self.assertIn("INCOMPLETE", text)
        self.assertIn("audit interrupted", text)
        self.assertNotIn("🔴", text)

    def test_non_master_and_bad_metadata_cannot_certify(self):
        text = render([dict(GREEN, suite="== suite: INCOMPLETE =="), dict(GREEN, date="unknown"),
                       dict(GREEN, suite="== suite: 0 passed, 0 failed, 0 ignored =="), None],
                      [dict(RED, master=False), dict(RED, commit="e" * 40), {}])
        self.assertIn("unknown", text)
        self.assertNotIn("🔴", text)

    def test_cached_fallback_is_origin_specific(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(status, "OUT", Path(tmp)), \
                patch.object(status.urllib.request, "urlopen") as fetch:
            fetch.return_value = io.BytesIO(json.dumps(GREEN).encode())
            def record(origin="owner/project", refresh=True):
                return status.public_record(origin, "images", "manifest.json", refresh)
            self.assertEqual(record(), GREEN)
            fetch.assert_called_once_with("https://raw.githubusercontent.com/owner/project/claude/sentinel-images/manifest.json", timeout=2)
            fetch.side_effect = TimeoutError
            self.assertEqual(record(), GREEN)
            self.assertEqual(record(refresh=False), GREEN)
            self.assertIsNone(record("other/repo", refresh=False))
            self.assertEqual(fetch.call_count, 2)

    def test_checkout_footer_preserves_early_exit_and_suite_line(self):
        # Exercise the actual wrapper up to preflight, without recursively
        # starting another suite under this suite's preflight.
        prefix, marker, _ = (HERE / "test").read_text().partition("suite_started=$SECONDS")
        self.assertTrue(marker)
        with tempfile.TemporaryDirectory() as tmp:
            scripts = Path(tmp) / "scripts"
            scripts.mkdir()
            wrapper = scripts / "test"
            helper = scripts / "master-status"
            helper.write_text("#!/bin/sh\necho offline $1\nexit 5\n")
            helper.chmod(0o755)
            for code in (0, 23):
                wrapper.write_text(prefix + f"echo '{GREEN['suite']}'\nexit {code}\n")
                result = subprocess.run(["bash", wrapper, "--pr", "-p", "example"], capture_output=True, text=True)
                self.assertEqual(result.returncode, code)
                self.assertEqual(result.stdout.strip(), GREEN["suite"])
                self.assertIn(f"(focused pr) exited {code}", result.stderr)
                self.assertIn("offline --cached", result.stderr)


if __name__ == "__main__":
    unittest.main()
