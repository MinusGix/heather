#!/usr/bin/env python3
"""Runs scripts/sentinel, scripts/master-status and scripts/try-merge on a small
repository whose scripts/test reads the results from a file."""
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
# `results` has a line for each test, such as `add FAILED`, or one word: `broken`
# for a commit that doesn't build, `library` for one that stops at the library check,
# `unbuildable` for one where only the tests don't build.
# `lints passed` or `lints FAILED` is what clippy says. Without it, the commit's
# scripts/test is from before it ran clippy. The library check also fails if the
# files `case` and `match` are both there, and the test `both` if `one` and `two` are.
FAKE_TEST = r"""#!/usr/bin/env bash
echo "$(git rev-parse HEAD) $*" >> "$RUNS"
case $(cat results) in
  broken) echo 'error: could not compile'; exit 101 ;;
  library) echo 'error: bad proof'; echo '== stopped at: library check =='; exit 1 ;;
esac
if [[ -e case && -e match ]]; then echo 'a.hthr:1:2: error: missing arm'; echo '== stopped at: library check =='; exit 1; fi
if [[ ${1-} == --checks ]]; then exit; fi
lints=$(sed -n 's/^lints //p' results)
if [[ ${1-} == --lints ]]; then
  [[ -n $lints ]] || { echo "error: unexpected argument '--lints' found"; exit 1; }
  echo "== lints: $lints =="; [[ $lints == passed ]]; exit
fi
if [[ $(cat results) == unbuildable ]]; then echo 'error: could not compile'; echo '== suite: INCOMPLETE =='; exit 101; fi
[[ -e crates/a/tests/t.rs ]] || { echo 'error: no test target named `t` in `a` package'; exit 101; }
echo '     Running tests/t.rs (target/debug/deps/t-1)'
failed=0 passed=0
while read -r name result; do
  if [[ $name == lints ]]; then continue; fi
  if [[ " $* " == *" --exact "* && " $* " != *" $name "* ]]; then continue; fi
  if [[ $name == both && -e one && -e two ]]; then result=FAILED; fi
  # `alone` fails in a full run only.
  if [[ $name == alone && -n ${1-} ]]; then result=ok; fi
  echo "test $name ... $result"
  if [[ $result == ok ]]; then passed=$((passed + 1)); else failed=$((failed + 1)); fi
done < results
echo "test result: x. $passed passed; $failed failed; 0 ignored;"
if ((failed)); then echo "[done  1/1] crates/a/tests/t.rs: FAIL (exit=101, $failed failed, 1 s)"
else echo '[done  1/1] crates/a/tests/t.rs: PASS (1 s)'; fi
if [[ -n $lints && -z ${1-} ]]; then echo "== lints: $lints =="; else lints=; fi
echo "== suite: $passed passed, $failed failed, 0 ignored =="
((failed == 0)) && [[ $lints != FAILED ]]
"""


class Master(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.top = Path(temporary.name).resolve()
        self.repo = self.top / "repo"
        self.runs = self.top / "runs"
        self.env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
        self.env |= dict(RUNS=str(self.runs), GIT_CONFIG_GLOBAL="/dev/null", GIT_CONFIG_SYSTEM="/dev/null",
                         **{f"GIT_{who}_{what}": "t@example.org" for who in ("AUTHOR", "COMMITTER") for what in ("NAME", "EMAIL")})
        subprocess.run(["git", "init", "--quiet", "--bare", self.top / "origin"], check=True)
        subprocess.run(["git", "init", "--quiet", "--initial-branch=master", self.repo], check=True)
        self.git("remote", "add", "origin", str(self.top / "origin"))
        for name, text in {".gitignore": "/target\n", "crates/a/Cargo.toml": '[package]\nname = "a"\n',
                           "crates/a/tests/t.rs": "", "docs/infrastructure/master-failures.json": "[]",
                           "scripts/test": FAKE_TEST, "scripts/sentinel": (HERE / "sentinel").read_text(),
                           "scripts/try-merge": (HERE / "try-merge").read_text(),
                           "scripts/master-status": (HERE / "master-status").read_text()}.items():
            path = self.repo / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
            path.chmod(0o755)

    def git(self, *args):
        return subprocess.run(["git", *args], cwd=self.repo, env=self.env, check=True, text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE).stdout.strip()

    def commit(self, title, *results):
        """A commit of master, pushed, with these results."""
        (self.repo / "results").write_text("\n".join(results) + "\n")
        self.git("add", "--all")
        self.git("commit", "--quiet", "--allow-empty", "--message", title)
        self.git("push", "--quiet", "origin", "master")
        return self.git("rev-parse", "HEAD")

    def call(self, script, *args, status=0):
        done = subprocess.run([self.repo / "scripts" / script, *args], cwd=self.repo, env=self.env, text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        self.assertEqual(done.returncode, status, done.stdout)
        return done.stdout

    def record(self):
        return json.loads((self.repo / "target/sentinel/latest.json").read_text())

    def published(self):
        return [json.loads(self.git("show", f"{commit}:latest.json")) for commit in
                self.git("log", "--format=%H", "origin/claude/sentinel-status").split()]

    def test_a_new_failure_has_its_commit(self):
        green = self.commit("start", "add ok", "mul ok")
        self.call("sentinel", "run")
        self.commit("fine", "add ok", "mul ok", "sub ok")
        culprit = self.commit("breaks mul", "add ok", "mul FAILED", "sub ok")
        self.commit("does not build", "broken")
        new = self.commit("adds a failing test", "add ok", "mul FAILED", "sub ok", "div FAILED")
        head = self.commit("last", "add ok", "mul FAILED", "sub ok", "div FAILED", "alone FAILED")
        # Whatever is going on in this checkout doesn't matter.
        (self.repo / "results").write_text("broken\n")
        text = self.call("sentinel", "run", status=1)
        mul, div, alone = self.record()["failures"]
        self.assertEqual((mul["since"], mul["title"]), (culprit, "breaks mul"))
        self.assertEqual((div["command"], div["test"], div["since"]), ("-p a --test t", "div", new))
        self.assertIn("one of the 1 commits before it", div["note"])
        self.assertEqual((alone.get("since"), alone["note"]), (None, "passes when it runs alone"))
        self.assertIn(f"scripts/test -p a --test t mul; since {culprit[:12]} breaks mul", text)
        self.assertEqual((self.repo / "results").read_text(), "broken\n")
        # No commit runs twice for the same target.
        runs = [line for line in self.runs.read_text().splitlines() if "--exact" in line]
        self.assertEqual(len(runs), len(set(runs)))
        self.assertEqual([r["state"] for r in self.published()], ["red", "red", "running", "green", "running"])
        self.assertEqual(self.published()[2]["last_green"]["commit"], green)

        # The next run already knows them.
        self.runs.write_text("")
        self.git("checkout", "--quiet", "results")
        after = self.commit("changes nothing", "add ok", "mul FAILED", "sub ok")
        self.call("sentinel", "run", status=1)
        self.assertEqual(self.runs.read_text().splitlines(), [f"{after} "])
        self.assertEqual([(f["test"], f["since"]) for f in self.record()["failures"]], [("mul", culprit)])

        text = self.call("master-status", "mul", "other")
        self.assertIn("and on master too: mul", text)
        self.assertIn(f"not on master at {after[:12]}: other", text)
        self.commit("fixed", "add ok", "mul ok")
        self.assertIn("Not checked yet: 1 newer commits", self.call("master-status"))
        self.call("sentinel", "run", "--local")
        self.assertIn("All 2 tests passed on master", self.call("master-status"))
        self.assertNotIn("🔴", self.call("master-status"))

    def test_a_lint_has_its_commit_and_hides_no_test(self):
        green = self.commit("start", "add ok")
        self.call("sentinel", "run", "--local")
        self.assertIn("nobody knows about master: lints", self.call("master-status", "lints"))
        self.commit("runs clippy", "add ok", "lints passed")
        culprit = self.commit("adds a lint", "add ok", "lints FAILED")
        self.commit("last", "add ok", "lints FAILED")
        text = self.call("sentinel", "run", "--local", status=1)
        record = self.record()
        self.assertEqual((record["state"], record["failed"], record["lints"]), ("red", 0, "FAILED"))
        self.assertEqual([(f["command"], f["since"]) for f in record["failures"]], [("--lints", culprit)])
        self.assertEqual(record["last_green"]["commit"], green)
        self.assertIn("All 1 tests passed on master", text)
        self.assertIn(f"  scripts/test --lints; since {culprit[:12]} adds a lint", text)
        self.assertIn("and on master too: lints", self.call("master-status", "lints"))

        repaired = self.commit("repairs it", "add ok", "lints passed")
        self.assertNotIn("CLIPPY", self.call("sentinel", "run", "--local"))
        self.assertIn(f"not on master at {repaired[:12]}: lints", self.call("master-status", "lints"))

    def test_a_file_that_was_not_there_did_not_fail(self):
        test = self.repo / "crates/a/tests/t.rs"
        test.rename(self.top / "t.rs")
        self.commit("start", "add ok")
        (self.repo / "target/sentinel").mkdir(parents=True)
        start = self.git("rev-parse", "HEAD")
        (self.repo / "target/sentinel/latest.json").write_text(json.dumps(
            dict(commit=start, date="2026-12-19T12:00:00Z", state="green", suite="== suite: 5 passed, 0 failed, 0 ignored ==")))
        (self.top / "t.rs").rename(test)
        added = self.commit("adds the file", "add FAILED")
        self.commit("last", "add FAILED")
        self.call("sentinel", "run", "--local", status=1)
        self.assertEqual(self.record()["failures"][0]["since"], added)

    def test_a_suite_that_stops_early(self):
        green = self.commit("start", "add ok")
        self.call("sentinel", "run")
        self.commit("fine", "add ok")
        culprit = self.commit("breaks a proof", "library")
        head = self.commit("last", "library")
        text = self.call("sentinel", "run", status=2)
        record = self.record()
        self.assertEqual((record["state"], record["suite"], record["last_green"]["commit"]), ("incomplete", None, green))
        self.assertEqual((record["failures"][0]["test"], record["failures"][0]["since"]), ("library check", culprit))
        self.assertIn("All 1 tests passed", text)
        self.assertIn(f"The check of {head[:12]}", text)
        self.assertIn("ended early: stopped at library check / error: bad proof", text)

    def test_what_may_be_published(self):
        old = self.commit("start", "add ok")
        self.commit("next", "add ok")
        self.call("sentinel", "publish", status=3)
        self.call("sentinel", "run", "--local")
        self.assertNotIn("sentinel-status", self.git("ls-remote", "origin"))
        self.call("sentinel", "publish")
        self.assertEqual([r["state"] for r in self.published()], ["green"])
        # An older commit can be tested, and doesn't replace the record of a newer one.
        self.call("sentinel", "run", "--local", old)
        self.assertIn("about a newer commit", self.call("sentinel", "publish", status=3))
        self.assertEqual(len(self.published()), 1)
        self.git("checkout", "--quiet", "-b", "mine")
        self.git("commit", "--quiet", "--allow-empty", "--message", "mine")
        self.assertIn("not a commit of master", self.call("sentinel", "run", "--local", "mine", status=3))

    def branch(self, name, base, **files):
        """A branch of origin that starts at `base` and writes these files."""
        self.git("checkout", "--quiet", "-B", name, base)
        for path, text in files.items():
            (self.repo / path).write_text(text)
        self.git("add", "--all")
        self.git("commit", "--quiet", "--message", f"commit of {name}")
        self.git("push", "--quiet", "origin", name)
        return self.git("rev-parse", "HEAD")

    def test_branches_that_only_fail_together(self):
        base = self.commit("start", "add ok", "both ok")
        self.branch("claude/next", base, case="")
        self.branch("claude/one", base, one="")
        self.branch("claude/two", base, two="")
        mine = self.branch("claude/match", base, match="")
        # Without a name it is what is committed here, and it stays as it is.
        (self.repo / "results").write_text("broken\n")
        text = self.call("try-merge", status=1)
        self.assertIn("They play no part here", text)
        self.assertIn("a.hthr:1:2: error: missing arm", text)
        self.assertIn("FAILED: library check. It passes on claude/next alone\n== merge: 1 new failure ==", text)
        self.assertEqual((self.git("rev-parse", "HEAD"), (self.repo / "results").read_text()), (mine, "broken\n"))
        self.assertIn("nothing new fails", self.call("try-merge", "--onto", "master", "claude/match", "--", "-p", "a", "--test", "t"))
        self.branch("claude/broken", base, results="unbuildable\n")
        self.assertIn("FAILED: the tests don't build. It passes on claude/next alone",
                      self.call("try-merge", "claude/broken", "--", "-p", "a", "--test", "t", status=1))
        # Neither branch is merged yet.
        tests = "--", "-p", "a", "--test", "t"
        self.assertIn("nothing new fails", self.call("try-merge", "claude/one", *tests))
        text = self.call("try-merge", "claude/one", "claude/two", *tests, status=1)
        self.assertIn("FAILED: tests/t.rs both. It passes on claude/next alone\n== merge: 1 new failure ==", text)

    def test_which_tests_a_merge_needs(self):
        base = self.commit("start", "add ok", "mul ok")
        self.branch("claude/next", base, results="add ok\nmul FAILED\n")
        self.branch("claude/words", base, words="")
        self.runs.write_text("")
        self.call("try-merge", "claude/words")
        self.assertNotIn("--test t", self.runs.read_text())
        # Each side can break a test that the other one has changed.
        self.branch("claude/test", base, **{"crates/a/tests/t.rs": "// more"})
        text = self.call("try-merge", "claude/test")
        self.assertIn("FAILED: tests/t.rs mul. It fails on claude/next alone too\n== merge: nothing new fails ==", text)

    def test_what_cannot_be_merged(self):
        base = self.commit("start", "add ok")
        self.branch("claude/next", base, words="a")
        self.branch("claude/words", base, words="b")
        self.assertIn("claude/words has a conflict in\nwords", self.call("try-merge", "origin/claude/words", status=2).replace("origin/", ""))
        self.assertIn("no branch `claude/other`", self.call("try-merge", "claude/other", status=2))
        self.git("checkout", "--quiet", "claude/next")
        self.assertIn("already has all of it", self.call("try-merge"))

    def test_what_github_says(self):
        first = self.commit("start", "add ok", "mul FAILED")
        self.call("sentinel", "run", "--local", status=1)
        second = self.commit("repairs mul", "add ok", "mul ok")
        run = dict(commit=second, date="2099-01-01T00:00:00Z", conclusion="success", failed=[], url="https://example.org/1")
        night = dict(run, conclusion="failure", failed=["lean"], url="https://example.org/2")
        (self.repo / "target/sentinel/runs.json").write_text(json.dumps({"web.yml": run, "nightly.yml": night}))
        text = self.call("master-status", "mul")
        self.assertIn(f"GitHub's run of the tests passed on master at {second[:12]}", text)
        self.assertRegex(text, rf"🔴 The nightly run .* failed on master at {second[:12]} .*: lean\. https://example\.org/2")
        self.assertIn(f"not on master at {second[:12]}: mul", text)
        self.assertNotIn("Not checked yet", text)
        # An older run says nothing about a failure that was recorded since.
        run |= dict(commit=first, date="2000-01-01T00:00:00Z")
        (self.repo / "target/sentinel/runs.json").write_text(json.dumps({"web.yml": run}))
        self.assertIn("and on master too: mul", self.call("master-status", "mul"))

    def test_records_cannot_write_to_the_terminal(self):
        self.commit("start", "add ok")
        self.call("sentinel", "run", "--local")
        path = self.repo / "target/sentinel/latest.json"
        path.write_text(json.dumps(self.record() | dict(suite=None, last_green=None, state="incomplete", reason="\x1b[2J\n== suite: x ==")))
        text = self.call("master-status")
        self.assertNotIn("\x1b", text)
        self.assertIn("No full run of master is recorded", text)

    def test_the_footer_of_scripts_test(self):
        # The real one, up to its first step, so that this suite doesn't start another.
        begin, marker, _ = (HERE / "test").read_text().partition("suite_started=$SECONDS")
        self.assertTrue(marker)
        self.commit("start", "add ok")
        status = self.repo / "scripts/master-status"
        status.write_text('#!/bin/sh\necho "status $*"\nexit 5\n')
        output = "test add ... FAILED\ntest a::sub ... ok\ntest mul - should panic ... FAILED\ntest result: FAILED."
        for step, code, line in [("", 0, ""), ("", 23, ""), ("library check", 1, "== stopped at: library check ==\n")]:
            (self.repo / "scripts/test").write_text(
                f"{begin}step='{step}'\noutput=$(mktemp)\necho '{output}' > $output\nexit {code}\n")
            done = subprocess.run([self.repo / "scripts/test", "-p", "a"], env=self.env, capture_output=True, text=True)
            self.assertEqual((done.returncode, done.stdout), (code, line))
            self.assertIn(f"(focused) exited {code} ==\nstatus --cached -- add mul\n", done.stderr)


if __name__ == "__main__":
    unittest.main()
