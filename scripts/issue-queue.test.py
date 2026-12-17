"""Run with python3 scripts/issue-queue.test.py. All tracker fixtures are temporary."""
import json
import runpy
import tempfile
import unittest
from pathlib import Path

tracker = runpy.run_path(str(Path(__file__).with_name("issue")))


class QueueTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name)
        self.order = self.work / "queue.toml"
        self.order.write_text("")
        self.note("client", needs="helper")
        self.note("helper")

    def note(self, name, needs="", extra=""):
        (self.work / f"{name}.md").write_text(f"""---
title: Use {name}
reviewed: 2026-12-01
needs: [{needs}]
milestone: [demo]
---
## Done when
A caller runs.
## Resume
Try a second input.
## Evidence
See [[example]].
## Remaining
Manual step.
{extra}
""")

    def read(self):
        return tracker["load_queue"]([dict(slug="example", updated="2026-12-02")],
                                     [dict(milestone="demo")], work=self.work, as_of="2026-12-08")

    def test_order_and_review(self):
        self.order.write_text('now = ["helper"]')
        rows, errors = self.read()
        self.assertEqual(errors, [])
        self.assertEqual([(r["id"], r["lane"]) for r in rows], [("helper", "now"), ("client", "inbox")])
        self.assertEqual(rows[0]["flags"], ["New evidence to check", "Review overdue"])
        self.assertEqual(rows[1]["waiting"], ["helper"])
        self.assertEqual(json.loads(json.dumps(rows)), rows)
        self.assertIn("A caller runs.", tracker["queue_text"](rows))
        self.assertNotIn("Try a second input.", tracker["queue_text"](rows))
        self.assertIn("Try a second input.", tracker["queue_text"](rows, full=True))
        self.assertIn("Manual step", tracker["queue_text"](rows, full=True))
        self.assertNotIn("Manual step", tracker["queue_text"](rows))
        self.order.write_text('done = ["helper"]')
        rows, errors = self.read()
        self.assertEqual(errors, [])
        self.assertEqual(rows[0]["waiting"], [])
        self.assertEqual(rows[1]["flags"], [])

    def test_cycle_and_invalid_ids(self):
        self.note("helper", needs="client, missing")
        self.order.write_text('now = ["client"]\nnext = ["client","absent"]')
        errors = "\n".join(self.read()[1])
        for expected in ("queue cycle", "prerequisite missing", "workstream client", "workstream absent"):
            self.assertIn(expected, errors)

    def test_inbox_areas_and_unlisted_notes(self):
        self.note("extra")
        self.order.write_text('[inbox]\n"First release" = ["helper"]\nTools = ["client"]')
        rows, errors = self.read()
        self.assertEqual(errors, [])
        self.assertEqual([(r["id"], r["inboxArea"]) for r in rows],
                         [("helper", "First release"), ("client", "Tools"), ("extra", "New proposals")])
        digest = tracker["queue_text"](rows, depth=3)
        self.assertIn("#### First release\n\n##### Use helper", digest)
        self.assertLess(digest.index("#### Tools"), digest.index("#### New proposals"))
        self.order.write_text('now = ["helper"]\n[inbox]\nTools = ["client"]')
        rows, errors = self.read()
        self.assertFalse(errors)
        self.assertNotIn("inboxArea", rows[0])
        self.assertIn("### Use helper", tracker["queue_text"](rows))
        self.order.write_text('inbox = ["helper"]')
        rows, errors = self.read()
        self.assertFalse(errors)
        self.assertEqual(rows[0]["id"], "helper")
        self.assertNotIn("inboxArea", rows[0])

    def test_invalid_inbox_areas(self):
        self.order.write_text('now = ["client"]\n[inbox]\nA = ["client", "helper"]\n'
                              'B = ["helper", "missing"]\nC = "helper"\n"" = []')
        errors = "\n".join(self.read()[1])
        for expected in ("workstream client", "workstream helper", "workstream missing",
                         "Inbox area C", "invalid Inbox area"):
            self.assertIn(expected, errors)

    def test_checklist_and_parked_trigger(self):
        self.order.write_text('done = ["client"]\nparked = ["helper"]')
        self.note("client", needs="helper", extra="## Migration\n- [x] Deploy\n- [ ] Delete")
        errors = "\n".join(self.read()[1])
        for expected in ("unfinished prerequisites", "unfinished at closure", "missing ## Revisit"):
            self.assertIn(expected, errors)

    def test_bad_notes(self):
        self.order.write_text('now = ["client"]')
        path = self.work / "client.md"
        path.write_text(path.read_text().replace("demo", "absent").replace("example", "unknown")
                       .replace("## Remaining", "## Evidence"))
        errors = "\n".join(self.read()[1])
        for expected in ("missing ## Remaining", "duplicate or empty", "unknown milestone", "unknown issue"):
            self.assertIn(expected, errors)

    def test_legacy_digest_and_bad_order(self):
        self.assertEqual(tracker["load_queue"]([], [], work=self.work / "absent"), ([], []))
        for order in ("now = [", 'now = "client"', 'later = ["helper"]'):
            self.order.write_text(order)
            self.assertIn("queue.toml", self.read()[1][0])


if __name__ == "__main__":
    unittest.main()
