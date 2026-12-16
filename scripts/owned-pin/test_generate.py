"""Focused guard recovery checks. Run with python3 scripts/owned-pin/test_generate.py."""

import sys
import unittest

sys.dont_write_bytecode = True
from generate import align_guards, infer, joined_flag


class GuardLayout(unittest.TestCase):
    def test_materialized_or_numeric(self):
        self.assertEqual(align_guards("f", "c", "eee", {3: 1}), ((), {}))
        self.assertEqual(align_guards("f", "eee", "eee", {3: 1}), ((), {3: None}))

    def test_nested_then_negated(self):
        self.assertEqual(align_guards("f", "cL", "eeleel", {3: 1, 5: 3}), ((6,), {}))

    def test_ambiguous_missing_or_changed_guard(self):
        with self.assertRaisesRegex(ValueError, "ambiguous compound test"):
            align_guards("f", "c", "eee", {3: 1, 2: 1})
        with self.assertRaisesRegex(ValueError, "crossing compound tests"):
            align_guards("f", "ce", "eeee", {3: 1, 4: 2})
        with self.assertRaisesRegex(ValueError, "no compound test"):
            align_guards("f", "c", "eee", {})
        with self.assertRaisesRegex(ValueError, "unmatched IR guards"):
            align_guards("f", "e", "ee", {})
        for source in ["x", "l", "Eel"]:
            with self.assertRaisesRegex(ValueError, "does not match IR join"):
                align_guards("f", source, "ee", {})

    def test_inlined_leaf_before_short_circuit(self):
        # The first leaf precedes the group. The other branch belongs to
        # the same short-circuit condition and consumes no extra token.
        self.assertEqual(align_guards("f", "lc", "lllle", {5: 2}), ((), {}))
        with self.assertRaisesRegex(ValueError, "no compound test"):
            align_guards("f", "c", "lllle", {5: 2})
        with self.assertRaisesRegex(ValueError, "wrong number"):
            infer([["fn", "f", "x"]], [("T", 1, [], [])], [])

    def test_shared_fallback(self):
        tests = {3: "x", 4: "x"}
        self.assertEqual(joined_flag(1, ("|", 2, 3), 4, tests), ("|", ("&", 1, 2), 3))
        self.assertEqual(joined_flag(1, 3, ("&", 2, 4), tests), ("&", ("|", 1, 2), 3))
        self.assertIsNone(joined_flag(1, ("|", 2, 3), -4, tests))
        self.assertIsNone(joined_flag(1, ("|", 2, 3), 4, {3: "x", 4: "y"}))


if __name__ == "__main__":
    unittest.main()
