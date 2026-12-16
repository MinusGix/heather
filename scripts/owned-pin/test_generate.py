"""Focused guard recovery checks. Run with python3 scripts/owned-pin/test_generate.py."""

import sys
import unittest

sys.dont_write_bytecode = True
from generate import Builder, Routine, align_guards, infer, joined_flag


class GuardLayout(unittest.TestCase):
    def test_materialized_or_numeric(self):
        self.assertEqual(align_guards("f", "c", "eee", {3: 1}), ((), {}, {}))
        self.assertEqual(align_guards("f", "eee", "eee", {3: 1}), ((), {3: None}, {}))

    def test_nested_then_negated(self):
        self.assertEqual(align_guards("f", "cL", "eeleel", {3: 1, 5: 3}), ((6,), {}, {}))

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
        self.assertEqual(align_guards("f", "lc", "lllle", {5: 2}), ((), {}, {}))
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


class DirectRoutes(unittest.TestCase):
    def emit(self, guards, body, modes="TTT"):
        routine = Routine("unrelated", "x y buf" if modes.endswith("W") else "x y z", guards=guards)
        routine.setup(0, (modes, 1, [], body), "pin_")
        builder = Builder({0: routine}, "unrelated", "test_")
        return builder.compact(builder.derive(0))

    def pair(self, guards, other="A1", result=("L1", "L0"), modes="TTT"):
        test = ["TLt", "A0", "A1"]
        inside = ["Join", test, ["Yield", ["A0", "A2"]], ["Yield", [other, "A2"]], ["Yield", result]]
        body = ["Join", test, inside, ["Yield", ["A1", "A2"]], ["Ret", ["L1", "L0"]]]
        return self.emit(guards, body, modes)

    def test_paired_updates(self):
        for modes, helper in [("TTT", "short_pair"), ("TTW", "short_update")]:
            compound = self.pair("c", modes=modes)
            self.assertEqual(compound.count(helper), 1)
            self.assertIn(".both(", compound)
            ordinary = self.pair("lL", modes=modes)
            self.assertEqual(ordinary.count(helper), 2)
            self.assertIn(".neg()", ordinary)
            self.assertNotIn(".both(", ordinary)

    def test_pair_must_forward_both_fields_and_match_fallback(self):
        with self.assertRaisesRegex(ValueError, "no compound test"):
            self.pair("c", other="A2")
        with self.assertRaisesRegex(ValueError, "no compound test"):
            self.pair("c", result=("L0", "L1"))
        with self.assertRaisesRegex(ValueError, "unexpected pair"):
            self.pair("c", result=("L0", "L1"), modes="TTW")

    def test_materialized_flag_followed_by_numeric_choice(self):
        test = ["TEq", "A0", "A1"]
        yes = ["Do", ["Lit", "1"], ["Yield", ["L0"]]]
        no = ["Do", ["Lit", "0"], ["Yield", ["L0"]]]
        inner = ["Join", test, yes, no, ["Yield", ["L0"]]]
        a, b = ["Ret", ["A1"]], ["Ret", ["A2"]]
        numeric = ["Join", test, a, b, ["Yield", []]]
        flag = ["Join", ["TEq", "L1", "L0"], numeric, b, ["Yield", []]]
        code = self.emit("ce", ["Join", test, inner, no, ["Do", ["Lit", "1"], flag]])
        self.assertIn("flag_test(", code)
        self.assertIn("branching(", code)
        self.assertNotIn("short_result(", code)

    def test_signed_returns_and_numeric_prefix(self):
        def branch(y, n):
            return ["Join", ["TEq", "A0", "A1"], y, n, ["Yield", []]]
        a, b = ["Ret", ["A1"]], ["Ret", ["A2"]]
        body = branch(branch(b, branch(b, a)), b)
        compound = self.emit("c", body)
        self.assertEqual(compound.count("short_result"), 1)
        self.assertEqual(compound.count(".neg()"), 2)
        self.assertNotIn("branching(", compound)
        self.assertEqual(self.emit("eee", body).count("branching("), 3)
        self.assertEqual(self.emit("ec", body).count("branching("), 1)
        with self.assertRaisesRegex(ValueError, "no compound test"):
            self.emit("c", branch(branch(b, a), ["Ret", ["A0"]]))
        with self.assertRaisesRegex(ValueError, "conflicting destinations"):
            align_guards("g", "c", "eee", {}, {1: (1, -2), 2: (2, 3)})
        self.assertIn("branching(", self.emit("ee", branch(branch(b, b), b)))
        with self.assertRaisesRegex(ValueError, "ambiguous destinations"):
            self.emit("c", branch(branch(b, b), b))


if __name__ == "__main__":
    unittest.main()
