#!/usr/bin/env python3
"""Offline checks for scripts/prefixes."""

import importlib.machinery
import importlib.util
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent


def script(name):
    loader = importlib.machinery.SourceFileLoader(name.replace("-", "_"), str(HERE / name))
    module = importlib.util.module_from_spec(importlib.util.spec_from_loader(loader.name, loader))
    loader.exec_module(module)
    return module


prefixes = script("prefixes")


def decls(prefix, count, params="x: Nat", ret="Nat"):
    return "\n".join(f"fn {prefix}_{i}({params}) → {ret} {{ 0 }}" for i in range(count))


class Prefixes(unittest.TestCase):
    def test_single_dominant_prefix(self):
        src = "struct SegTree { n: Nat }\n" + decls("seg", 6, "t: SegTree") + "\nfn helper(n: Nat) → Nat { n }\n"
        found = list(prefixes.shared_text(src))
        self.assertEqual(found, [("SegTree", "seg", 6, 7)])

    def test_multi_prefix_cluster_detected(self):
        # None of swiss_ (10), slot_ (8), byte_ (7) hits 0.4 * 50 = 20 alone,
        # but together they cover 25/50 = 50% of the file.
        src = "\n".join([
            "struct SwissTable { n: Nat }",
            "struct Slot { tag: Nat }",
            decls("swiss", 10, "t: SwissTable"),
            decls("slot", 8, "s: Slot"),
            decls("byte", 7, "b: Nat"),
            "\n".join(f"fn misc{i}(n: Nat) → Nat {{ n }}" for i in range(25)),
        ])
        found = {p: (k, c, t) for k, p, c, t in prefixes.shared_text(src)}
        self.assertEqual(found, {
            "swiss": ("SwissTable", 10, 50),
            "slot": ("Slot", 8, 50),
            "byte": (None, 7, 50),
        })
        # With --dominant-only, none of the three exceeds 40%.
        self.assertEqual(list(prefixes.shared_text(src, multi=False)), [])

    def test_multi_prefix_without_structs(self):
        # Two non-type prefixes (parse_ + patient_) splitting a file.
        src = "\n".join([
            decls("parse", 8, "s: Nat"),
            decls("patient", 7, "n: Nat"),
            "\n".join(f"fn helper{i}(n: Nat) → Nat {{ n }}" for i in range(15)),
        ])
        found = {p: c for _, p, c, _ in prefixes.shared_text(src)}
        self.assertEqual(found, {"parse": 8, "patient": 7})

    def test_type_matched_prefix_in_large_file(self):
        # Even below 10% of a huge file, a prefix matching a domain type is flagged.
        src = "\n".join([
            "struct DyadicInterval { lo: Nat }",
            decls("interval", 6, "i: DyadicInterval", "DyadicInterval"),
            "\n".join(f"fn helper{i}(n: Nat) → Nat {{ n }}" for i in range(80)),
        ])
        found = list(prefixes.shared_text(src))
        self.assertEqual(found, [("DyadicInterval", "interval", 6, 86)])

    def test_multiline_signature_extracts_type(self):
        src = "\n".join([
            "struct Foo { n: Nat }",
            "\n".join(
                f"theorem foo_law_{i}(\n    x: Foo,\n    n: Nat,\n): n = n {{ Refl() }}"
                for i in range(6)
            ),
            "\n".join(f"fn other{i}(n: Nat) → Nat {{ n }}" for i in range(30)),
        ])
        found = list(prefixes.shared_text(src))
        self.assertEqual(found, [("Foo", "foo", 6, 36)])

    def test_stopwords_are_not_flagged(self):
        # Legitimate verb/preposition prefixes should never trigger, even in bulk.
        src = "\n".join([
            decls("is", 10),
            decls("has", 10),
            decls("to", 10),
            decls("of", 10),
            decls("from", 10),
        ])
        self.assertEqual(list(prefixes.shared_text(src)), [])

    def test_inside_type_namespace_ignored(self):
        # Methods already inside `namespace SortedMap { ... }` are not C-style free prefixes.
        body = "\n".join(f"    fn lookup_{i}(m: SortedMap) → Nat {{ 0 }}" for i in range(12))
        src = f"struct SortedMap {{ n: Nat }}\nnamespace SortedMap {{\n{body}\n}}\n"
        self.assertEqual(list(prefixes.shared_text(src)), [])

    def test_inside_module_namespace_still_caught(self):
        # A file wrapped in `namespace Native::Owning { fn fixed_... }` still flags `fixed_`.
        body = "\n".join(f"    fn fixed_{i}(f: Fixed) → Nat {{ 0 }}" for i in range(8))
        src = f"namespace Native::Owning {{\n{body}\n}}\n"
        found = list(prefixes.shared_text(src))
        self.assertEqual(found, [("Fixed", "fixed", 8, 8)])

    def test_below_least_not_flagged(self):
        src = decls("len", 3) + "\n" + decls("cap", 3) + "\n"
        self.assertEqual(list(prefixes.shared_text(src, least=6)), [])

    def test_cli_flags_and_output(self):
        with tempfile.TemporaryDirectory() as d:
            p = Path(d, "multi.hthr")
            p.write_text(
                "struct Slot { n: Nat }\n"
                + decls("slot", 6, "s: Slot") + "\n"
                + decls("parse", 6) + "\n"
                + "\n".join(f"fn other{i}(n: Nat) → Nat {{ n }}" for i in range(12)) + "\n",
                encoding="utf-8",
            )
            out = subprocess.check_output([sys.executable, str(HERE / "prefixes"), str(p)], text=True)
            self.assertIn("slot_", out)
            self.assertIn("parse_", out)
            self.assertIn("12 names in 1 files", out)

            dom = subprocess.check_output(
                [sys.executable, str(HERE / "prefixes"), "--dominant-only", str(p)], text=True
            )
            self.assertIn("0 names in 0 files", dom)


if __name__ == "__main__":
    unittest.main()
