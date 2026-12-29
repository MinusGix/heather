"""Offline importer tests. Build the release checker first for the correction test."""
from dataclasses import replace
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory
import unittest

from dependencies import Call, audit, plan, scan, signature
from review import ANNEX, INSERTION, NOTE, WEB_SCOPE, agreement, web_replacement
from source import (CORRECTIONS, DIRECTORY, OUTPUT, ROOT, TARGET, TRAVERSAL, Correction, Step,
                    correct, extract, inventory, pinned_snapshot, read_algorithms, tally)
from structured import witness
from translate import emit, explain, generate, translate, verify
from value_steps import term, value_steps

SNAPSHOT = pinned_snapshot()
# Deliberately broken input, never a difference from the actual edition.
FIX = Correction(
    "sec-binary-logical-operators-runtime-semantics-evaluation",
    "CoalesceExpression : CoalesceExpressionHead `??` BitwiseORExpression",
    "1. If _lVal_ is neither *undefined* nor *+0*<sub>𝔽</sub>, return _lVal_.",
    "1. If _lVal_ is neither *undefined* nor *null*, return _lVal_.",
    "Test mutation. Zero must suppress the right operand.",
)
BROKEN = SNAPSHOT.replace(FIX.after, FIX.before)
EARLIER_BRANCH = SNAPSHOT.replace(
    FIX.after + "\n        1. Let _rRef_ be ? Evaluation of |BitwiseORExpression|.\n"
    "        1. Return ? GetValue(_rRef_).",
    """1. If _lVal_ is either *undefined* or *null*, then
          1. Let _rRef_ be ? Evaluation of |BitwiseORExpression|.
          1. Return ? GetValue(_rRef_).
        1. Else,
          1. Return _lVal_.""",
)


class Import(unittest.TestCase):
    def test_exact_regeneration(self):
        model = generate(read_algorithms(SNAPSHOT), CORRECTIONS)
        self.assertEqual(model.keys(), {OUTPUT, TRAVERSAL})
        verify(model)
        with self.assertRaisesRegex(ValueError, "traversal.hthr is stale"):
            verify({**model, TRAVERSAL: model[TRAVERSAL] + "\n"})
        self.assertEqual(len(read_algorithms(SNAPSHOT)), 21)
        self.assertNotIn("IsLooselyEqual", translate(SNAPSHOT))

    def test_wrong_revision(self):
        with self.assertRaisesRegex(ValueError, "expected unmodified"):
            extract(BROKEN.encode())

    def test_show_trace_from_a_step_to_the_emitted_definition(self):
        algorithms = read_algorithms(SNAPSHOT)
        code = generate(algorithms, ())
        for algorithm in algorithms:
            with self.subTest(rule=algorithm.name):
                view = explain(algorithm.name, algorithms, (), code)
                self.assertIn(algorithm.clause, view)
                for number, step in enumerate(algorithm.steps, algorithm.first_line):
                    self.assertTrue(SNAPSHOT.splitlines()[number - 1].endswith(step))
                    self.assertIn(f"{number:3} | {step}", view)
                number, body = view.rsplit("algorithms.hthr:", 1)[1].split("\n", 1)
                self.assertEqual(code[OUTPUT].splitlines()[int(number) - 1], body.splitlines()[0])
                if algorithm.production:
                    number, proof = view.rsplit("traversal.hthr:", 1)[1].split("\n", 1)
                    self.assertEqual(code[TRAVERSAL].splitlines()[int(number) - 1], proof.splitlines()[0])
        self.assertIn("fn Value::compare(", explain("SameValue", algorithms, (), code))
        with self.assertRaisesRegex(ValueError, "selected operation"):
            explain("==", algorithms, (), code)
        repaired = explain("??", read_algorithms(BROKEN), [FIX], generate(read_algorithms(BROKEN), [FIX]))
        self.assertIn(" | " + FIX.before, repaired)
        self.assertIn("    + " + FIX.after, repaired)
        self.assertIn(FIX.reason, repaired)

    def test_inventory_distinguishes_the_two_excluded_productions_and_examples(self):
        full = inventory(SNAPSHOT + "<emu-alg example>\n1. Let _x_ be 0.\n</emu-alg>")
        selected = tally(["\n".join(a.steps) for a in read_algorithms(SNAPSHOT)])
        self.assertEqual((full["blocks"], full["steps"]), (23, 117))
        self.assertEqual((selected["blocks"], selected["steps"], selected["Assert"]), (21, 105, 1))

    def test_reordering_productions_preserves_names_and_corrections(self):
        left = BROKEN.index("\n      <emu-grammar>LogicalANDExpression")
        right = BROKEN.index("\n      <emu-grammar>CoalesceExpression")
        end = BROKEN.index("\n    </emu-clause>", right)
        swapped = BROKEN[:left] + BROKEN[right:end] + BROKEN[left:right] + BROKEN[end:]
        self.assertEqual(generate(read_algorithms(swapped), [FIX]), generate(read_algorithms(BROKEN), [FIX]))

    def test_only_paired_evaluation_and_read_can_be_lifted(self):
        # Both variables are in scope and have the right type. Re-reading
        # the left reference cannot be represented by reading each child.
        stale = SNAPSHOT.replace("Let _rVal_ be ? GetValue(_rRef_).", "Let _rVal_ be ? GetValue(_lRef_).")
        with self.assertRaisesRegex(ValueError, "strict_eq step 3: .*GetValue of its result"):
            translate(stale)
        missing = SNAPSHOT.replace("          1. Perform ? GetValue(_expr_).\n", "")
        with self.assertRaisesRegex(ValueError, "discard step 1: .*GetValue of its result"):
            translate(missing)

    def test_formal_parameters_are_bound_by_position(self):
        renamed = SNAPSHOT.replace("_argument_", "_arg_")
        self.assertEqual(translate(renamed), translate(SNAPSHOT))
        arg = next(a for a in read_algorithms(renamed) if a.name == "ToBoolean")
        self.assertIn("_arg_:", arg.header)
        self.assertIn("_arg_", arg.steps[0])
        with self.assertRaisesRegex(ValueError, "undeclared parameter _argument_"):
            translate(SNAPSHOT.replace("_argument_:", "_arg_:"))
        with self.assertRaisesRegex(ValueError, "unexpected signature"):
            translate(SNAPSHOT.replace("_y_:", "_x_:"))

    def test_a_pair_of_boolean_guards_must_describe_equality(self):
        joint = "If _x_ and _y_ are both *true* or both *false*, return *true*."
        first = "If _x_ is *true* and _y_ is *true*, return *true*."
        second = "If _x_ is *false* and _y_ is *false*, return *true*."
        split = SNAPSHOT.replace(joint, first + "\n          1. " + second)
        self.assertIn(second, split)
        self.assertEqual(translate(split), translate(SNAPSHOT))
        with self.assertRaisesRegex(ValueError, "do not describe equality"):
            translate(split.replace(second, second.replace("_y_ is *false*", "_y_ is *true*")))

    def test_earlier_returns_and_else_require_terminal_paths(self):
        rule = next(a for a in read_algorithms(SNAPSHOT) if a.name == "BigInt::equal")
        for separator in ["; otherwise ", "; otherwise, ", ". Otherwise, "]:
            compact = "1. If ℝ(_x_) = ℝ(_y_), return *true*" + separator + "return *false*."
            self.assertEqual(emit(replace(rule, steps=(compact,))), emit(rule))
        removed = EARLIER_BRANCH.replace("          1. Return ? GetValue(_rRef_).\n        1. Else,", "        1. Else,")
        with self.assertRaisesRegex(ValueError, "two terminal branches"):
            translate(removed)

    def test_earlier_host_rule_needs_the_linked_normative_replacement(self):
        rule = next(a for a in read_algorithms(SNAPSHOT) if a.name == "ToBoolean")
        earlier = replace(rule, steps=(*rule.steps[:2], NOTE, rule.steps[-1]))
        text = f"""<emu-annex id="sec-additional-ecmascript-features-for-web-browsers" namespace="annexB" normative>
  <p>{WEB_SCOPE}</p>
  <emu-annex id="{ANNEX}">
    <h1>Changes to ToBoolean</h1>
    <p>The following step replaces step <emu-xref href="#{INSERTION}"></emu-xref> of ToBoolean:</p>
    <emu-alg replaces-step="{INSERTION}">
      {rule.steps[3]}
    </emu-alg>
  </emu-annex>
</emu-annex>"""
        self.assertEqual(web_replacement(earlier, text), rule)
        changed = web_replacement(earlier, text.replace("return *false*", "return *true*"))
        self.assertNotEqual(emit(changed), emit(rule))
        for bad in ["", text * 2, text.replace(WEB_SCOPE, "Informative."), text.replace("Changes to", "Other")]:
            with self.assertRaises(ValueError):
                web_replacement(earlier, bad)

    def test_missing_or_duplicate_clause(self):
        with self.assertRaisesRegex(ValueError, "missing clauses: sec-toboolean"):
            read_algorithms(SNAPSHOT.replace('id="sec-toboolean"', 'id="other"'))
        with self.assertRaisesRegex(ValueError, "duplicate"):
            read_algorithms(SNAPSHOT + SNAPSHOT)

    def test_reject_unrecognized_source(self):
        cases = [
            ("_x_: a Number,", "_x_: a BigInt,", "unexpected signature"),
            ("`&amp;&amp;`", "`&amp;`", "unexpected or duplicate production"),
            ("1. Perform ? GetValue(_expr_).", "1. Suspend.", "sec-void-operator.*step 2: unsupported step"),
            ("1. Perform ? GetValue(_expr_).", "1. Perform ! GetValue(_expr_).", "unsupported expression"),
            ("_expr_ be ? Evaluation", "_expr_ be Evaluation", "unsupported expression"),
            ("the first |AssignmentExpression|", "|AssignmentExpression|", "unsupported term"),
            ("? GetValue(_rRef_)", "? GetValue(_missing_)", "unsupported term '_missing_'"),
            ("? GetValue(_rRef_)", "? GetValue(_lVal_)", "expected reference or value"),
            ("_rRef_ be", "_lRef_ be", "duplicate binding"),
            ("SameValueNonNumber(_x_, _y_)", "Other(_x_, _y_)", "expected the SameType"),
            ("Assert: SameType(_x_, _y_)", "Assert: SameType(_x_, _x_)", "expected the SameType assertion"),
            ("1. NOTE: All other ECMAScript language values are compared by identity.",
             "1. If NOTE: All other ECMAScript language values are compared by identity, return *false*.",
             "expected the identity rule"),
            ("the same code units", "the same code points", "expected Boolean test"),
            ("ℝ(_x_) = ℝ(_y_)", "ℝ(_x_) < ℝ(_y_)", "expected Boolean test"),
            ("[[IsHTMLDDA]]", "[[OtherSlot]]", "unknown normative-optional"),
        ]
        for before, after, reason in cases:
            with self.subTest(change=after):
                self.assertIn(before, SNAPSHOT)
                with self.assertRaisesRegex(ValueError, reason):
                    translate(SNAPSHOT.replace(before, after))

    def test_corrections_are_local_and_unambiguous(self):
        for source, fixes, reason in [
            (SNAPSHOT, [FIX], "stale"),
            (BROKEN, [replace(FIX, production="other")], "stale"),
            (BROKEN, [FIX, FIX], "conflicting"),
            (BROKEN, [replace(FIX, reason="")], "need a reason"),
            (BROKEN, [replace(FIX, after=FIX.after + "\n1. Return _lVal_.")], "single changed step"),
            (BROKEN, [replace(FIX, after="  " + FIX.after)], "single changed step"),
            (BROKEN, [replace(FIX, after="1. Unsupported.")], "unsupported step"),
        ]:
            with self.subTest(reason=reason), self.assertRaisesRegex(ValueError, reason):
                translate(source, fixes)
        algorithms = read_algorithms(BROKEN)
        rule = next(a for a in algorithms if a.production == FIX.production)
        with self.assertRaisesRegex(ValueError, "ambiguous"):
            correct([replace(rule, steps=rule.steps * 2)], [FIX])


def invoke(name, *args):
    return {"InvokeAbstractOperationExpression": {"name": name, "args": list(args), "tag": {"None": {}}}}


def marked(check, expr):
    return {"ReturnIfAbruptExpression": {"check": check, "expr": expr}}


class Dependencies(unittest.TestCase):
    def test_structured_evaluation_uses_the_grammar_target_and_the_exact_read(self):
        rule = next(a for a in read_algorithms(SNAPSHOT) if a.name == "void")
        grammar = """UnaryExpression[Yield, Await] :
  `!` UnaryExpression[?Yield, ?Await]
  `void` UnaryExpression[?Yield, ?Await]
"""
        target = {"lhsName": "UnaryExpression", "idx": 1, "subIdx": 0}
        op = {"methodName": "Evaluation", "isStatic": False, "withParams": [], "retTy": "unknown",
              "target": {"Target": target}}
        nt = {"name": "UnaryExpression", "flags": [], "ordinal": None}
        call = {"name": "Evaluation", "args": [], "base": {"NonterminalLiteral": nt},
                "prefix": None, "tag": {"None": {}}}
        ref = {"Variable": {"name": "result", "nt": None}}
        read = {"Variable": {"name": "result", "nt": None}}
        get = marked(True, invoke("GetValue", {"ReferenceExpression": {"ref": read}}))
        steps = [
            {"LetStep": {"variable": ref, "expr": marked(True, {"InvokeSyntaxDirectedOperationExpression": call})}},
            {"PerformStep": {"expr": get}},
            {"ReturnStep": {"expr": {"UndefinedLiteral": {}}}},
        ]
        block = {"StepBlock": {"steps": [{"SubStep": {"directive": None, "step": s}} for s in steps]}}
        parsed = {"head": {"SyntaxDirectedOperationHead": op}, "body": {"BlockStep": {"block": block}}}
        self.assertIn("Take(p0, λ _ => Yield(Undefined))", witness(rule, parsed, grammar))
        for obj, key, change, error in [
            (target, "idx", 0, "unexpected production"),
            (target, "idx", -1, "invalid alternative"),
            (target, "subIdx", 1, "unexpected optional symbols"),
            (op, "isStatic", True, "unexpected Evaluation header"),
            (read["Variable"], "name", "other", "preceding reference"),
            (get["ReturnIfAbruptExpression"], "check", False, r"expected \?"),
        ]:
            with self.subTest(change=key):
                previous, obj[key] = obj[key], change
                with self.assertRaisesRegex(ValueError, error):
                    witness(rule, parsed, grammar)
                obj[key] = previous

    def test_the_structured_reader_preserves_both_zeros(self):
        for x, sign in [(-0.0, "-"), (0.0, "+")]:
            self.assertEqual(term({"NumberLiteral": {"double": x}}), f"*{sign}0*<sub>𝔽</sub>")
        with self.assertRaisesRegex(ValueError, "unexpected Number"):
            term({"NumberLiteral": {"double": 1.0}})

    def test_an_unparsed_condition_needs_an_exact_interpretation_in_its_operation(self):
        test = "_x_ and _y_ have the same length and the same code units in the same positions"
        raw = {"str": f"If {test}, return *true*.", "block": None}
        node = {"YetStep": {"expr": {"YetExpression": raw}}}
        steps, reviewed = value_steps("SameValueNonNumber", node)
        self.assertEqual(steps, (Step(1, test, (Step(1, "Return *true*"),)),))
        self.assertEqual(reviewed, ["UTF-16 sequence equality"])
        with self.assertRaisesRegex(ValueError, "unreviewed prose"):
            value_steps("ToBoolean", node)
        raw["str"] = raw["str"].replace("code units", "code points")
        with self.assertRaisesRegex(ValueError, "unreviewed prose"):
            value_steps("SameValueNonNumber", node)

    def test_arity_and_markers_belong_to_their_immediate_calls(self):
        rule = next(a for a in read_algorithms(SNAPSHOT) if a.name == "!")
        arities = {"ToBoolean": 1}
        read = invoke("GetValue", {})
        body = invoke("ToBoolean", marked(True, read))
        calls = scan(body)
        self.assertEqual(calls.named, [Call("ToBoolean", 1, ""), Call("GetValue", 1, "?")])
        audit(rule, calls, arities)
        for bad in [read, marked(False, read), marked(True, invoke("GetValue")),
                    marked(True, body), invoke("ToBoolean", {}, {}), invoke("ToNumber", {}),
                    {"InvokeMethodExpression": {}}, {"YetOther": {}}]:
            with self.subTest(node=bad), self.assertRaises(ValueError):
                audit(rule, scan(bad), arities)

    def test_recursive_plan_stops_at_implemented_operations_and_reports_open_calls(self):
        operations = {
            "A": [invoke("Ready"), marked(False, invoke("B", marked(True, invoke("A"))))],
            "B": {"YetStep": {"expr": {"YetExpression": {
                "str": "An unparsed guard", "block": [{"InvokeMethodExpression": {}}, invoke("Missing")],
            }}}},
            "Ready": invoke("NotNeeded"),
        }
        report = plan("A", operations, {"Ready"})
        self.assertEqual(report.count("  A →"), 1)
        for text in ["3 names", "!B", "?A", "1 × !", "1 unparsed", "InvokeMethodExpression",
                     "Missing: no named body", "Already modeled: Ready"]:
            self.assertIn(text, report)
        self.assertNotIn("NotNeeded", report)
        with self.assertRaisesRegex(ValueError, "no abstract operation"):
            plan("Missing", operations, {})

    def test_numeric_signature_and_calls_preserve_the_receiver_type(self):
        args = [{"Param": {"name": n, "ty": "a Number", "kind": {"Normal": {}}}} for n in "xy"]
        head = {"NumericMethodHead": {"baseTy": "a Number", "name": "equal", "params": args,
                                      "retTy": "a Boolean"}}
        self.assertEqual(signature(head), "Number::equal ( _x_: a Number, _y_: a Number, ): a Boolean")
        call = {"InvokeNumericMethodExpression": {"base": "Number", "name": "equal", "args": [{}, {}]}}
        self.assertEqual(scan(call).named, [Call("Number::equal", 2, "")])
        args[1]["Param"]["kind"] = {"Optional": {}}
        with self.assertRaisesRegex(ValueError, "parameter kind"):
            signature(head)


class Check(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory(dir=TARGET)
        self.addCleanup(temp.cleanup)
        self.directory = Path(temp.name)
        self.file = self.directory / OUTPUT.name
        for file in ["evaluation.hthr", "values.hthr"]:
            shutil.copy(DIRECTORY / file, self.directory)

    def check(self, file):
        return subprocess.run(
            [ROOT / "scripts/capped", TARGET / "release/heather", "check", "--cache",
             TARGET / "k1-cache", "--root", self.directory, self.directory / file], cwd=ROOT, text=True,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )

    def test_review_distinguishes_renaming_from_a_changed_branch(self):
        self.file.write_bytes(OUTPUT.read_bytes())
        path = self.directory / "review.hthr"
        renamed = EARLIER_BRANCH.replace("_lVal_", "_leftValue_")
        path.write_text(agreement(renamed.encode()), encoding="utf-8")
        self.assertIn("match left.read().run(s).fst", path.read_text())
        result = self.check(path.name)
        self.assertEqual(result.returncode, 0, result.stdout)
        path.write_text(agreement(BROKEN.encode()), encoding="utf-8")
        result = self.check(path.name)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("candidate_Operand_coalesce", result.stdout)
        self.assertIn("`Refl()` proves an equality only", result.stdout)

    def test_the_type_guard_must_discharge_the_generated_proof(self):
        changed = SNAPSHOT.replace("_x_ is a Number and _y_ is a Number",
                                   "_x_ is a Number and _y_ is an Object")
        self.file.write_text(translate(changed), encoding="utf-8")
        result = self.check(self.file.name)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("impossible_ft(same)", result.stdout)
        self.assertIn("same_type(Object(", result.stdout)

    def test_the_generated_equation_rejects_swapped_operands(self):
        wrong = translate(SNAPSHOT).replace("host.logical_or(left, right)", "host.logical_or(right, left)")
        self.file.write_text(wrong, encoding="utf-8")
        result = self.check(self.file.name)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("`Refl()` proves an equality only", result.stdout)
        self.assertIn("LogicalOr(a, b).operand", result.stdout)

    def test_the_generated_congruence_rejects_swapped_branches(self):
        for file in ["algorithms.hthr", "contexts.hthr"]:
            shutil.copy(DIRECTORY / file, self.directory)
        path = self.directory / TRAVERSAL.name
        wrong = TRAVERSAL.read_text().replace("Branch(l_val, Read(yes), Read(no))", "Branch(l_val, Read(no), Read(yes))")
        path.write_text(wrong, encoding="utf-8")
        result = self.check(path.name)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("`Refl()` proves an equality only", result.stdout)
        self.assertIn("== host.conditional(condition.before, yes.before, no.before)", result.stdout)
        self.assertIn("Read(no), Read(yes)", result.stdout)

    def test_a_well_typed_bug_fails_the_proof_then_a_local_correction_repairs_it(self):
        (self.directory / "witness.hthr").write_text("""import self::algorithms;

theorem zero_kept:
    let zero := Number(JSNumber::zero(false));
    Operand::literal(zero).coalesce(Operand::throwing(Null)).run(()) = (Ok(zero), ())
{
    Refl()
}
""", encoding="utf-8")
        shutil.copy(DIRECTORY / "contexts.hthr", self.directory)
        # The direct translation and its traversal still agree with one another.
        for path, code in generate(read_algorithms(BROKEN), ()).items():
            (self.directory / path.name).write_text(code, encoding="utf-8")
        result = self.check(TRAVERSAL.name)
        self.assertEqual(result.returncode, 0, result.stdout)
        result = self.check("witness.hthr")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("`Refl()` proves an equality only", result.stdout)
        model = generate(read_algorithms(BROKEN), [FIX])
        repaired = model[OUTPUT]
        self.assertIn(FIX.reason, repaired)
        self.assertEqual(repaired.replace(f"// Correction: {FIX.reason}\n", ""), translate(SNAPSHOT))
        self.assertEqual(model[TRAVERSAL], TRAVERSAL.read_text())
        self.file.write_text(repaired, encoding="utf-8")
        result = self.check("witness.hthr")
        self.assertEqual(result.returncode, 0, result.stdout)


if __name__ == "__main__":
    unittest.main()
