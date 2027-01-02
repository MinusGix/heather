//! What a user of `bv_decide` sees when a goal is false or can't be read, and
//! the goals that the x86-64 model needs. `lib/std/tactic/bv/tests.hthr` has
//! the true goals about plain words.
use std::{fs, path::PathBuf, process::Command};

const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");
const WORDS: &str = "import std::tactic::bv_decide;\nimport std::num::nat;\nimport std::data::bitvec;\n";
const X86: &str = "import x86::Arith::Scalar;\nimport x86::Base::Bits;\nimport x86::Std::BitVec;\nimport x86::State::Control;\n";

fn binary() -> PathBuf { env!("CARGO_BIN_EXE_heather").into() }

/// Check these sources together, and give the output for each.
fn check(name: &str, sources: &[String]) -> Vec<(bool, String)> {
    let dir = std::env::temp_dir().join(format!("heather-bv-decide-{}-{name}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let out = sources.iter().enumerate().map(|(i, source)| {
        let file = dir.join(format!("goal{i}.hthr"));
        fs::write(&file, source).unwrap();
        let out = Command::new(binary()).args(["check", "--root"]).arg(format!("{ROOT}/lib"))
            .arg("--cache").arg(format!("{ROOT}/target/k1-cache")).arg(&file).output().unwrap();
        (out.status.success(), String::from_utf8([out.stdout, out.stderr].concat()).unwrap())
    }).collect();
    fs::remove_dir_all(&dir).unwrap();
    out
}

fn refused(name: &str, goals: &[(&str, &[&str])]) {
    let sources: Vec<_> = goals.iter().map(|(goal, _)| format!("{WORDS}{goal} {{ by bv_decide }}\n")).collect();
    for ((goal, wanted), (ok, text)) in goals.iter().zip(check(name, &sources)) {
        assert!(!ok, "{goal}: {text}");
        for part in *wanted { assert!(text.contains(part), "{goal}: no `{part}` in\n{text}") }
    }
}

#[test]
fn false_goals_have_counterexamples() {
    let example = "bv_decide: the goal can be false, for example with";
    refused("false", &[
        ("theorem a(x, y: BitVec(8), h: BitVec::unsigned_lt(x, y)): BitVec::add(x, BitVec::of_nat(1)) == y", &[example, "\n  x = ", "\n  y = "]),
        // Only one word is at fault, and it is the same every time.
        ("theorem b(x: BitVec(64), h: BitVec::unsigned_le(BitVec::of_nat(18446744073709551615), x)): BitVec::unsigned_lt(x, BitVec::add(x, BitVec::of_nat(1)))",
            &[example, "\n  x = 18446744073709551615"]),
        // Wider than a machine word, with nothing in the upper half.
        ("theorem wide(x: BitVec(128), h: BitVec::unsigned_lt(x, BitVec::of_nat(1))): BitVec::add(x, x) == BitVec::of_nat(1)", &[example, "\n  x = 0"]),
        ("theorem c(b: Bool, h: b == false): b == true", &[example, "\n  b = false"]),
        // What isn't understood is arbitrary, and the message says so.
        ("theorem d(f: BitVec(8) → BitVec(8), x: BitVec(8)): f(x) == BitVec::zero", &["the goal can be false\n", "These parts could have any value as far as bv_decide knows", "\n  f(x) = "]),
    ]);
}

#[test]
fn goals_that_cannot_be_read_say_why() {
    refused("unread", &[
        ("theorem a(n: Nat, x: BitVec(n)): BitVec::add(x, x) == x", &["bv_decide", "the width `n` isn't a known number"]),
        ("theorem b: (x: BitVec(8)) → x == x", &["starts with a quantifier. Name the variable first"]),
        ("theorem c(k: Nat): k == k", &["bv_decide: can't read `k == k` as a claim about words and bits of known width"]),
    ]);
    let missing = check("import", &["import std::data::bitvec;\ntheorem a(x: BitVec(8)): x == x { by bv_decide }\n".into()]);
    assert!(!missing[0].0 && missing[0].1.contains("bv_decide needs `import std::tactic::bv_decide;`"), "{}", missing[0].1);
}

#[test]
fn a_long_carry_chain_checks_with_the_usual_limits() {
    let source = "import std::tactic::bv_decide;
theorem carries(x: BitVec(256)): BitVec::neg(x) == BitVec::add(BitVec::complement(x), BitVec::of_nat(1)) { by bv_decide }
";
    let (ok, report) = check("carries", &[source.into()]).remove(0);
    assert!(ok, "{report}");
}

#[test]
fn complementary_words_can_cancel_in_a_sum() {
    let source = format!("{WORDS}{}", "
theorem difference(x, y: BitVec(63)): x.sub(y.complement()) == x.add(y).add(BitVec::of_nat(1)) { by bv_decide }
theorem cancel(x, y: BitVec(65)): x.add(y).complement().add(y) == x.complement() { by bv_decide }
theorem multiply(x: BitVec(8)): BitVec::mul(BitVec::of_nat(3), x.complement()) == BitVec::neg(BitVec::mul(BitVec::of_nat(3), x)).sub(BitVec::of_nat(3)) { by bv_decide }
theorem wrap(x: BitVec(1)): x.add(x.complement()) == BitVec::of_nat(1) { by bv_decide }
theorem from_given(x, y: BitVec(4), h: y == x.complement()): y.add(x) == BitVec::neg(BitVec::of_nat(1)) { by bv_decide }
theorem reverse(x: BitVec(64)): BitVec::add(BitVec::of_nat(1), x.complement()) == x.neg() { by bv_decide }
theorem under(x, y: BitVec(64)): x.complement().add(BitVec::of_nat(1)).bxor(y) == y.bxor(x.neg()) { by bv_decide }
theorem sub(x, y: BitVec(8)): x.add(y).sub(x.add(y)) == BitVec::zero { by bv_decide }
theorem empty_word(x: BitVec(0)): x.complement().add(BitVec::of_nat(1)) == x.neg() { by bv_decide }
");
    let (ok, report) = check("complements", &[source]).remove(0);
    assert!(ok, "{report}");
    let example = "bv_decide: the goal can be false, for example with";
    refused("complements-wrong", &[
        ("theorem off(x: BitVec(8)): x.complement().add(BitVec::of_nat(2)) == BitVec::neg(x)", &[example]),
        ("theorem other_term(x, y: BitVec(8)): x.sub(y) == BitVec::zero", &[example]),
        ("theorem other(x, y: BitVec(8)): x.add(y.complement()) == BitVec::neg(BitVec::of_nat(1))", &[example]),
    ]);
}

#[test]
fn shared_sums_keep_their_coefficients_and_their_variables() {
    let prefix = format!("{WORDS}
        fn twice(x: BitVec(32)) → BitVec(32) {{ x.add(x) }}
        fn triple(x: BitVec(8)) → BitVec(8) {{ x.add(x).add(x) }}
        fn rep(x: BitVec(8)) → BitVec(8) {{ triple(triple(triple(x))) }}
    ");
    let deep = format!("{}x{}", "twice(".repeat(24), ")".repeat(24));
    let sources = [
        format!("{prefix}
            theorem many(x: BitVec(32)): {deep} == BitVec::mul(BitVec::of_nat(16777216), x) {{ by bv_decide }}
            theorem both(x, y: BitVec(8)): rep(x.add(y)) == rep(y).add(rep(x)) {{ by bv_decide }}
            theorem cancel(x: BitVec(8)): rep(x).add(rep(x.complement())) == BitVec::of_nat(229) {{ by bv_decide }}"),
        format!("{prefix}theorem wrong(x, y: BitVec(8)): rep(x.add(y)) == rep(y).add(rep(y)) {{ by bv_decide }}"),
        format!("{prefix}theorem off(x: BitVec(8)): rep(x).add(rep(x.complement())) == BitVec::of_nat(228) {{ by bv_decide }}"),
    ];
    let results = check("shared_words", &sources);
    assert!(results[0].0, "{}", results[0].1);
    for (ok, report) in &results[1..] {
        assert!(!ok && report.contains("bv_decide: the goal can be false"), "{report}");
    }
}

#[test]
fn bitwise_operations_commute_with_a_common_shift() {
    let source = format!("{WORDS}{}", "
theorem left(x, y, k: BitVec(64)): BitVec::shift_left(BitVec::bxor(x, y), BitVec::to_nat(k)) == BitVec::bxor(BitVec::shift_left(x, BitVec::to_nat(k)), BitVec::shift_left(y, BitVec::to_nat(k))) { by bv_decide }
theorem right(x, y: BitVec(17), k: BitVec(6)): x.shift_right(k.to_nat()).band(y.shift_right(k.to_nat())) == x.band(y).shift_right(k.to_nat()) { by bv_decide }
theorem signed(x, y: BitVec(32), k: BitVec(6)): x.arithmetic_shift_right(k.to_nat()).bor(y.arithmetic_shift_right(k.to_nat())) == x.bor(y).arithmetic_shift_right(k.to_nat()) { by bv_decide }
theorem atoms(x, y: BitVec(8), k: Nat, h: x.shift_left(k) == y.shift_left(k)): x.shift_left(k).bxor(y.shift_left(k)) == BitVec::zero { by bv_decide }
");
    let (ok, report) = check("shifts", &[source]).remove(0);
    assert!(ok, "{report}");
}

#[test]
fn different_shifts_can_disagree() {
    let example = "bv_decide: the goal can be false, for example with";
    refused("different-shifts", &[
        ("theorem counts(x, y, i, j: BitVec(8)): x.shift_left(i.to_nat()).bxor(y.shift_left(j.to_nat())) == x.bxor(y).shift_left(i.to_nat())", &[example]),
        ("theorem directions(x, y, k: BitVec(8)): x.shift_left(k.to_nat()).bxor(y.shift_right(k.to_nat())) == x.bxor(y).shift_left(k.to_nat())", &[example]),
        ("theorem signs(x, y, k: BitVec(8)): x.shift_right(k.to_nat()).bxor(y.arithmetic_shift_right(k.to_nat())) == x.bxor(y).shift_right(k.to_nat())", &[example]),
    ]);
}

#[test]
fn rewriting_part_of_a_goal_still_leaves_the_rest_to_prove() {
    let example = "bv_decide: the goal can be false, for example with";
    refused("rewritten", &[
        ("theorem sum(x, y, z: BitVec(8)): x.add(y.add(z)) == z.add(y.add(z))", &[example]),
        ("theorem bit(x, y: BitVec(8)): x.add(y).sub(y).eq_bit(x) == false", &[example]),
    ]);
}

#[test]
fn a_proof_that_is_too_long_says_so() {
    refused("long", &[(
        "theorem a(x, k: BitVec(96)): x.shift_right(k.to_nat()).shift_left(k.to_nat()).shift_right(k.to_nat()) == x.shift_right(k.to_nat())",
        &["the kernel ran out of steps", "The tactic found a proof, but it is too long.", "For `bv_decide`, try smaller words"],
    )]);
}

#[test]
fn flags_and_registers_of_the_x86_model() {
    let source = format!("{WORDS}{X86}{}", "
theorem add_carry(a, b: Bits(64), f: Flags): (Scalar::addFlags(a, b, BitVec::add(a, b), f)).cf == BitVec::carry_out(a, b, false) { by bv_decide }
theorem sub_borrow(a, b: Bits(64), f: Flags): (Scalar::subFlags(a, b, BitVec::sub(a, b), f)).cf == BitVec::unsigned_lt_bit(a, b) { by bv_decide }
theorem jump_less(a, b: Bits(64), f: Flags): Bool::xor((Scalar::subFlags(a, b, a - b, f)).sf, (Scalar::subFlags(a, b, a - b, f)).of) == BitVec::signed_lt_bit(a, b) { by bv_decide }
theorem jump_equal(a, b: Bits(64), f: Flags): (Scalar::compareFlags(a, b, f)).zf == true → a == b { by bv_decide }
theorem high_byte(x: Bits(64), y: Bits(8)): Bits::slice(Bits::splice(x, 8, y), 8, 8) == y { by bv_decide }
theorem high_half(x, y: Bits(16)): Bits::slice(BitVec::append(x, y), 16, 16) == x { by bv_decide }
");
    let out = check("x86", &[source]);
    assert!(out[0].0, "{}", out[0].1);
}

/// Another tactic in the same file starts from the declarations before it, so
/// it has to allow for what their certificates cost.
#[test]
fn works_next_to_other_tactics() {
    let source = format!("{WORDS}{}", "
theorem long(x, k: BitVec(64)): BitVec::unsigned_le(BitVec::shift_right(x, BitVec::to_nat(k)), x) { by bv_decide }
theorem after(a, b: Nat, h: a < b): a <= b { by omega }
theorem both(x: BitVec(8), a, b: Nat, h: a < b): And<a <= b, BitVec::band(x, x) == x> { And::mk(by omega, by bv_decide) }
");
    let out = check("mixed", &[source]);
    assert!(out[0].0, "{}", out[0].1);
}
