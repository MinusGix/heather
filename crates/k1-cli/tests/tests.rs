//! `test gcd(1071, 462) = 21;`: a theorem without a name, which Heather proves by computing.
mod programs;
use programs::{check, check_files};

const IMPORTS: &str = "import std::std;\nimport std::word;\nimport std::data::list::list;\nstruct P { a: ℕ, b: List<ℕ> }\nfn even(n: ℕ) → Bool { n % 2 = 0 }\n";

#[test]
fn a_test_computes_or_has_a_proof() {
    let (ok, text) = check("tests", &[include_str!("tests.hthr").to_owned()]).remove(0);
    assert!(ok, "{text}");
}

/// Each source, and the end of its message.
const FAILS: &[(&str, &str)] = &[
    ("test 2 * 3 = 7;", "error: this test fails\ntest 2 * 3 = 7;\n     ^^^^^^^^^\n left: 6\nright: 7\n"),
    ("test [1, 2, 3].rev() = [3, 1, 2];", " left: [3, 2, 1]\nright: [3, 1, 2]\nthey differ at `[1]`: 2 and 1\n"),
    ("test [1, 2].rev() = [2, 1, 0];", " left: [2, 1]\nright: [2, 1, 0]\nthey differ at `[2]`: the left one ends, and the right one goes on with 0\n"),
    ("test P { a: 1 + 1, b: [1, 2] } = P { a: 2, b: [1, 3] };", "they differ at `.b[1]`: 2 and 3\n"),
    ("test (3: u8) + 254 = 2;", " left: 1\nright: 2\n"),
    // Only the part that is wrong.
    ("test 1 = 1 ∧ 2 = 3;", "test 1 = 1 ∧ 2 = 3;\n             ^^^^^\n left: 2\nright: 3\n"),
    ("test even(3);", "error: this test fails: even(3) is false\n"),
    ("test 3 < 2;", "error: this is false: 3 < 2\n"),
    ("test (n: ℕ): n + 1 = 1 + n;", "error: computing doesn't prove this test. Give it a proof, as in `test n + 0 = n { by omega }`\n"),
    ("test (n: ℕ) n = n;", "expected : and what the test says of these"),
    ("test 1 = 1", "expected ; or a proof in braces after what the test says"),
    ("priv test 1 = 1;", "expected declaration after modifier"),
];

#[test]
fn a_test_that_fails_says_where() {
    let sources: Vec<_> = FAILS.iter().map(|(source, _)| format!("{IMPORTS}{source}\n")).collect();
    for ((source, why), (ok, text)) in FAILS.iter().zip(check("tests_fail", &sources)) {
        assert!(!ok, "accepted: {source}");
        assert!(text.contains(why), "{source}\nexpected: {why}\n{text}");
    }
}

/// Nobody can use a test, and `grind` doesn't either. Its file and another one can both have some.
#[test]
fn nobody_sees_a_test() {
    let (ok, text) = check_files("tests_import", &["test 1 = 1;\nfn one → Nat { 1 }\ntest one = 1;\n".to_owned(), "import a;\ntest one = 1;\n".to_owned()]);
    assert!(ok, "{text}");
    let (ok, text) = check_files("tests_name", &["test 1 = 1;\n".to_owned(), "import a;\ntheorem t: 1 = 1 { test }\n".to_owned()]);
    assert!(!ok && text.contains("unknown name `test`"), "{text}");
}
