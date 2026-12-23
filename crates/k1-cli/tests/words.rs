//! Programs on machine words, and what their author sees when one is refused.
use std::{fs, path::PathBuf, process::Command, thread};

const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");

fn binary() -> PathBuf {
    let exe = std::env::current_exe().unwrap();
    exe.ancestors().nth(2).unwrap().join(format!("heather{}", std::env::consts::EXE_SUFFIX))
}

/// Check each source, and give whether it passed and the output.
fn check(name: &str, sources: &[String]) -> Vec<(bool, String)> {
    let dir = std::env::temp_dir().join(format!("heather-words-{}-{name}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let run = |(i, source): (usize, &String)| {
        let file = dir.join(format!("f{i}.hthr"));
        fs::write(&file, source).unwrap();
        let out = Command::new(binary()).args(["check", "--deny-axioms", "--root"]).arg(format!("{ROOT}/lib"))
            .arg("--cache").arg(format!("{ROOT}/target/k1-cache")).arg(&file).output().unwrap();
        (out.status.success(), String::from_utf8([out.stdout, out.stderr].concat()).unwrap())
    };
    // The first one fills the cache.
    let mut found: Vec<_> = sources.iter().enumerate().take(1).map(run).collect();
    let rest: Vec<_> = sources.iter().enumerate().skip(1).collect();
    for some in rest.chunks(4) {
        thread::scope(|scope| {
            let runs: Vec<_> = some.iter().map(|&x| scope.spawn(move || run(x))).collect();
            found.extend(runs.into_iter().map(|x| x.join().unwrap()));
        });
    }
    fs::remove_dir_all(&dir).unwrap();
    found
}

#[test]
fn words_are_written_like_numbers() {
    let (ok, text) = check("written", &[include_str!("words.hthr").to_owned()]).remove(0);
    assert!(ok, "{text}");
}

/// Each source, and what its message has to say.
const REFUSED: &[(&str, &str)] = &[
    // Numbers that don't fit are never cut off.
    ("fn f(x: u8) → u8 { x + 256 }", ":2:24: error: 256 is too large for `u8`: the largest is 255\n"),
    ("fn f(x: u8) → Bool { 300 == x }", ":2:22: error: 300 is too large for `u8`: the largest is 255\n"),
    ("fn f → Option<u8> { Some(256) }", ":2:26: error: 256 is too large for `u8`: the largest is 255\n"),
    ("fn f(xs: List<u8>, h: 2 < len(xs)) → List<u8> { let mut ys = xs; ys[2] := 700; ys }", ":2:75: error: 700 is too large for `u8`"),
    ("fn f(n: Nat, x: BitVec(n)) → BitVec(n) { x + 5 }", "whether 5 fits in `BitVec(n)` depends on the size, which isn't known here"),
    // Nothing is converted without being asked for.
    ("fn f(x: u8, y: u16) → u8 { x + y }", "expected: u8\n   found: u16\n"),
    ("fn f(x: u8, n: Nat) → u8 { x + n }", "expected: u8\n   found: Nat\n"),
    // Types without the operator.
    ("fn f(x, y: Bool) → Bool { x + y }", "`+` has no meaning on `Bool`. Give it one with an instance of `Operator::Add` from `std::num::operators`\n"),
    ("fn f(x: u8, b: Bool) → u8 { x << b }", "a number has to be here, and `Bool` doesn't count as one"),
    ("fn f(xs: List<u8>, b: Bool) → u8 { xs[b] }", "`List<u8>` has no elements by a `Bool`"),
    ("fn f(x: u8) → u8 { x[0] }", "`u8` has no elements by a `Nat`"),
    // Places that may be past the end.
    ("fn f(xs: List<u8>, i: u64) → u8 { xs[i] }", ":2:38: error: nothing here shows that this position is in range: counterexample to i.toNat() < len(xs) ["),
    ("fn f(xs: List<u8>, i, n: u64, fits: n.toNat() <= len(xs), h: i <= n) → u8 { xs[i] }", "counterexample to i.toNat() < len(xs) ["),
    ("fn f(xs: List<u8>, i: Nat) → u8 { if i < 4 { xs[i] } else { 0 } }", "counterexample to i < len(xs) ["),
    ("fn f(xs: List<u8>) → List<u8> { let mut ys = xs; ys[2] := 1; ys }", "counterexample to 2 < len(xs) ["),
    // In a loop the variables have their names. Here `i` could start above `n`.
    ("fn f(xs: List<u8>, n: u64, h: n.toNat() <= len(xs)) → u8 { let mut i = 0; let mut t = 0; while i != n { t := xs[i]; i := i + 1; } t }",
        "counterexample to i.toNat() < len(xs) ["),
    // Loops that may not end. `n` could be the largest word.
    ("fn f(n: u64) → u64 { let mut i = 0; while i <= n { i := i + 1; } i }", "nothing shows that this loop ends: counterexample to Succ(n.toNat()) - (i + 1).toNat() < Succ(n.toNat()) - i.toNat() ["),
    ("fn f(n: u64) → u64 { let mut i = 0; while i != n { i := i + 2; } i }", "nothing shows that this loop ends"),
    ("fn f(n: u64, g: u64 → u64) → u64 { let mut i = 0; while i < n { i := g(i); } i }", "g(i).toNat()"),
    ("fn f(b: Bool) → u64 { let mut t = 0; for i in b { t := t + 1; } t }", "`for` can't go over `Bool`. It takes a number, a list, or a type with an instance of `Operator::Count`"),
    ("fn f(a, b: u32) → u32 decreases b { if b == 0 { a } else { f(b, a - b) } }", "counterexample to (a - b).toNat() < b.toNat() ["),
    // What isn't so about words, though it is about numbers.
    ("theorem t(x, y: u8): (x + y).toNat() == x.toNat() + y.toNat() { by omega }", "omega: counterexample to (x + y).toNat() == x.toNat() + y.toNat() ["),
    ("theorem t(x: u64): x < x + 1 { by omega }", "omega: counterexample to x.toNat() < (x + 1).toNat() ["),
    ("theorem t(x, y: u8, h: y <= x): x < x - y { by omega }", "omega: counterexample to"),
];

#[test]
fn a_refusal_says_what_is_missing() {
    let sources: Vec<_> = REFUSED.iter().map(|(source, _)| format!("import std::word;\n{source}\n")).collect();
    let wrong: Vec<_> = REFUSED.iter().zip(check("refused", &sources)).filter(|((_, why), (ok, text))| *ok || !text.contains(why))
        .map(|((source, why), (_, text))| format!("{source}\nexpected `{why}` in\n{text}")).collect();
    assert!(wrong.is_empty(), "{} of {}:\n\n{}", wrong.len(), REFUSED.len(), wrong.join("\n\n"));
}
