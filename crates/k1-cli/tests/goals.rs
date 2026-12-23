//! Proofs that work on their goals, and what their author sees when one fails.
//! `docs/language/working-on-goals-design.md` explains them.
use std::{fs, path::PathBuf, process::Command, thread};

const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");

fn binary() -> PathBuf { env!("CARGO_BIN_EXE_heather").into() }

/// Check each source, and give whether it passed and the output.
fn check(name: &str, sources: &[String]) -> Vec<(bool, String)> {
    let dir = std::env::temp_dir().join(format!("heather-goals-{}-{name}", std::process::id()));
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
fn proofs_name_and_change_their_goals() {
    let (ok, text) = check("written", &[include_str!("goals.hthr").to_owned()]).remove(0);
    assert!(ok, "{text}");
}

/// Each source, and everything its message has to say.
const REFUSED: &[(&str, &[&str])] = &[
    // `apply` is for one goal that is left.
    ("theorem t<K: OrderedRing>(a, b: K, h: 0 <= a, g: 0 <= b): 0 <= a + b { apply K.le_trans; by linarith }",
        &["`K.le_trans` leaves 2 goals, and `apply` is for one. Write the others as arguments: `K.le_trans(h := …, g := …)`", "\n  h: 0 <= ", "\n  g: "]),
    ("theorem t<K: Order>(x, y, z: K, h: x <= y, k: y <= z): x <= z { apply Order::le_trans(h); k }",
        &["nothing is left to prove after `Order::le_trans`. Leave out `apply`"]),
    // A tactic for every goal says which it can't prove.
    ("theorem low<K: OrderedRing>({ a, b, c: K }, ha: 0 <= a, hb: 0 <= b, hc: a + b <= c): 0 <= c { by linarith }
        theorem t<K: OrderedRing>(a, b: K, p: 1 <= a): 0 <= a + b { low(a := a, b := b, .. := by linarith) }",
        &["`.. :=` fails in 1 of 3 goals", "\n  hb: 0 <= b\n    linarith failed: no sum of these gives"]),
    ("inductive Color { Red, Green, Blue }
        fn code(c: Color) → Nat { match c { Red => 1, Green => 5, Blue => 4 } }
        theorem t(c: Color): code(c) <= 3 { match c { _ => by omega } }",
        &["`_` fails in 2 of 3 cases", "\n  Green\n    omega: ", "\n  Blue\n    omega: "]),
    // Everything that a call lacks, by name.
    ("theorem low<K: OrderedRing>({ a, b: K }, ha: 0 <= a, hb: 0 <= b): 0 <= a + b { by linarith }
        theorem t<K: OrderedRing>(a, b: K): 0 <= a + b { low(a := a, b := b) }",
        &["`low` needs these, and nothing in scope proves them:\n", "\n  ha: 0 <= a\n  hb: 0 <= b\n"]),
    // `rw` has to find what it changes, and a reason for `≈`.
    ("theorem t(a, b, c: Nat, h: a = b, p: b < c): b < c { rw(h); p }", &["rw found no `a` in the goal\n", "\n  b < c\n"]),
    ("theorem t(a, b, c: Nat, h: a = b, p: b < c): b < c { rw(h) in p; p }", &["rw found no `a` in this hypothesis\n", "\n  b < c\n"]),
    ("theorem t(a, b, c: Nat, h: a < b, p: b < c): b < c { rw(h); p }", &["rw takes proofs of `=` and `≈`, and this proves `a < b`"]),
    ("register rw Order::le_congr;
        theorem t<K: Order>(f: K → K, a, b, c: K, h: a ≈ b, p: f(b) <= c): f(a) <= c { rw(h); p }",
        &["rw can't change `a` to `b` in `f(a)`: no theorem says that this respects `≈`. One that does can be added with `register rw name;`"]),
    ("theorem t(a, b: Nat, h: a = b, p: b < 3): a < 4 { let q := { rw(h); p }; by omega }", &["`rw` works on a goal, and nothing here says what to prove"]),
    // A chain of an order has no sums, so the message doesn't mention them.
    ("theorem t<K: Order>(x, y, z: K, h: x <= y, g: y <= z): x < z { by linarith }",
        &["linarith failed: no chain of these gives x < z\n", "\n  x <= y\n  y <= z\n"]),
];

#[test]
fn a_refusal_says_what_is_left_to_prove() {
    let sources: Vec<_> = REFUSED.iter().map(|(text, _)| format!("import std::algebra::ordered_ring;\nimport std::num;\n{text}\n")).collect();
    for ((source, reasons), (ok, text)) in REFUSED.iter().zip(check("refused", &sources)) {
        assert!(!ok, "accepted: {source}");
        for reason in *reasons { assert!(text.contains(reason), "{source}\nexpected {reason:?} in\n{text}"); }
    }
}
