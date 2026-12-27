//! Programs on machine words, and what their author sees when one is refused.
mod programs;
use programs::{check, wrong_refusals};

#[test]
fn words_are_written_like_numbers() {
    let (ok, text) = check("written", &[include_str!("words.hthr").to_owned()]).remove(0);
    assert!(ok, "{text}");
}

#[test]
fn arrays_have_methods() {
    let (ok, text) = check("arrays", &[include_str!("arrays.hthr").to_owned()]).remove(0);
    assert!(ok, "{text}");
}

#[test]
fn positions_belong_to_one_list() {
    let (ok, text) = check("index", &[include_str!("index.hthr").to_owned()]).remove(0);
    assert!(ok, "{text}");
    const IMPORTS: &str = "import std::data::list::index;\nimport std::tactic::ground;\n";
    wrong_refusals("positions", IMPORTS, &[
        // The number is still inside, and another item stands there.
        ("fn f(xs: List<ℕ>, i: Index(xs)) → ℕ { let now := xs.insert_at(Gap::of(xs, 0), 3); now[i] }",
            "error: this position is one in `xs`, and here it is used for `xs.insert_at(Gap::of(xs, 0), 3)`. `i.follow()` is what became"),
        ("fn f(xs, ys: List<ℕ>, i: Index(xs), same: xs.len() = ys.len()) → ℕ { ys[i] }", "this position is one in `xs`, and here it is used for `ys`"),
        ("fn f(xs: List<ℕ>, i: Index(xs)) → List<ℕ> { let mut ys := xs ++ [1]; ys[i] := 2; ys }", "this position is one in `xs`, and here it is used for `xs ++ [1]`"),
        // The item itself can be gone.
        ("fn f(xs: List<ℕ>, i, k: Index(xs)) → Index(xs.remove_at(k)) { i.follow() }", "k.at := i.at"),
        ("fn f(xs: List<ℕ>, i: Index(xs)) → Index(xs.rev()) { i.follow() }", "there is no instance of `Index::Follows<Nat>(xs, xs.rev())`"),
        // A gap can be behind the last item.
        ("fn f(xs: List<ℕ>, g: Gap(xs)) → ℕ { xs[g] }", "`List<Nat>` has no elements by a `Gap<Nat>(xs, Nat)`"),
    ]);
}

#[test]
fn keys_belong_to_one_map() {
    let (ok, text) = check("keys", &[include_str!("keys.hthr").to_owned()]).remove(0);
    assert!(ok, "{text}");
    const IMPORTS: &str = "import std::finite::map;\nimport std::data::map::key;\nimport std::tactic::ground;\n";
    wrong_refusals("keys", IMPORTS, &[
        // A key belongs to its own map, not a later one.
        ("fn f(m: FinMap<ℕ, ℕ>, k: Key(m)) → ℕ { let n := m.insert(0, 1); n[k] }",
            "error: this position is one in `m`, and here it is used for `m.insert(0, 1)`. `k.follow()` is what became"),
        ("fn f(m, n: FinMap<ℕ, ℕ>, k: Key(m)) → ℕ { n[k] }", "this position is one in `m`, and here it is used for `n`"),
        // Following across `remove` requires knowing the key wasn't removed.
        ("fn f(m: FinMap<ℕ, ℕ>, k: Key(m), x: ℕ) → Key(m.remove(x)) { k.follow() }", "k.at"),
        // Plain-key indexing without membership is refused cleanly (not as a container mismatch).
        ("fn f(m: FinMap<ℕ, ℕ>, k: ℕ) → ℕ { m[k] }", "nothing here shows that this position is in range"),
    ]);
}

/// Each source, and what its message has to say.
const REFUSED: &[(&str, &str)] = &[
    // Numbers that don't fit are never cut off.
    ("fn f(x: u8) → u8 { x + 256 }", ":2:24: error: 256 is too large for `u8`: the largest is 255\n"),
    ("fn f(x: u8) → Bool { 300 == x }", ":2:22: error: 300 is too large for `u8`: the largest is 255\n"),
    ("fn f → Option<u8> { Some(256) }", ":2:26: error: 256 is too large for `u8`: the largest is 255\n"),
    ("fn f(xs: List<u8>, h: 2 < xs.len()) → List<u8> { let mut ys = xs; ys[2] := 700; ys }", ":2:76: error: 700 is too large for `u8`"),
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
    ("fn f(xs: List<u8>, i: u64) → u8 { xs[i] }", ":2:38: error: nothing here shows that this position is in range: counterexample to i.to_nat() < xs.len() ["),
    ("fn f(xs: List<u8>, i, n: u64, fits: n.to_nat() <= xs.len(), h: i <= n) → u8 { xs[i] }", "counterexample to i.to_nat() < xs.len() ["),
    ("fn f(xs: List<u8>, i: Nat) → u8 { if i < 4 { xs[i] } else { 0 } }", "counterexample to i < xs.len() ["),
    ("fn f(xs: List<u8>) → List<u8> { let mut ys = xs; ys[2] := 1; ys }", "counterexample to 2 < xs.len() ["),
    // The length of an array is a part of its type.
    ("fn f(v: [u8; 4]) → u8 { v[4] }", "nothing here shows that this position is in range: unproved: 4 < 4\n"),
    ("fn f<n: ℕ>(v: [u8; n], i: ℕ) → u8 { v.at(i) }", "`v.at` needs `i < n`. Nothing in scope proves it, nor does `by omega`:\n"),
    ("def v: [ℕ; 4] := Array::of([1, 2, 3]);", "`Array::of` needs `[1, 2, 3].len() == 4`. Nothing in scope proves it, nor does `by omega`:\n"),
    ("fn f<n: ℕ>(v: [u8; n]) → [u8; n] { v.push(0) }", "expected: [u8; n]\n   found: [u8; n + 1]\n"),
    // In a loop the variables have their names. Here `i` could start above `n`.
    ("fn f(xs: List<u8>, n: u64, h: n.to_nat() <= xs.len()) → u8 { let mut i = 0; let mut t = 0; while i != n { t := xs[i]; i := i + 2; } t }",
        "counterexample to i.to_nat() < xs.len() ["),
    // Loops that may not end. `n` could be the largest word.
    ("fn f(n: u64) → u64 { let mut i = 0; while i <= n { i := i + 1; } i }", "nothing shows that this loop ends: counterexample to Succ(n.to_nat()) - (i + 1).to_nat() < Succ(n.to_nat()) - i.to_nat() ["),
    ("fn f(n: u64) → u64 { let mut i = 0; while i != n { i := i + 2; } i }", "nothing shows that this loop ends"),
    ("fn f(n: u64, g: u64 → u64) → u64 { let mut i = 0; while i < n { i := g(i); } i }", "g(i).to_nat()"),
    ("fn f(b: Bool) → u64 { let mut t = 0; for i in b { t := t + 1; } t }", "`for` can't go over `Bool`. It takes a number, a list, or a type with an instance of `Operator::Count`"),
    ("fn f(a, b: u32) → u32 decreases b { if b == 0 { a } else { f(b, a - b) } }", "counterexample to (a - b).to_nat() < b.to_nat() ["),
    // What isn't so about words, though it is about numbers.
    ("theorem t(x, y: u8): (x + y).to_nat() == x.to_nat() + y.to_nat() { by omega }", "omega: counterexample to (x + y).to_nat() == x.to_nat() + y.to_nat() ["),
    ("theorem t(x: u64): x < x + 1 { by omega }", "omega: counterexample to x.to_nat() < (x + 1).to_nat() ["),
    ("theorem t(x, y: u8, h: y <= x): x < x - y { by omega }", "omega: counterexample to"),
];

#[test]
fn a_refusal_says_what_is_missing() { wrong_refusals("refused", "import std::word; import std::data::vec::array;\n", REFUSED) }
