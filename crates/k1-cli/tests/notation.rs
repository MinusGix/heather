//! Mathematics written as in a book, and what is said where it has no meaning.
mod programs;
use programs::{check, wrong_refusals};

#[test]
fn mathematics_is_written_as_in_a_book() {
    let (ok, text) = check("notation", &[include_str!("notation.hthr").to_owned()]).remove(0);
    assert!(ok, "{text}");
}

const IMPORTS: &str = "import std::algebra::bound; import std::num::rat; import std::data::bitvec::ring; import std::word; import std::tactic::arith::ring;\n";

/// Each source, and what its message has to say.
const REFUSED: &[(&str, &str)] = &[
    // Numbers, powers, sums and bounds take their type from what is around them.
    ("theorem t<K: OrderedField>: 0 < 2 { by linarith }",
        ":2:29: error: nothing here says whether these numbers are in `K` or in `Nat`. Write `(0: K)` or `(0: Nat)`\n"),
    ("theorem t<K: OrderedField>(n: Nat): 1 <= 2 ^ n { by linarith }",
        ":2:37: error: nothing here says whether these numbers are in `K` or in `Nat`. Write `(1: K)` or `(1: Nat)`\n"),
    ("theorem t<K: Order>(x: K): x < 2 { by linarith }",
        ":2:32: error: `K` has no number 2: that takes an instance of `Semiring`\n"),
    ("theorem t(x: BitVec(8)): x + 300 ≈ x { by ring }",
        ":2:30: error: 300 is too large for `BitVec(8)`: the largest is 255\n"),
    ("theorem t(n: Nat, x: BitVec(n)): 2 * x ≈ x + x { by ring }",
        "whether 2 fits in `BitVec(n)` depends on the size, which isn't known here. Say how to make it, as in `BitVec::of_nat(2)`\n"),
    ("theorem t<K: Order>(x: K): x ^ 2 ≈ x { by ring }",
        ":2:28: error: `^` needs a type with an instance of `Semiring`, and `K` has none here\n"),
    ("theorem t<K: CommRing>(x, y: K): x ^ y ≈ x { by ring }",
        "expected: Nat\n   found: K\n"),
    ("theorem t<K: OrderedRing>(x: K, h: 2 * |x| <= 2): |x| <= 1 { by linarith }",
        ":2:40: error: `|x|` alone has no meaning here. `|x| <= e` says that `-e <= x` and `x <= e`\n"),
    ("theorem t<K: Order>(x, e: K): |x| <= e { by linarith }",
        "`|x| <= e` needs a type with an instance of `OrderedRing`, and `K` has none here\n"),
    // A sum of the program's own, whose terms are there for every number.
    ("struct Bits { bit: ℕ }\nfn Bits::sum as ∑(n: ℕ, f: ℕ → Bits) → Bits { f(n) }\nfn t(xs: List<Bits>) → Bits { ∑ i < xs.len(), xs[i] }",
        "error: `∑` needs a term for every number `i`, and this one is only there for `i < xs.len()`. Write `if i < xs.len() { … } else { 0 }`\n"),
    ("struct Bits { bit: ℕ }\nfn Bits::prod as ∏(n: ℕ, f: ℕ → Bits) → Bits { f(n) }\nfn t(xs: List<Bits>) → Bits { ∏ i < xs.len(), xs[i] }",
        "Write `if i < xs.len() { … } else { 1 }`\n"),
    ("fn t<K: Semiring>(xs: List<K>) → K { ∑ i <= xs.len(), xs[i] }",
        ":2:58: error: nothing here shows that this position is in range: counterexample to i < xs.len() [xs.len() = 0, i = 0]\n"),
    ("theorem t<K: Order>(n: Nat, f: Nat → K): ∑ i < n, f(i) ≈ f(0) { by ring }",
        "`∑` needs a type with an instance of `AddCommMonoid`, and `K` has none here\n"),
    ("theorem t(x: Rat): x ⊕ 3 = x { Refl() }",
        "`⊕` has no meaning on `Rat`. Give it one with an instance of `Operator::Bits`"),
    // `d ∣ n`, and `λ => e`.
    ("theorem t(d, n: ℕ, h: d | n): 0 = 0 { Refl() }",
        ":2:23: error: `|` joins bits, and `Nat` has none. For \"divides\" write `∣` (U+2223)\n"),
    ("theorem t(x, y: Rat, h: x ∣ y): 0 = 0 { Refl() }",
        ":2:25: error: `∣` has no meaning on `Rat`. Give it one with an instance of `Divisibility` from `std::num::nat`\n"),
    ("theorem t(d, n: ℕ, h: d ∣ n): n ∣ d { ?goal }",
        "goal: n ∣ d\n"),
    ("theorem t(d, n: ℕ, h: d ∣ n): n ∣ d { h }",
        "expected: n ∣ d\n   found: d ∣ n\n"),
    ("fn f() → ℕ → ℕ { λ => 5 }",
        ":2:18: error: `λ =>` makes a function of `Unit`, and this one takes a `Nat`. If the argument isn't used, write `λ _ =>`\n"),
    // A symbol belongs to one function, of the right shape.
    ("fn add as +(a, b: Bool) → Bool { a }",
        ":2:11: error: a function can't be written as `+`. A class can declare operators such as `+`, and a function `^`, `∑`, `∏`, `++`, `ᵀ`, `|_| <=`, `∈`, `∪`, `∩`, `∖`, `⊆`, `↑`, or `*` for two types\n"),
    ("fn power as ^(a: Bool) → Bool { a }",
        ":2:13: error: `^` takes two values, and this function takes 1\n"),
    ("fn twice as ^<K: CommRing>(x: K, n: Nat) → K { x } theorem t<K: CommRing>(x: K): x ^ 2 ≈ x { by ring }",
        "`^` has two meanings for `K`, `Semiring::pow` and `twice`\n"),
    ("class Two<A> { more as 2: A }",
        ":2:24: error: this field takes a different number of values than the operator\n"),
    // Patterns.
    ("fn f(n: Nat) → Nat { match n { 0 => 0, 1 + m => m } }",
        ":2:42: error: expected =>, or a name before `+` and a number after it, as in `m + 1`, found `+`\n"),
    ("fn f(n: Nat) → Nat { match n { 0 => 0, m + 65 => m } }",
        "expected a number from 1 to 64, found `65`\n"),
];

#[test]
fn what_has_no_meaning_is_refused() { wrong_refusals("no-meaning", IMPORTS, REFUSED) }

#[test]
fn power_on_nat_leaves_no_open_universe() {
    let a = "\
        import std::algebra::ring;\n\
        import std::num::nat;\n\
        fn double(k: Nat) → Nat { 2 ^ k }\n\
        theorem even(k: Nat): 2 ^ k = 2 ^ k { Refl() }\n";
    let b = "\
        import self::a;\n\
        theorem wrong: 0 = 1 { ?g }\n";
    let (ok, text) = check("power-nat-double", &[a.to_owned()]).remove(0);
    assert!(ok, "{text}");
    let dir = std::env::temp_dir().join(format!("heather-power-nat-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("a.hthr"), a).unwrap();
    std::fs::write(dir.join("b.hthr"), b).unwrap();
    let root = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_heather"))
        .args(["check", "--root"]).arg(&dir)
        .arg("--cache").arg(format!("{root}/target/k1-cache"))
        .env("HEATHER_LIB_DIR", format!("{root}/lib"))
        .arg(dir.join("b.hthr")).output().unwrap();
    std::fs::remove_dir_all(&dir).unwrap();
    let text = String::from_utf8([out.stdout, out.stderr].concat()).unwrap();
    assert!(!out.status.success() && text.contains("goal: 0 == 1") && !text.contains("unsolved universe"), "{text}");
}

