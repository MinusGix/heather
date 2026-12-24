//! A program means what it says, or it is refused.
mod programs;
use programs::{check, wrong_refusals};

/// A declaration's own name never means another one that has the same name.
#[test]
fn a_name_in_its_own_definition_is_itself() {
    let library = "import std::core; import std::num; import std::data;\n";
    let itself = "is the function that is being declared here. It can call itself in the arms of a `match` on a parameter, if that is the whole body. \
        Otherwise write after its type what gets smaller, as in `decreases n`";
    // The library has a `half` too, and this computed `half(9) = 3`.
    wrong_refusals("own-name", library, &[
        ("fn half(n: Nat) → Nat { if 1 < n { half(n - 2) } else { 0 } }", &format!(":2:36: error: `half` {itself}. For the one that was there before, write `std::num::nat::half`\n")),
        ("fn sum(n: Nat) → Nat { Succ(match n { Zero => 0, Succ(k) => sum(k) }) }", &format!(":2:61: error: `sum` {itself}\n")),
        ("namespace T { fn half(n: Nat) → Nat { half(n) } }", &format!("`half` {itself}. For the one")),
        ("fn T::half(n: Nat) → Nat { half(n) }", &format!("`half` {itself}. For the one")),
        ("fn step(n: Nat) → Nat { n + 1 } fn T::step(n: Nat) → Nat { step(n) }", &format!(":2:60: error: `step` {itself}\n")),
        ("fn Nat::half(n: Nat) → Nat { if 1 < n { (n - 2).half() } else { 0 } }", &format!("`Nat::half` {itself}\n")),
        ("fn half(n: Nat) → Nat { let mut i = 0; while i < n decreasing n - i { i = half(i) + 1; } i }", &format!("`half` {itself}")),
        ("fn Some(n: Nat) → Option<Nat> { Some(n) }", &format!("`Some` {itself}. For the one that was there before, write `std::core::option::Some`\n")),
        ("fn Option::Some(n: Nat) → Option<Nat> { Option::Some(n) }", &format!("`Option::Some` {itself}\n")),
        ("fn T::half(n: Nat) → Nat { match n { Succ(Succ(k)) => Succ(T::half(k)), _ => 0 } }", "`T::half` is the function that is being declared here. A recursive call is written `half`\n"),
        ("fn T::half(n: Nat) → Nat decreases n { if 1 < n { T::half(n - 2) } else { 0 } }", "A recursive call is written `half`\n"),
        ("fn half(n: Nat, h: half(n) = 0) → Nat { n }", ":2:20: error: `half` is being declared here, so it can't be part of its own type. For the one that was there before, write `std::num::nat::half`\n"),
        ("axiom half(n: Nat): half(n) = n;", "`half` is being declared here, so it can't be part of its own type"),
        ("theorem half_le(n: Nat): n ≤ n { half_le(n) }", "`half_le` is the theorem that is being declared here. It can use itself only in the arms of a `match` on a parameter, if that is the whole proof. For the one"),
        ("theorem omega(n: Nat): n ≤ n { omega() }", "`omega` is the theorem that is being declared here"),
        ("theorem same(n: Nat): n = n + 0 { by rw(same(n)) }", "`same` is the theorem that is being declared here"),
    ]);
    for (ok, text) in check("own-name-control", &[
        "fn half(n: Nat) → Nat decreases n { if 1 < n { half(n - 2) + 1 } else { 0 } } theorem four: half(9) = 4 { Refl() }",
        "fn half(n: Nat) → Nat { match n { Succ(Succ(k)) => half(k), _ => 7 } } theorem seven: half(9) = 7 { Refl() }",
        "fn T::half(n: Nat) → Nat { std::num::nat::half(n) } theorem four: T::half(9) = 4 { Refl() }",
        "fn Some(n: Nat) → Option<Nat> { Option::Some(n) }",
        // A parameter hides the function.
        "fn half(half: Nat → Nat) → Nat { half(3) } theorem three: half(λ n => n) = 3 { Refl() }",
    ].map(|source| format!("{library}{source}\n"))) { assert!(ok, "{text}"); }
}
