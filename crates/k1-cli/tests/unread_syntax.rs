//! Legacy syntax forms removed by Q420 are rejected directly by the parser;
//! contextual restrictions (such as `self` position and `mutual` qualifiers)
//! remain enforced by `crates/syntax-v2/src/readers.rs`.
mod programs;
use programs::{check, wrong_refusals};

/// Contextual refusals and elaboration errors (parsed cleanly, rejected with a targeted diagnostic).
const REFUSED: &[(&str, &str)] = &[
    ("section<A: Nosuch> { fn f(n: Nat) → Nat { n } }", ":2:9: error: expected a parameter that something in the section mentions, found `A`\n"),
    ("namespace N<A, B>(a: A) { fn f(n: Nat) → Nat { n } }", "expected a parameter that something in the section mentions, found `B`\n"),
    ("section(a: Nosuch) { }", "expected a parameter that something in the section mentions, found `a`\n"),
    ("rule theorem t: 3 = 3 { Refl() }", "a `rule theorem` needs `import native::optimize::rules;`"),
    ("struct P { a: Nat } fn P::get(k: Nat, self b: P) → Nat { b.a }", "`self b` has to be the first parameter, since `x.f(y)` passes `x` first\n"),
    ("mutual { inductive A::T { C(b: Nat) } inductive A::U { D(b: Nat) } }", "Put the block in `namespace A { … }` and write `T`\n"),
    // Tables that nothing reads.
    ("theorem f: 3 = 3 { Refl() } register simp f;", "`register simp` is not supported: nothing reads it. There are `rw`, `positivity`, `omega`, `grind`, `native`, `resource_primitive` and `tactic`\n"),
    ("theorem f: 3 = 3 { Refl() } register nosuch f;", "`register nosuch` is not supported: nothing reads it"),
    ("theorem f(n: Nat, h: n = 3): n = n { Refl() } register grind f;", "`grind` can't use `f`. It takes an equation whose left side is a call of a definition\n"),
    // Patterns.
    ("fn f(n: Nat) → Nat { match h: n as λ x => Nat { _ => 3 } }", "`match h: …` can't have a type after `as`. Leave out `as`, or `h: `\n"),
    // Fields by name.
    ("inductive T { C(a, b: Nat) } fn f(t: T) → Nat { match t { C(a := x, z := y) => x } }", ":2:69: error: `C` has no field `z`. It has `a`, `b`\n"),
    ("inductive T { C(a, b: Nat) } fn f(t: T) → Nat { match t { C(x, a := y) => x } }", "`a` has a pattern already\n"),
    ("inductive T { C(a, b, c: Nat) } fn f(t: T) → Nat { match t { C(b := x) => x } }", ":2:62: error: this pattern leaves out `a`, `c`. Write `..` at its end for all other fields\n"),
    ("inductive T { C(a, b: Nat) } fn f(t: T) → Nat { match t { C(b := x, y) => x } }", "a pattern without a name can't follow one with a name\n"),
    ("inductive T { C(a, b: Nat) } fn f(t: T) → Nat { match t { C(.., y) => y } }", "`..` stands for all fields that are left, so it comes last\n"),
    ("inductive T { C(a, b: Nat) } fn f(t: T) → Nat { match t { C(x, y, z, ..) => x } }", "`C` has no field left for this pattern\n"),
    ("struct P { a: Nat, b: Nat } fn f(p: P) → Nat { let { a, z } := p; a }", ":2:57: error: this structure has no field `z`. It has `a`, `b`\n"),
    ("struct P { a: Nat, b: Nat } fn f(p: P) → Nat { let { b } := p; b }", ":2:52: error: this pattern leaves out `a`. Write `..` at its end for all other fields\n"),
    ("struct P { a: Nat, b: Nat } theorem t(p: P): 3 = 3 { let { z, .. } := p; Refl() }", "this structure has no field `z`. It has `a`, `b`\n"),
    ("struct P { a: Nat, b: Nat } fn f(p: P) → Nat { match p { P { a, a := x, .. } => x } }", "`a` has a pattern already\n"),
    ("struct P { a: Nat, b: Nat } fn f(p: P) → Nat { match p { P { a: x, .. } => x } }", "expected `:=`, a comma or `}` after the name of a field, found `:`\n"),
    // Constructors of another type.
    ("struct P { a: Nat, b: Nat } fn f(p: P) → Nat { match p { P(x, y) => x } }", ":2:58: error: `P` isn't a constructor of `P`. It has `P::mk`\n"),
    ("inductive T { C(a: Nat), D } fn f(t: T) → Nat { match t { E(x) => x, D => 0 } }", "`E` isn't a constructor of `T`. It has `C`, `D`\n"),
    ("fn f(n: Nat) → Nat { match n { 0 => 0, Succ(n := k) => k } }", "the fields of `Succ` have no names. Write their patterns in order\n"),
];

/// Legacy forms removed from `syntax-v2` (Q420) must all fail to parse.
const REMOVED_LEGACY: &[&str] = &[
    "partial fn f(n: Nat) → Nat { n }",
    "partial(Nat) fn f(n: Nat) → Nat { n }",
    "owned fn f(n: Nat) → Nat { n }",
    "runtime fn f(n: Nat) → Nat { n }",
    "runtime(Nat) fn f(n: Nat) → Nat { n }",
    "pkg fn f(n: Nat) → Nat { n }",
    "pub fn f(n: Nat) → Nat { n }",
    "register def f: Nat = 3;",
    "evidence theorem t: 3 = 3 { Refl() }",
    "csimp theorem t: 3 = 3 { Refl() }",
    "meta fn f(n: Nat) → Nat { n }",
    "regex def f: Nat = 3;",
    "native_regex def f: Nat = 3;",
    "native_matcher def f: Nat = 3;",
    "laid struct P { a: Nat }",
    "nosuch(8) struct P { a: Nat }",
    "codata S { C(head: Nat, tail: S) }",
    "datarepr X for A { R := 3, abs := 4, mk m := 5 }",
    "designation + at B := or;",
    "def x = 3;",
    "fn f(n: Nat) → Nat depth 3 { n }",
    "theorem t: 3 = 3 unfolding nosuch { Refl() }",
    "inductive T(A: Sort) varies A { C(a: A) }",
    "class St<C, out H> { get: C → H }",
    "class M<A> { fn op(x: A) → A }",
    "struct S { spec a: Nat }",
    "fn f(move a: Nat) → Nat { a }",
    "theorem t: 3 = 3 { suffices h: 4 = 5 by zero(&mut x); Refl() }",
    "theorem t(n: Nat): 3 = 3 { cases n as x, y; Refl() }",
    "theorem t(n: Nat): 3 = 3 { invert n as x, y; Refl() }",
    "fn f(n: Nat) → Nat { require h: n = 3; n }",
    "fn f(n: Nat) → Nat { var i := 0; while i.lt_bool(n) invariant nosuch decreases n - i { i = i + 1; } i }",
    "fn f(a: Nat) → Nat { let code x := a; x }",
    "fn g(x: Nat) → Nat { twice(Succ(·), x) }",
    "fn f(n: Nat) → Nat { n decreasing nosuch }",
    "fn f(n: Nat) → Nat { within n { n } }",
    "fn f(n: Nat) → Nat { within n for x: Nat { n } }",
    "fn f(xs: List<Nat>) → List<Nat> { xs[1..] }",
    "theorem t: 3 = 3 ∨ 3 = 4 { ⟨Refl() |⟩ }",
    "fn f(p, q: P) → P { p with { a = 3, .. := q } }",
    "fn f(a: Nat) → Nat { code { a } }",
    "fn f(a: Nat) → Nat { match code a { 0 => 1, Succ(n) => n } }",
    "fn f(a: Nat) → Nat { $a }",
    "fn f(a: Nat) → Nat { Succ(copy a) }",
    "fn f(a: Nat) → &{a} Nat { a }",
    "theorem t: 3 = 3 { all_goals { Refl() } }",
    "import std::data::list::list as L;",
    "import std::core for tactics;",
];

#[test]
fn syntax_that_nobody_reads_is_refused() {
    wrong_refusals("unread-syntax", "import std::core; import std::data::list::list;\n", REFUSED);
}

#[test]
fn removed_legacy_syntax_fails_to_parse() {
    for src in REMOVED_LEGACY {
        assert!(heather_syntax_v2::parse_decl(src).is_err(), "expected parse error for removed legacy syntax: {src}");
    }
}

#[test]
fn fields_are_matched_by_name() {
    let (ok, text) = check("fields-by-name", &[include_str!("fields_by_name.hthr").to_owned()]).remove(0);
    assert!(ok, "{text}");
}
