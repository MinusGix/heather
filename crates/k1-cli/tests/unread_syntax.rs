//! Syntax that nothing after the parser reads is refused, so a program can't
//! mean something else than it says. `crates/syntax-v2/src/readers.rs` decides.
mod programs;
use programs::{check, wrong_refusals};

/// Each source, and what its message has to say.
const REFUSED: &[(&str, &str)] = &[
    // Words before a declaration.
    ("partial fn f(n: Nat) → Nat { n }", ":2:1: error: `partial fn` is not supported: every function has to end. Write `fn`, with `decreases` where that isn't clear\n"),
    ("partial(Nat) fn f(n: Nat) → Nat { n }", ":2:1: error: `partial fn` is not supported"),
    ("owned fn f(n: Nat) → Nat { n }", "`owned fn` is not supported: ownership is not checked yet"),
    ("runtime fn f(n: Nat) → Nat { n }", "`runtime fn` is not supported: ownership is not checked yet"),
    ("runtime(Nat) fn f(n: Nat) → Nat { n }", "`runtime fn` is not supported: ownership is not checked yet"),
    ("pkg fn f(n: Nat) → Nat { n }", "`pkg` is not supported. Leave it out, or write `priv` for a name that only this file can use\n"),
    ("pub fn f(n: Nat) → Nat { n }", ":2:1: error: `pub` is not supported. Leave it out: every name is public, unless it has `priv`\n"),
    ("pub priv fn f(n: Nat) → Nat { n }", "`pub` is not supported"),
    ("section<A: Nosuch> { fn f(n: Nat) → Nat { n } }", ":2:9: error: expected a parameter that something in the section mentions, found `A`\n"),
    ("namespace N<A, B>(a: A) { fn f(n: Nat) → Nat { n } }", "expected a parameter that something in the section mentions, found `B`\n"),
    ("section(a: Nosuch) { }", "expected a parameter that something in the section mentions, found `a`\n"),
    ("register def f: Nat = 3;", "`register def` is not supported. Write `def`\n"),
    ("evidence theorem t: 3 = 3 { Refl() }", "`evidence` is not supported before a declaration"),
    ("csimp theorem t: 3 = 3 { Refl() }", "`csimp` is not supported before a declaration"),
    ("rule theorem t: 3 = 3 { Refl() }", "a `rule theorem` needs `import native::optimize::rules;`"),
    ("meta fn f(n: Nat) → Nat { n }", "`meta` is not supported before a declaration"),
    ("regex def f: Nat = 3;", "`regex` is not supported before a declaration"),
    ("native_regex def f: Nat = 3;", "`native_regex` is not supported before a declaration"),
    ("native_matcher def f: Nat = 3;", "`native_matcher` is not supported before a declaration"),
    ("laid struct P { a: Nat }", "`laid` is not supported before a declaration"),
    ("nosuch(8) struct P { a: Nat }", "`nosuch` is not supported before a declaration"),
    // Declarations.
    ("codata S { C(head: Nat, tail: S) }", "`codata` is not supported. Write `coinductive`, which has fields instead of constructors"),
    ("struct A { a: Nat } datarepr X for A { R := 3, abs := 4, mk m := 5 }", "`datarepr` is not supported\n"),
    ("inductive B { T, F } fn or(a, b: B) → B { a } designation + at B := or;", "`designation … at` is not supported. Write an instance of the class that has the operator\n"),
    ("def x = 3;", "`def` needs a type, as in `def x: Nat = 3;`\n"),
    ("fn f(n: Nat) → Nat depth 3 { n }", "`depth` is not supported. Leave it out\n"),
    ("theorem t: 3 = 3 unfolding nosuch { Refl() }", "`unfolding` is not supported. Leave it out\n"),
    ("inductive T(A: Sort) varies A { C(a: A) }", "`varies` is not supported: `A` is the same in every constructor\n"),
    ("class St<C, out H> { get: C → H }", "`out H` is not supported. Write `H`: an instance is found by all of its parameters\n"),
    ("class M<A> { fn op(x: A) → A }", "a field can't be written as a `fn`. Write `op(x: A): B` in a class or structure, and `op := λ x => …` in an instance\n"),
    ("class M<A> { op: A → A } instance M<Nat> { fn op(x: Nat) → Nat { x } }", "a field can't be written as a `fn`"),
    ("struct S { spec a: Nat }", "`spec` is not supported. Write `a` without it\n"),
    ("fn f(move a: Nat) → Nat { a }", "`move` is not supported: ownership is not checked yet. Leave it out\n"),
    ("fn f(a: Nat) → (x: Nat, y: Nat) { (a, a) }", "a function gives back one value. Write its type as `Pair<A, B>`"),
    ("struct P { a: Nat } fn P::get(k: Nat, self b: P) → Nat { b.a }", "`self b` has to be the first parameter, since `x.f(y)` passes `x` first\n"),
    ("fn f(add as +: Nat → Nat → Nat) → Nat { add(1, 2) }", "`as +` has no meaning here. A field of a class can be written as an operator, and so can a function\n"),
    ("mutual { inductive A::T { C(b: Nat) } inductive A::U { D(b: Nat) } }", "Put the block in `namespace A { … }` and write `T`\n"),
    // Tables that nothing reads.
    ("theorem f: 3 = 3 { Refl() } register simp f;", "`register simp` is not supported: nothing reads it. There are `rw`, `positivity`, `omega`, `grind`, `native` and `tactic`\n"),
    ("theorem f: 3 = 3 { Refl() } register nosuch f;", "`register nosuch` is not supported: nothing reads it"),
    ("theorem f(n: Nat, h: n = 3): n = n { Refl() } register grind f;", "`grind` can't use `f`. It takes an equation whose left side is a call of a definition\n"),
    // Statements.
    ("fn zero(n: &mut Nat) { n = 0; } theorem t: 3 = 3 { var x := 3; suffices h: 4 = 5 by zero(&mut x); Refl() }", "`suffices` is not supported. Prove it first, with `have h: P := …;`\n"),
    ("theorem t(n: Nat): 3 = 3 { cases n as x, y; Refl() }", "`cases` is not supported. Write `match x { … }`\n"),
    ("theorem t(n: Nat): 3 = 3 { invert n as x, y; Refl() }", "`invert` is not supported. Write `match x { … }`\n"),
    ("fn f(n: Nat) → Nat { require h: n = 3; n }", "`require` is not supported. Take the proof as a parameter\n"),
    ("fn f(n: Nat) → Nat { var i := 0; while i.lt_bool(n) invariant nosuch decreases n - i { i = i + 1; } i }", "`invariant` is not supported. Leave it out, and use a rule such as `Loop::repeat_rule` in a theorem about the loop\n"),
    ("fn f(a: Nat) → Nat { let code x := a; x }", "`let code` is not supported\n"),
    // Patterns.
    ("struct P { a: Nat, b: Nat } fn f(p: P) → Nat { match p { [a, b, ..rest] => a } }", "a list pattern is not supported. Write `Nil` or `Cons(x, rest)`\n"),
    ("fn f(n: Nat) → Nat { match h: n as λ x => Nat { _ => 3 } }", "`match h: …` can't have a type after `as`. Leave out `as`, or `h: `\n"),
    // Expressions.
    ("fn twice(f: Nat → Nat, x: Nat) → Nat { f(f(x)) } fn g(x: Nat) → Nat { twice(Succ(·), x) }", "`·` is not supported. Write `λ x => …`, or `_` for a value that can be found\n"),
    ("fn f(n: Nat) → Nat { n decreasing nosuch }", "`decreasing nosuch` is not supported. Leave it out: `omega` looks for the proof in scope\n"),
    ("fn f(n: Nat) → Nat { within n { n } }", "`within` is not supported\n"),
    ("fn f(n: Nat) → Nat { within n for x: Nat { n } }", "`within` is not supported\n"),
    ("fn f(xs: List<Nat>) → List<Nat> { xs[1..] }", "a range without an end is not supported. For a part of a list use `take` and `drop`\n"),
    ("theorem t: 3 = 3 ∨ 3 = 4 { ⟨Refl() |⟩ }", "`⟨x |⟩` and `⟨| x⟩` are not supported. Write `Inl(x)` or `Inr(x)`\n"),
    ("struct P { a: Nat, b: Nat } fn f(p, q: P) → P { p with { a = 3, .. := q } }", "`.. := x` is not supported in an update. Write every field that changes\n"),
    ("fn f(a: Nat) → Nat { code { a } }", "`code` is not supported\n"),
    ("fn f(a: Nat) → Nat { match code a { 0 => 1, Succ(n) => n } }", "`code` is not supported\n"),
    ("fn f(a: Nat) → Nat { $a }", "`$` is not supported\n"),
    ("fn f(a: Nat) → Nat { Succ(copy a) }", "`move`, `copy` and `&{…}` are not supported: ownership is not checked yet. Leave them out\n"),
    ("fn f(a: Nat) → &{a} Nat { a }", "`move`, `copy` and `&{…}` are not supported"),
    ("theorem t: 3 = 3 { all_goals { Refl() } }", "`all_goals` is not supported. Prove each goal by its name, as in `?goal := …;`\n"),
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

#[test]
fn syntax_that_nobody_reads_is_refused() {
    wrong_refusals("unread-syntax", "import std::core; import std::data::list::list;\n", REFUSED);
}

#[test]
fn imports_that_nobody_reads_are_refused() {
    wrong_refusals("unread-imports", "", &[
        ("import std::data::list::list as L;", ":1:33: error: `import … as` is not supported. Leave out `as L` and use the names as they are\n"),
        ("import std::core for tactics;", ":1:1: error: `import … for tactics` is not supported. Leave out `for tactics`. The import then brings in all names of the module\n"),
    ]);
}

#[test]
fn fields_are_matched_by_name() {
    let (ok, text) = check("fields-by-name", &[include_str!("fields_by_name.hthr").to_owned()]).remove(0);
    assert!(ok, "{text}");
}
