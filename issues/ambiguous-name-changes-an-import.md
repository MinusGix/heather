---
title: An import whose proof narrows the universe of a class parameter gives an internal error
status: closed
labels: [modules,diagnostics,bug]
area: language
created: 2026-12-24
updated: 2026-12-24
---

**What it was** (found later the same day): the name that two imports share has nothing to do with it. Every error in a file that imports such a theorem was replaced by the internal error, and some correct files
were refused too, such as one with a `generate`. Two small files are enough:

```heather
class One<A> { one: A }
axiom small(T: Sort, x: T): x == x;
theorem narrow<M: One>(x: M): x == x = small(M, x);
```

```heather
import base;
fn wrong → Nat { nonsense }
```

The parameter `M` could be in any universe, but the proof only fits the smallest, so the theorem is about that one. When a module can't be checked with only the imports it reads, all of them are elaborated again, and a theorem
is then only stated. For `<M>`, `state` in `crates/k1-modules/src/lib.rs` writes down which universe the proof had chosen. It didn't know about `<M: One>`, where the universe stayed open and the comparison with
the stored theorem failed.

**Now** such a theorem keeps its proof when it is elaborated again, like every other theorem with a class parameter already did. To state them all without a proof, with the universes that are known, doesn't work: `Semiring::mul_fold` in
`std::algebra::finite_fold` then came out with a smaller universe for its other parameter `I`. Why is not known.

The test is `a_proof_that_narrows_a_bound_hides_no_error` in `crates/k1-modules/tests/project.rs`. Of the 446 modules in `lib/std` none had such a theorem: an importer with a mistake gets its own error for each.

## As it was filed

Two modules that a file imports both have a function `at`. Using it should say "`at` is ambiguous", and in small files it does. In this one it is an
internal error, without a place in the source:

```
app.hthr: error: cannot build module: ("import changed during replay", Symbol { module: "base", name: "monoid" })
```

`app.hthr` doesn't mention `monoid`. After renaming `at` to `letters` in both files, everything checks. `base.hthr` alone checks too. Seen on 2026-12-24 (c989ad728).

`app.hthr`:

```heather
import std::core;
import self::base;
fn build<M: CommMonoid>(xs: List<M>, x: M, e: at(xs, 0) = x) → Reads<M>(xs, x) { Reads::mk(letter(0), e) }
```

`base.hthr`:

```heather
import std::core;
import std::data::list::core;

class CommMonoid<A> {
    one: A,
    mul: A → A → A,
}

instance CommMonoid<Nat> {
    one := 0,
    mul := add,
}

inductive Word { unit, letter(i: Nat) }

fn value<M: CommMonoid>(env: Nat → M, w: Word) → M {
    match w {
        unit => M.one,
        letter(i) => env(i),
    }
}

fn only(i, j: Nat) → Nat { if i == j { 1 } else { 0 } }
fn count(i: Nat, w: Word) → Nat { value(only(i), w) }

struct Equation { left: Word, right: Word }

fn holds<M: CommMonoid>(env: Nat → M, e: Equation) → Sort { value(env, e.left) = value(env, e.right) }

fn Balanced(e: Equation) → Sort { ∀ i: Nat, count(i, e.left) = count(i, e.right) }

axiom sure(e: Equation): Balanced(e);
inductive Answer(e: Equation) {
    always(proof: Balanced(e)),
    fails(letter: Nat, proof: ¬holds(only(letter), e))
}

fn solve(e: Equation) → Answer(e) { always(sure(e)) }

fn Answer::yes({ e: Equation }, a: Answer(e)) → Bool { match a { always(_) => true, fails(_, _) => false } }

axiom by_solving<M: CommMonoid>(env: Nat → M, e: Equation, h: solve(e).yes() = true): holds(env, e);

fn at<M: CommMonoid>(xs: List<M>, i: Nat) → M {
    match xs generalizing (i) {
        Nil => M.one,
        Cons(x, rest) with (ih) => match i { Zero => x, Succ(j) => ih(j) },
    }
}

class Reads<M: CommMonoid>(xs: List<M>, x: M) { word: Word, means: value(at(xs), word) = x }

theorem monoid<M: CommMonoid>(xs: List<M>, implicit x, y: M, inst a: Reads<M>(xs, x), inst b: Reads<M>(xs, y),
    h: solve(Equation::mk(a.word, b.word)).yes() = true): x = y {
    calc { x = value(at(xs), a.word) := flip(a.means), = value(at(xs), b.word) := by_solving(at(xs), Equation::mk(a.word, b.word), h), = y := b.means, }
}
```

The other `at` is in `std::data::list::words`, which `std::core` brings along.

What makes the difference:

| Change | Then |
|---|---|
| `at` has another name in both files | everything checks |
| `monoid` has the same statement and another proof (`any(x, y)`, from an axiom `any`), or is an axiom | "`at` is ambiguous", as it should be |
| one `inst` parameter less, or no `h`, with a proof that fits | the same |
| the theorem has another name | still the internal error |

The message comes from `compare` in `crates/k1-modules/src/lib.rs`, which tests that an imported declaration is still the one that was checked. The guess was that two things need to come
together, the name that is ambiguous and the proof of a theorem that the file doesn't use. That was wrong: renaming `at` only took away the error that made everything load again.

## Done when

- The example says that `at` is ambiguous, at the use in `app.hthr`.
- It is clear why the import came out different, and a test has the case. A theorem must be the same for everyone who imports it.
