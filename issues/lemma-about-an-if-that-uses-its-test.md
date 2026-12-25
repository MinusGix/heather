---
title: A lemma about an if doesn't fit one whose branch uses the test
status: open
labels: [elaborator,proofs,bug]
area: language
milestone: [lang-proof-modularity]
created: 2026-12-24
updated: 2026-12-24
---

A proof about a function with an `if` can go through a lemma, which says what to prove for each branch:

```heather
import std::core; import std::num; import std::num::facts; import std::data::list::list;

theorem either_case<T>(P: Sort, inst test: Decide<P>, good: T → Sort, { call, p, q: T },
    same: call = if P { p } else { q }, yes: P → good(p), no: ¬P → good(q)): good(call) {
    match test.dec {
        Inl(h) => { rw(same); rw((Condition::taken(h): (if P { p } else { q }) = p)); yes(h) },
        Inr(h) => { rw(same); rw((Condition::skipped(h): (if P { p } else { q }) = q)); no(h) },
    }
}

fn plain(n: ℕ) → ℕ { if n < 3 { n } else { 3 } }
theorem a(n: ℕ): plain(n) <= 3 { either_case(n < 3, λ r => r <= 3, Refl(), λ yes => by omega, λ no => by omega) }     // checks

fn at(xs: List<ℕ>, n: ℕ) → ℕ { if n < len(xs) { xs[n] } else { 3 } }
theorem b(xs: List<ℕ>, n: ℕ): 0 <= at(xs, n) {
    either_case(n < len(xs), λ r => 0 <= r, Refl(), λ yes => by omega, λ no => by omega)
}
```

    error: K1 rejected declaration

`xs[n]` uses the test, so this `if` is `Condition::choose(d, λ h => xs[n], 3)`, and the lemma speaks of `Bool::select(d.bit, p, q)`. The elaborator still solves
`{ p }` or `{ q }`, with a function in place of a number. With holes in the two proofs one sees it:

    goal: 0 <= (|h: leb(Succ(n), len(xs)) == true| xs[n])

There are two things to do:

1. **A bug.** The hole for `q: ℕ` must not be filled with a function. "K1 rejected declaration" means that the elaborator made a wrong term.
2. **No lemma covers both.** An `if` has two meanings, and which one it is can't be seen. `Condition::taken(h)` and `Condition::skipped(h)`, which every proof
   about an `if` uses, have the same gap:

   ```heather
   theorem c(xs: List<ℕ>, n: ℕ, h: n < len(xs)): at(xs, n) = xs[n] { Condition::taken(h) }
   ```

       expected: at(xs, n) == xs[n]
          found: (if Squash(n < len(xs)) { ?8 } else { ?9 }) == ?8

   `by ground(at)` doesn't prove `c` either. `Condition::choose_is` and `choose_no` in `lib/std/core/loop.hthr` are about the other form, but take the test, both
   branches and a proof as arguments.

`Condition::if_rule` in `lib/std/core/loop.hthr` covers the form with a proof, when the test is a proposition. For `if h: b { … }` with a `Bool` it doesn't: there the kernel says
"type mismatch" for the whole theorem. `Store::set` in `lib/std/memory/store/growing.hthr` tests `self.has_room(k) = true` for this reason. In the theorem about it,
`if room: s.has_room(k) = true { … }` doesn't work either. The goal of the first branch has a proof of its own in it, and not `room`:

    expected: …Store::put(s, k, v, Condition::yes(Compare::eq_test, @2))…
       found: …Store::put(s, k, v, room)…

If every `if` were `Condition::choose`, with a branch that ignores its proof where it doesn't need it, one lemma would do. Or `Condition::taken` and
`either_case` take `yes: (h: P) → …` and the elaborator turns the plain form into it.

So a program that reads `xs[i]` under a test can't use the rules in `lib/std/cost/run.hthr`. `growing_vector.hthr` writes with `replace(buffer, size, x)`, which needs no
proof, and `binary_search.hthr` ends with `match size` instead of a test.

[[definition-branch-equations]] is about naming a branch without writing it out, and [[if-evidence-proof-by-cases]] about a test in a goal.

**A round of a `while` has the same gap**, since `xs[i]` uses the test. Until this is mended, take the step in the goal, with `if h: _`:

```heather
rw(find_line::loop_eq(class, next, start, xs, n, from, fits, row, i));
if h: _ { Refl() } else { false_elim(h(more)) }                                  // checks
```

where `(find_line::loop_eq(…)).trans(Condition::taken(more))` is refused, with an expected and a found type that print the same. `one_round` and `no_round` in [parts.hthr](../bench/search/parts.hthr) are such lemmas.
