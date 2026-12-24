---
title: The elaborator refuses f(k, p) for f(k, q), though all proofs of ∥P∥ are the same
status: closed
labels: [elaborator,ergonomics,proofs]
area: language
milestone: [math-finite]
created: 2026-12-24
updated: 2026-12-24
---

Any two proofs of `∥P∥` are the same, and the kernel knows it. The elaborator compares them, and refuses:

```heather
import std::num;

theorem equation(n: ℕ, f: (k: ℕ) → ∥k < n∥ → ℕ, k: ℕ, p, q: ∥k < n∥): f(k, p) = f(k, q) { Refl() }      // fine
theorem proof(n: ℕ, P: ∥n < 3∥ → Sort, p, q: ∥n < 3∥, h: P(p)): P(q) { h }                             // refused
```

    type mismatch
    expected: P(q)
       found: P(p)

`Refl()` is fine since the kernel compares the two sides there. In the second theorem the elaborator never asks it.

This is the main friction of a matrix that asks for proofs (a trial (`6-no-junk.hthr` of 3142422f9)). Each lemma about an entry makes its own proof of the
same bound, and each of these places needs `K.trans(K.same_of_eq(Refl()), h)` in place of `h`. `ring` too takes `f(k, p)` and `f(k, q)` for two different numbers.

## What I tried

In `compare_heads` of `crates/elab-v2-arena/src/solve.rs`, before the heads are compared: if one side is `MkSquash` or `ElimSquash`, or a variable whose type is `∥_∥`,
the two count as equal. That is 12 lines in a scratch build, not on any branch. All such detours in the trial went away, also those for `ring`.

```rust
let barred = |s: &mut Self, x: Node| -> Result<bool> {
    Ok(match x {
        MkSquash(..) | ElimSquash(..) => true,
        Var(i) if let Some(at) = s.scope.len().checked_sub(i as usize + 1) => {
            let ty = s.scope[at];
            let ty = s.whnf(module, ty, d)?;
            matches!(s.get(ty), Squash(_))
        }
        _ => false,
    })
};
if barred(self, pair.0)? || barred(self, pair.1)? { return Ok(None) }
```

It isn't finished. In a variant of the trial, where a vector is a matrix with one column, the changed elaborator once accepted a term that the kernel then refused ("type mismatch" at the whole
declaration). I didn't find the reason. Perhaps an open hole on one side was skipped, which has to be filled all the same.

## Done when

The second theorem checks, `ring` treats both as one number, and trial 6 checks without `K.same_of_eq(Refl())`.

## Done for proofs in bars (2026-12-24)

All of the above checks, and trial 6 has none of its detours left. How it works (`crates/elab-v2-arena/src/bars.rs`):

- **The comparison.** An argument counts as a proof in bars if the type of the function says so, or if the term itself
  shows it. Two of them are equal without a look inside. The rule holds for every type with at most one value, as in
  the kernel: `∥P∥`, `¬P`, `Unit` and functions into them.
- **Holes.** If one of the two has a hole or an open universe, they are compared as before, to fill it. A mismatch then
  says nothing. This was the reason for the refusal by the kernel in the draft above.
- **Tactics.** Before a tactic runs, each `f(k, …)` in the goal and the context gets the proof that `f(k, …)` was seen
  with first. So `omega`, `ring`, `rw`, `simp` and `positivity` see one term. `ground` does the same for its normal
  forms, and its rules fit whatever the proof is.

Tests: `crates/k1-cli/tests/bars.hthr`. The whole library checks in the time that it took before.

## Lists (2026-12-24)

`at(xs, i, h)` and `put_at` take `∥i < len(xs)∥`, and so do the operations of the classes `Operator::Index` and
`Operator::Store`. So this holds for each container with `xs[i]`: lists, arrays, buffers, vectors and slots. A proof
without bars can still be given everywhere ([[infer-through-squash-hypothesis]]), so callers stay as they are.

**What it cost the library:** 20 of its files changed (70 lines in, 86 out, with a README). A cold check of everything takes as long as it did (99.4 s against
99.2 s and 100.3 s). The changes, by kind:

- Some 35 functions and theorems take their proof in bars, most of them in `lib/std/data/list/words.hthr` and `list.hthr`. A
  theorem about `at(xs, i, h)` with a bare `h` works, but `_` doesn't find `h` in it: in the term that it is compared
  with, any proof can stand.
- `Native::Form::at` and `put_at` do so too, which are how the compiler reads `xs[i]`.
- `at_irrel`, `IndexBound` with its six theorems, and `list_at` and `at_below`, two more names for `at`, are gone.

`examples/loops-sketch/plain_search.hthr` has no `at_any`, and `Found::below` is one line. Goals show `xs[i]`, and `_` for
a proof in bars that has no name.

What still has bare proofs: the body of a loop, as in `Loop::count(m, λ i s h => …)`. A theorem that compares two loops
needs `le_unique` for its `h: i < m`: [[loop-body-takes-its-proof-in-bars]].

## With the matrices of the library (2026-12-24)

`lib/std/linear` uses it throughout: `same_row`, `same_column`, `same_place` and three more helpers are gone, and so are all their uses in the determinant. Four things came up and are repaired, with tests in `bars.hthr`:

- A proof whose universe isn't settled yet, as `squash_map(p, …)` or `⟨row, column⟩`, counted as "undecided", and nobody asked again. If two finished proofs differ, that says nothing about a universe, so they are equal.
- `rw(p = i)` refused `f(p, h)` if `h` was made from a fact about `p`, such as `inside: p + 1 < n`. It looked into the proof for what "would have to change too". Along `≈` it changed nothing, and didn't say so.
- A proof in bars about something else, as `h: ∥0 < n∥` in `f(p, h)`, stays as it is.
- A statement with a `have` in it, `{ have low := …; f(p, low) } = …`, was refused by the kernel after `rw`.
