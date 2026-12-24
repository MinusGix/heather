---
title: The elaborator refuses f(k, p) for f(k, q), though all proofs of ∥P∥ are the same
status: open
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

## Log

- 2026-12-24: A finished form of the rule, in a scratch build, and with it the whole of `lib/std/linear` on the new `Matrix` checks, the determinant too. It is in `compare_heads` of `solve.rs`, among the other pairs of equal shape, and concerns only two `MkSquash`:

  - The two propositions are compared as before. Then the proofs may differ.
  - They are still looked at, for at most 2¹⁴ steps, since what is in them can say what a hole is. If they don't fit as a whole, nothing of it is kept.
  - If a universe is still open in one of them, it is settled only here. So then they are compared fully, and while the elaborator is only trying, the answer is "undecided" and not "equal". Without this, `lib/native/optimize/grow.hthr` ran out of steps: nothing had filled the universe, and everything after it was compared by computing. This may also be the reason for the term that the kernel refused in the first attempt.

  Variables of type `∥P∥` and `ElimSquash` aren't needed for matrices, and are left out.
- 2026-12-24: That form is built. Two proofs that are written as `∥…∥` count as the same, so entries of matrices and vectors don't need the detours any more. The example above, with two variables, is still refused.
