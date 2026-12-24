---
title: `by rw(h)` for `h: a ≈ b`
status: open
labels: [tactics,rw,setoids]
area: tactics
milestone: [math-finite]
created: 2026-12-24
updated: 2026-12-24
---

`rw(h)` takes `h: a ≈ b`. `by rw(h)` doesn't:

```heather
import std::algebra::ring;

theorem yes<K: CommRing>(a, b, c: K, h: a ≈ b): a + c ≈ b + c {
    rw(h);
    K.refl(_)
}

theorem no<K: CommRing>(a, b, c: K, h: a ≈ b): a + c ≈ b + c { by rw(h) }
```

> error: rw expected a Id

Two messages come up for the same reason. With a rule that leaves out its arguments, as in `by rw(Matrix::identity_mul)`, it says "tactic needs a fully resolved goal and rules".

Numbers have `by ring`, so there one seldom needs it. For matrices of different sizes there is no `ring`, and a `calc` where each step names its reason is how one wants to write it. `Matrix::zero_of_left_inverse` in [unknowns.hthr](../lib/std/linear/unknowns.hthr) could be:

```heather
calc {
    X ≈ (Matrix::identity<n, K>).mul(X) := by rw(Matrix::identity_mul),
    ≈ (B.mul(A)).mul(X) := by rw(left),
    ≈ B.mul(A.mul(X)) := by rw(Matrix::mul_assoc),
    ≈ B.mul(0) := by rw(gone),
    ≈ 0 := by rw(Matrix::mul_zero),
}
```

Today each of these steps is a block of four lines, `{ rw(left); (Matrix::setoid).refl(_) }`, so the theorem is proved without a `calc`.

**Done when** `by rw(h, …)` proves a goal `a ≈ b` if `rw(h, …);` leaves `c ≈ c` for a `Setoid`, and those five steps check.

## Log

- 2026-12-24: On claude/next, `by rw(h)` works along `≈`, and this is what is left. **Whether it works depends on the rest of the file.**

    ```heather
    import std::linear;

    theorem p(A, B: Matrix<2, 2, Rat>, h: A ≈ B): B * A ≈ B * B { by rw(h) }
    ```

    > error: rw can't change `A` to `B` in `B * A`: no theorem says that this respects `≈`.

    Add any theorem that uses the statement `rw(…);`, even one that is unrelated, and `p` checks:

    ```heather
    theorem z(a, b: ℕ, h: a = b): a = b { rw(h); Refl() }
    ```

    The cause is in [lazy.rs](../crates/k1-modules/src/lazy.rs), `Needs::of`: the table of `register rw` is loaded `if uses(":rw") || uses(":rw_in")`, which are the names of the statements. `by rw(…)` has the name `rw`.
    With `|| uses("rw")`, `p` checks alone. I tried that and didn't commit it. A test needs a file where `by rw` is the only `rw`, which is why none of the many uses in the library showed it.
