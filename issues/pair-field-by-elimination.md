---
title: Pair fields with types defined by elimination lose their universe
status: closed
labels: [elaboration,perf]
area: language
milestone: [none]
created: 2027-01-01
updated: 2027-01-01
---

## 🔴 ALSO FAILING ON MASTER

In a clean checkout of `master` at `1ab363b1e600165c73351bb27f336e1a42542938` two of three cases failed with `expected type`. The same cases failed on the Wave A branch before and after passing the field types to `Pair::mk`.

```hthr
import std::core::pair;
fn second(n: Nat, eq: n == 0, x: J(λ (m: Nat, p: n == m) => Type, Nat, eq)) → Nat {
    let pair := (x, 7);
    pair.snd
}
theorem second_ok: second(0, Refl(), 5) == 7 { Refl() }
```

Check with `scripts/capped target/release/heather check --root lib`. The tuple fails, as does writing `Pair::mk(x, 7)`. The control `(3, 7)` checks. Two more files failed on both versions (2 of 2), with `Empty` and with `SEmpty` and its corresponding eliminator.

```hthr
import std::core::pair;
fn field(p: Empty, x: ElimEmpty(λ (_: Empty) => Type, p)) → Nat {
    let pair := (x, 7);
    pair.snd
}
```

## Done when

Both ways of writing the pair accept these field types. Replay the proofs with the small kernel and check that a field of an unrelated type still fails.

## Check

The elaborator now finds the type of `J` from the motive, the right endpoint and the proof. For elimination from either empty type it applies the motive to the argument. The test `a_pair_can_hold_a_value_whose_type_depends_on_a_path` exercises all six combinations. Both kernels replayed all 907 entries in a file containing those examples and the equality path tests. With `eq: n == 0` still a variable, returning `pair.fst` at `Nat` gave a type mismatch as expected.
