---
title: Rewriting the type of a local invalidates a proof in bars
status: closed
labels: [tactics,rw,proofs]
area: tactics
created: 2026-12-30
updated: 2026-12-30
---

A rewrite can change the type of a local that another proof uses. The proof's
statement need not contain the term being changed.

```heather
theorem again(f: Nat → Nat, x: Nat, h: f(x) == x): x == x { Refl() }

theorem under(f: Nat → Nat, g: (n: Nat) → ∥n == n∥ → Nat, x, y: Nat, same: f(x) == y):
    ∀ h: f(x) == x, g(x, again(f, x, h)) == g(x, Refl(x)) {
    rw(same);
    λ _ => Refl()
}
```

Master `99090f71e` reports “K1 rejected declaration”. The variable `h` has
type `y == x` after the rewrite. Calling `again(f, x, h)` still requires a
proof of `f(x) == x`. This is a case of [[rw-changes-a-proof-in-bars]]
where the dependency is in the type of an assumption.

In `Calls::date_invalid` in `examples/javascript/date_laws.hthr` the proof
is the default argument to `JSString::ascii`. It uses an assumption from the
earlier test in a short-circuit Boolean expression. On the same compiler,
only one order of rewriting the three failed tests works. A following rule can
also fail to see a call whose only reference to the local is in a proof.

Done when the example, a rewrite in a hypothesis, and the following rule
all check and replay. Every order of rewriting the three `Date` tests should work.

## Log

- 2026-12-30: The rewrite now remembers which binders change, including those whose types
  use an earlier changed local. It transports a function over those binders
  along the equation, then applies it to the new locals. A later rewrite can
  use its own proof in bars to match the same call under a binder. The kernels
  and their rules for proof equality are unchanged.

  The regression test `rewrite_carries_proofs_that_use_a_changed_binder`
  checks the goal, a hypothesis with two binders and a second named rule.
  It replays the declarations in the reference kernel. All 54 tactic tests
  passed. `Calls::date_invalid` and all six orders of its three rewrites
  also checked. The original proof still works with the shorter translation
  of the hint literals.
