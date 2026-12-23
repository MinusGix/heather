---
title: "+ written before the first decreases doesn't compute to + written after it"
status: open
labels: [k1, elaborator]
area: tactics
milestone: [none]
created: 2026-12-22
updated: 2026-12-22
---

This happens only in a file that doesn't import `std::core`:

```text
inductive List<A> { Nil, Cons(head: A, tail: List<A>) }
fn ends(start: Nat, lens: List<Nat>) -> Nat {
    match lens generalizing (start) { Nil => start, Cons(n, t) with (ih) => ih(start + n) }
}
fn stride(n, x: Nat) -> Nat decreases n { match n { Zero => x, Succ(k) => stride(k, x) + 5 } }
theorem one(x: Nat): x + 5 == ends(x, Cons(5, Nil)) = Refl();
```

`Refl()` is refused. With `stride` above `ends` it is accepted. The first
`decreases` appears to install the operations that `omega` uses, and `+` means
those from there on. `by omega` proves the theorem in either order.

If such a `Refl()` is one of several in a proof, the message can name an
earlier one that is fine. The kernel rejects the whole declaration, and the
second pass that looks for the reason (`Module::explain`) compares more
strictly and stops at the first `Refl()` it can't compute.

Seen while updating `crates/k1-corpus/wave10/entry.hthr` for
[[k1-calc-step-tactics]].
