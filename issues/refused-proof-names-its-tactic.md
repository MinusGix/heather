---
title: "A proof that the kernel refuses doesn't say which tactic made it"
status: open
labels: [tactics,diagnostics]
area: tactics
created: 2026-12-24
updated: 2027-01-01
---

If `ground` makes a wrong proof inside of a larger one, `heather check` says "K1 rejected declaration" and underlines the whole theorem:

```
examples/one.hthr:46:77: error: K1 rejected declaration
    theorem contains_iff({ t, word: Text }): t.contains(word) ↔ t.Has(word) {
                                                                            ^
```

It is a mistake in the tactic and not in the theorem, and nothing says so. One looks for it everywhere else. When the tactic call is the whole proof, at least the right place is underlined.

What would do: when the kernel refuses a declaration, check the proof of each tactic call in it alone, against the goal that it was for. The first one that is refused is the one to name:

```
error: the kernel refuses the proof that `ground` made. That is a mistake in `ground`, not in your theorem
```

It costs nothing for what checks. [[ground-proof-that-the-kernel-refuses]] and [[ground-gives-a-proof-that-the-kernel-refuses]] were two such proofs, and I met four more while teaching `ground` about `∃`.

## A default proof can lose its refusal

Reduced from [a stack frame with eight saves](../examples/c/tactic/frames.hthr).
All three false claims below are rejected. The first says only
`K1 rejected declaration`. The second names `bound` and says
`frame exceeds the address space`. The third also gives the intended
reason. The argument of `amount` is unused.

```heather
import std::num::nat;
import std::text::string;
import std::tactic::say;

theorem bound(n: ℕ,
    ok: OrSay(Nat::le_bool(n + 8, 2^64) = true, "frame exceeds the address space") := by compute,
): n + 8 <= 2^64 { le_of_leb(ok) }

fn amount(x: ℕ) → ℕ { 2^64 }
theorem by_number(v: ℕ): amount(v) + 8 <= 2^64 { by bound(amount(v)) }
theorem literal: amount(0) + 8 <= 2^64 { by bound(amount(0)) }
theorem no_default(v: ℕ): amount(v) + 8 <= 2^64 { bound(amount(v), Refl()) }
```

The frame tactic now proves the natural-number inequality directly
with `by omega`. In this case, the goal is false and the checker is
right to refuse it. Retain the message supplied by the tactic for the
failed default argument.

## Done when

A refused proof by a tactic names the tactic and underlines its call.
