---
title: Five small things that the sketch of `Index(xs)` had to write around
status: open
labels: [ergonomics,elaborator,omega]
area: language
created: 2026-12-25
updated: 2026-12-25
---

Met in `examples/index-sketch` ([design](../docs/library/index-design.md)). Each is small, and each will come back.

| Written | What happens | What one writes |
|---|---|---|
| `len([x, ..xs ++ ys]) = len(xs) + len(ys) + 1 { by omega }` | refused. `omega` opens the outer `len`, and what is left, `match xs ++ ys { … }`, isn't `len(xs ++ ys)` for it any more. With `[x, ..xs]` it works | `rw(len_cons); by omega` |
| `theorem t: ∥∀ k: ℕ, k = k∥ { λ k => Refl() }` | "expected function". `Refl()` for `∥1 = 1∥` and `⟨p, q⟩` for `∥P ∧ Q∥` are refused as well, since the elaborator looks for a proof of `∥P∥` and not of `P`. `h: ∀ k: ℕ, k = k` is refused too: it takes `h` for `h(_)` | a theorem or a `have` that states the claim, with the claim as one name |
| `there: C.within(xs, i)` in scope, where the class says that this is `i < len(xs)` | `omega` doesn't see it | `have here: i < len(xs) := there;` |
| `register omega a, b;` | "expected ;, found `,`" | two lines |
| `i.follow()` where the place may be gone | "`i.follow` needs `Follows::then<Nat, from, from, List::remove(from, k)>.way.kept(i.at)`" | nothing. It should say `¬(i.at = k.at)`, as a step or two of computing would show |

## Done when

The first column works, or the message says what to write.
