---
title: Use a declaration before it is written, and files that import each other
status: open
labels: [lost-in-cutover, ask-minus]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

Someone wants the main theorem at the top of a file and its helpers below:

```heather
theorem main_result(n: Nat): n + 0 = n { helper(n) }
theorem helper(n: Nat): n + 0 = n { Refl() }
```

Today: ``error: unknown name `helper` ``. Two files that need each other are refused with `import cycle: a -> b -> a`, so `list` can't mention `nat` lemmas that
mention lists, and such facts go into a third file.

The old checker allowed both. A name that wasn't checked yet was checked first, whatever file it was in, and only a real circle
between declarations was an error, which named the circle. Minus decided on that design on 2026-12-13
([the design](../docs/language/package-order-independence-design.md)), and three of its stages were built.
The plan for packages counts on it (`docs/infrastructure/projects-and-packaging-design.md`).

## For Minus

Is it still wanted? The new checker is simple and fast partly because it reads from top to bottom: threads share a file's
theorems, a stored module is numbered in order, and an edit leaves what is above it alone.
Recommendation: first only inside one file, and only for theorems. Their statements can be read before any proof, as the threads do
already (`crates/k1-modules/src/together.rs`). Circles between files later, if packages need them.

What to test is in `git show legacy-final-2026-12:crates/elab/tests/order_independence.rs`: names used before their
declaration, methods and instances written later, groups of types that aren't side by side, and the messages for circles.
