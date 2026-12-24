---
title: Nothing asks for the `()` of a function, or refuses that of a theorem
status: open
labels: [syntax,style]
area: language
created: 2026-12-24
updated: 2026-12-24
---

A function that is called has its `()`, also with nothing in it, and a theorem without arguments has none (Minus: "Proofs are effectively non-data/non-computed").
The [style guide](../docs/style-guide.md) says so, and the checker takes both for both:

```heather
fn seven() → ℕ { 7 }
theorem zero: 0 = 0 { Refl() }

theorem a: seven = 7 { Refl() }      // should be `seven()`
theorem b: 0 = 0 { zero() }          // should be `zero`
```

The same goes for what stands after a dot, `xs.len` and `hf.neg()`. Only `h.symm()` on an equation is refused, with the reason.

`lib/` has both spellings in many places, so an error has to wait until they are changed, by a script that knows which names are theorems. `Refl()` stays as it is, since it is a
constructor and not a theorem.

## Done when

`heather check` refuses the wrong one of the two and says which is right, and `lib/` has one spelling.
