---
title: Patterns in `λ`, in a statement's `let`, and `have` without a type
status: open
labels: [language,syntax]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

Found while writing [lib/std/number](../lib/std/number.hthr).

```heather
have f: (∃ j: ℕ, j = 1) → 0 = 0 := λ ⟨j, hj⟩ => Refl();      // expected ;, found `⟨`
theorem t(p: Pair<ℕ, ℕ>): let ⟨a, b⟩ := p; a = a { Refl() }   // expected identifier
have x := h;                                                  // typed `have` requires `: T`
have ⟨c, hc⟩: ∃ c: ℕ, n = d * c := …;                         // the type isn't allowed here
```

Each has a longer form that works. The last two are the opposite ends of one thing: `have` with a name needs a type, and `have` with a pattern can't have one.

[[have-destructuring]] added the pattern to `have`.

## Done when

All four are accepted.
