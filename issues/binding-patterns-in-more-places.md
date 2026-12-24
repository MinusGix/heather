---
title: "Patterns in `λ`, in a statement's `let`, and in a `have` with a type"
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
have ⟨c, hc⟩: ∃ c: ℕ, n = d * c := …;                         // the type isn't allowed here
```

Today one takes `λ h =>` and a `have ⟨j, hj⟩ := h;` in the body, `p.fst` and `p.snd` in the statement, and a second name for the third.
[[have-destructuring]] has the forms of `have` without a type.

## Done when

All three are accepted.
