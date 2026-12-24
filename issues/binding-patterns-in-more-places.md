---
title: "Patterns in a statement's `let`, and in a `have` with a type"
status: open
labels: [language,syntax]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

Found while writing [lib/std/number](../lib/std/number.hthr).

```heather
theorem t(p: Pair<ℕ, ℕ>): let ⟨a, b⟩ := p; a = a { Refl() }   // expected identifier
have ⟨c, hc⟩: ∃ c: ℕ, n = d * c := …;                         // the type isn't allowed here
```

Today one takes `p.fst` and `p.snd` in the statement, and a second name for the other. The third form of this issue, `λ ⟨j, hj⟩ => …`, works since 2026-12-24.
[[have-destructuring]] has the forms of `have` without a type.

## Done when

Both are accepted.
