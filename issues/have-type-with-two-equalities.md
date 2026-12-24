---
title: `have h: a = 1 ∧ b = 1 := …` doesn't parse
status: open
labels: [language,syntax]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

Found while writing [lib/std/number](../lib/std/number.hthr).

```heather
theorem two(a, b: ℕ, h: a = 1, g: b = 1): 0 = 0 { have both: a = 1 ∧ b = 1 := ⟨h, g⟩; Refl() }
// error: expected ;, found `:=`
theorem later: 0 = 0 { have f: ∀ b: Bool, b = true → 0 = 0 := λ b h => h; Refl() }
// the same
```

`1 <= a ∧ b = 1` and `(a = 1) ∧ b = 1` do parse. So the first `=` seems to be read as the old way to give the proof, `have h: T = e;`, unless it is the last thing before `:=`. In a theorem's statement and in a parameter the same types are fine.

## Done when

Both parse. With `:=` everywhere else, `have h: T = e;` could go.
