---
title: Move one side of ≤ along ≈ with a one-sided lemma
status: open
labels: [stdlib,cleanup,reals]
area: mathematics
created: 2026-10-30
updated: 2026-12-23
---

Moving one side of a `≤` or `<` along `≈` is often written with a lemma that
moves both, and `same_refl` for the side that stays:

```heather
rle_respects(x, y, z, z, h, same_refl(z), l)
```

`lib/std/num/rat.hthr` has lemmas for one side: `le_of_same_of_le`,
`le_of_le_of_same`, `lt_of_same_l` and `lt_of_same_r`. About 30 lines still use
the long form, half of them in `rat.hthr` itself and the rest in
`lib/std/float`, `lib/std/analysis` and `creal.hthr`.

For real numbers there is only the two-sided form (`cle_respects`,
`clt_respects`).

## What is needed

- The four one-sided lemmas for `CReal`.
- Use them, or a `calc` where three or more steps follow each other. It is a
  choice at each place, so go file by file.
- Name the `<` pair like the `≤` pair (`lt_of_same_of_lt`,
  `lt_of_lt_of_same`).

The text before the move to K1: `git show legacy-final-2026-12:issues/one-sided-respects-sweep.md`.
