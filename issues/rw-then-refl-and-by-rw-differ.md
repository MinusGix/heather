---
title: "`by rw(h)` refuses where `rw(h); Refl()` works, and a mismatch after `rw` says nothing"
status: open
labels: [tactics,diagnostics]
area: tactics
created: 2026-12-24
updated: 2026-12-24
---

Both in `recognize_sound` in [parse.hthr](../examples/compiler-sketch/parse.hthr), where the goal is `∃ x: T, before = [x, ..after] ∧ pick(x) = Some(a)`, and `Cursor::next_rest(here): c.next.rest = more`:

```heather
Some(_) => ⟨x, { rw(Cursor::next_rest(here)); Refl() }, picked⟩      // checks
Some(_) => ⟨x, by rw(Cursor::next_rest(here)), picked⟩               // tactic needs a fully resolved goal and rules
Some(_) => { rw(Cursor::next_rest(here)); ⟨x, Refl(), picked⟩ }      // type mismatch
```

1. `by rw(h)` should prove whatever `rw(h); Refl()` proves.
2. The last one is refused with "type mismatch" and the whole theorem underlined. It doesn't say what was expected or found. I didn't look for the reason.

## Done when

The second line checks, and the third one checks or says which two types differ.
