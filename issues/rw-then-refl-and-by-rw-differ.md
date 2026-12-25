---
title: "`by rw(h)` refuses where `rw(h); Refl()` works, and a mismatch after `rw` says nothing"
status: open
labels: [tactics,diagnostics]
area: tactics
created: 2026-12-24
updated: 2026-12-25
---

Both in `recognize_sound` in [primitives.hthr](../lib/std/parse/primitives.hthr), where the goal is `∃ x: T, before = [x, ..after] ∧ pick(x) = Some(a)`, and `Cursor::next_rest(here): c.next.rest = more`:

```heather
Some(_) => ⟨x, { rw(Cursor::next_rest(here)); Refl() }, picked⟩      // checks
Some(_) => ⟨x, by rw(Cursor::next_rest(here)), picked⟩               // tactic needs a fully resolved goal and rules
Some(_) => { rw(Cursor::next_rest(here)); ⟨x, Refl(), picked⟩ }      // type mismatch
```

1. `by rw(h)` should prove whatever `rw(h); Refl()` proves.
2. The last one is refused with "type mismatch" and the whole theorem underlined. It doesn't say what was expected or found. I didn't look for the reason.

## Done when

The second line checks, and the third one checks or says which two types differ.

## Log

- 2026-12-25: The first part is repaired for a rule whose arguments only the goal says (20e99e69a, `all_three` in `crates/k1-cli/tests/goals.hthr`). Such a `by rw(h)` ended with "tactic needs a fully resolved goal and rules" as in the second line here. The place in `primitives.hthr` is gone since the parser library was rewritten, so I couldn't try these three lines themselves. A model of them, with a structure and an `∃`, checks in all three forms.
