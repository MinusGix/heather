---
title: elab: matching a dependent multi-field record swaps field types in kernel check
status: closed
labels: [elab,records,matching,bug]
area: language
created: 2026-12-06
updated: 2026-12-07
---

While verifying `lib/std/data/slot_map.hthr`, matching a 4-field dependent
record directly in a theorem body caused the elaborator to produce an ill-typed
kernel term (swapping field 1 `entries: List<SlotEntry<V>>` with field 2
`free: List<Nat>`) and internal context-check errors.

## Minimal repro shape

```heather
record SlotMap<V> {
    entries: List<SlotEntry<V>>,
    free: List<Nat>,
    count: Nat,
    valid: ∥SlotMapValid(entries, free, count)∥,
}

theorem SlotMap::len_alloc<V>(s: SlotMap<V>, v: V): s.alloc(v).fst.len() = s.len() + 1 {
    match s {
        SlotMap(_, free, _, _) => match free {
            Nil => refl,
            Cons(_, _) => refl,
        },
    }
}
```

Observed failures when `SlotMap::alloc` destructured `s` and the theorem
matched `s` directly with `match s { SlotMap(entries, free, count, valid) => ... }`:
1. `error: the kernel rejected SlotMap::len_alloc: NotConvertible. no checking site recorded this refusal: the kernel refused x, which has type List<Nat>, where List<SlotEntry<V>> is expected`
2. `error: internal: a named value's context does not check on its own` (on `SlotMap::not_has_alloc_before` and `SlotMap::alloc_nth_other` matching `SlotMap(entries, free, _, valid)`).

Workaround currently in `lib/std/data/slot_map.hthr`: pass the projected fields
explicitly to a plain helper `slot_alloc_go(s.entries, s.free, s.count, s.valid, v)`.

## Done when

- Matching a 4-field dependent record with `match s { R(a, b, c, d) => ... }`
  (including unused `_` binders and nested `match` on field 2) preserves field
  binder ordering and produces kernel-accepted terms.
- Add a regression test in `lib/_tests/` covering a dependent 4-field record
  whose 4th field depends on fields 1–3.

## Log

- 2026-12-07: Fixed (branch claude/dependent-record-match-fix-nnh435). Two bugs in motive synthesis for a `match` on a record field (`fst(sndⁿ x)`) under a goal that mentions the record `x` itself (as `s.f()` or through field accessors), both in `crates/elab/src/matching.rs`:
  1. `tier0_field_rewrap` shifted each Σ annotation's `snd_ty` with `shift_local(1)`, which also shifted the family's own bound variable: a later field's type then named the field before it (the `List<Nat>` where `List<SlotEntry<V>>` swap). Now `shift_local_above(1, 1)`, as `w_child_rewrap` already did.
  2. The rebuild `⟨fst x, … ⟨z, sndⁿ⁺¹ x⟩⟩` is ill-typed whenever a later field depends on the matched one (`sndⁿ⁺¹ x : Tail[f]`, the pair needs `Tail[z]`). `matching::dependent_tail` now generalizes the goal over the later fields instead — `Π(#tail : Unit) (r₁ : A₁[f]) … . goal[⟨fst x, … ⟨f, ⟨r₁, … ⟨⟩⟩⟩⟩ / x]`, each `rᵢ` named as the pattern's alias of that field — checks the match against that with the arms under the binders, and applies it back to the fields (Σ/Unit-η). It fires only where the field rebuild would have been used (the goal does not spell the field itself), and `dependent_aliases` no longer convoys a field the wrapper already rebinds.
  Regression probes: `lib/_tests/lang/dependent_record_match_tests.hthr` (a 4-field record whose 4th field depends on fields 1–3: `_` wildcards and nested `match` on field 2, on fields 1 and 3, `match h:`, a goal about the record and its dependent field with the arms using it, a squash bind on it, a wrong arm still refused; and `SlotMap` destructured directly in `alloc` and the issue's `len_alloc`/`not_has_alloc_before`/`alloc_nth_other` shapes). `slot_map.hthr` keeps its `slot_alloc_go` helper, which reads fine on its own.
  Not covered: a hypothesis spelled through an accessor (`h: s.free = Nil`) is not refined by the nested `match free`, since it does not contain the field's projection syntactically.
- 2026-12-07: Verification: plain `scripts/test` 4340 passed, 1 failed — the failure is pre-existing on master and unrelated, filed as [[lift-obj-mode1-negative-control-bv-decide-budget]].
