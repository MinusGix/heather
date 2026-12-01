---
title: "`by frame(old, [bridges…])`: automate record-invariant preservation proofs"
status: closed
labels: [tactics,proofs,ergonomics]
area: tactics
milestone: [lang-proof-modularity,tac-general]
created: 2026-11-30
updated: 2026-12-01
---

State-transition soundness proofs (`InvAt`, `CStWf`, `MachineInv` — typically
15–25 fields each) spend ~80% of their bulk proving **framing** for unchanged
fields: introducing universal quantifiers, rewriting with 2–3 bridge equations
(`s1.var(k) = s.var(k)` for `k < base`, `env_lvl_push_old`, `live_back`,
`writes_back`), and citing `old.<field>`.

Functional record update (`s with { f = v }`, [[record-update-syntax]]) helps
when the record's *types* do not change, but invariant records are indexed by
the state (`InvAt(…, s1, e1, m1, …)` vs `InvAt(…, s0, e0, m0, …)`), so every
field's type shifts from `s0` to `s1` even when the proof is trivial framing.

## Wanted

A record-preservation tactic (e.g. `by frame(old_inv, [bridges…], overrides)` or
record-literal holes filled by `frame`):

1. Walks each field of the expected record type whose value is not explicitly
   supplied by the user.
2. Introduces the field's binders and attempts to close it from `old_inv.<field>`
   plus the supplied bridge lemmas (via `simp`/`grind`/`omega`).
3. Leaves only the genuinely changed fields as user-supplied overrides (or
   explicit `?hole`s / clear per-field failure diagnostics).

## What it assumes from elsewhere

- **[[grind-splits-and-theories]]** and **[[grind-premise-tactic]]**: stronger
  per-field closers directly expand what `frame` can close automatically.

## Done when

Preservation lemmas like `inv_push_plain`, `inv_set_gone`, `inv_heap_kill`, or
an equivalent multi-field indexed invariant fixture in `lib/_tests/std/tactic/`
supply only the genuinely changed fields + bridge lemmas and close the rest via
`frame`.

## Log

- 2026-12-01: The framing half needed no tactic: a record update checked at another instance of an indexed record is that record's literal, each kept `st.f` checked at the new field type, so every field whose type does not mention what moved is framed by `with` alone (docs/language/surface-records.md §6.2). The issue's named lemmas (`inv_push_plain`, …) are not in this tree; the equivalent fixture is `WordMap::shift_skip`, now `st with { 5 fields }` over `ShiftInv`'s 17 (same term as before; the decl cache accepted it unchanged). The missing piece was the diagnostic: a kept field whose type mentions what moved was a bare mismatch at the base, and is now refused by name with the field to write (`mismatch_notes::kept_field`). Probes: lib/_tests/std/core/record_update_indexed_tests.hthr. Closing the *moved* fields from bridge lemmas automatically is [[record-update-closes-moved-fields]].
