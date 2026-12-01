---
title: Derive injectivity and congruence lemmas for records and constructors
status: closed
labels: [stdlib,elaboration,inductives,proofs,ergonomics]
area: tactics
created: 2026-09-18
updated: 2026-12-01
---

Records get their injectivity and congruence lemmas written by hand:
`string.hthr` states `chars_injective` / `cong_chars`, `char.hthr`
`code_injective` / `cong_code`, and both are one `j` each
([[string-char-spec-types]]). The notion is simple enough to derive:

- **Congruence** of every projection: `p: a = b` gives `a.f = b.f`.
- **Injectivity** over the *relevant* fields: two records are equal when
  their non-`Prop` fields are, because a squashed (or `Prop`-level) field is
  irrelevant to equality. `Char` is the shape: `code` decides, `valid:
  ∥scalar(code)∥` is ignored. `String` is the degenerate one-field case.
- **Constructor injectivity and disjointness** for inductives (`Cons`
  injective in both fields, `Nil ≠ Cons`), which `string.hthr` also
  re-derives by hand (`nil_ne_cons`, `cons_eq`, `cong_head`, `cong_tail`)
  and which belong in `list` generically.

A derived `Eq`-style bundle — or the lemmas generated per record/inductive
and attached to the type's namespace — would let `Decide<a = b>` for a
record follow from `Decide` on its relevant fields without a hand-written
decision either (see [[derive-decide-instances]]).

## Log

- 2026-12-01: Landed (2026-12-01). `lib/std/tactic/derive.hthr` gains three generators beside `congruences`/`decidable_eq`: `generate injections(T);` (`T::C_inj_f(e)` per field, by the host's `Inj`), `generate disjointness(T);` (`T::C_ne_D()` per constructor pair, by `Absurd`), and `generate ext(R);` (`R::ext(a, b, f_eq, …)` over a record's relevant fields plus `R::cong_f(p)`), which reads field types off a `Cases` split and skips squashed/`True` fields (two locals `Defeq`) and `IsTrue`-witness fields (equated by `witness_unique`), so `ext` is exactly `code_injective`'s shape. Design: docs/metaprogramming/host-elaboration-interface-design.md §30. Adopted: `utf8::bytes_injective` → `generate ext(Utf8)`; kernel_model's five hand-written `Tm::cong_*` → `generate congruences(Tm)` (call sites renamed). Not adoptable: `Char`, `String` and `List` (`code_injective`, `chars_injective`, `cons_inj`, `nil_ne_cons`) are upstream of `derive`, which imports them through `tactic` ([[derive-for-core-types]]). Probes and refusals: lib/_tests/std/tactic/derive_tests.hthr.
