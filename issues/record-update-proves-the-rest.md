---
title: Update a struct and prove its laws once for all fields
status: open
labels: [syntax, elaboration, lost-in-cutover]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

A struct can hold a proof about its fields. Changing one field then means proving it again:

```heather
import std::core; import std::num; import std::data;
struct R { a: Nat, b: Nat, h: a <= b }
fn f(r: R) → R { r with { a = 0, h = by omega } }     // checks
fn g(r: R) → R { r with { a = 0 } }                   // type mismatch
```

With one proof that is fine. The invariant of a hash table has ten, and every update writes them all.
The old checker had `r with { a := 0, .. := by omega }`: the named fields get their values, the
data that isn't named stays, and each proof that mentions a changed field gets the last term. Today
it says "expected update field".

A default for such a field doesn't work either. It is run where the struct is declared, for unknown values:

```heather
struct R { a: Nat, b: Nat, h: a <= b := by omega }    // omega: counterexample to a <= b
```

For a parameter of a function the same default is tried at each call, as it should be.

## Wanted

- `.. := t` in `r with { … }` and in `R { a: 0, b: 1, .. := t }`.
- `h: a <= b := by omega` in a struct is tried for each value that is made. Then `g` above needs nothing.
- Without either, `g` says that `h: 0 <= r.b` has to be proved again, because `a` changed.

`Surface::RestUpdate` in `crates/syntax-v2` is read already, and `update_fields` in
`crates/elab-v2-arena/src/surface.rs` is where it is missing.

## Done when

`g` checks after a default is added to `h`, and `.. :=` proves two fields at once.
