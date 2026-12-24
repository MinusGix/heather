---
title: A function with a measure drops the default values of its parameters
status: open
labels: [bug,elaborator]
area: language
created: 2026-12-24
updated: 2026-12-24
---

A function with `decreases` accepts a default value and drops it, so a call has to give the argument anyway:

```heather
import std::num;
fn f(n: Nat, by: Nat := 3) -> Nat decreases n { match n { Zero => by, Succ(k) => f(k, by) } }
theorem t: f(0) == 3 { Refl() }
```

    error: type mismatch
    expected: Nat -> Nat
       found: Nat

Without `decreases`, `f(0)` takes the default. Seen on 2026-12-24.

## Cause

`elaborate_decreases` in `crates/elab-v2-arena/src/decreases.rs` elaborates the parameters and throws away what `header` returns, which has the defaults. `export_defaults` in `defaults.rs` is what the others give it to.
Importers get their defaults from `Module::learned`, so nothing has to change there.

## Done when

`t` checks, in the module of `f` and in one that imports it.
