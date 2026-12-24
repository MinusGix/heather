---
title: `^` on Nat leaves a universe open next to the ring classes
status: open
labels: [elaborator,modules]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

Found while writing [lib/std/number](../lib/std/number.hthr).

With the ring classes in scope and no `Semiring<Nat>`, `2 ^ k` still works, but its elaboration leaves a universe that nothing solves. A function refuses it:

```heather
import std::num::int::ring;
import std::num::nat;

fn double(k: Nat) → Nat { 2 ^ k }   // error: unsolved universe
```

A theorem that has it in its statement is accepted, and breaks its importers. This is `a.hthr`, which checks alone:

```heather
import std::num::int::ring;
import std::num::nat;

theorem even(k: Nat): 2 ^ k = 2 ^ k { Refl() }
```

and this is `b.hthr`:

```heather
import self::a;

theorem wrong: 0 = 1 { ?g }
```

Until 2026-12-24, checking `b` said "unsolved universe" at `even` in `a.hthr` and never showed the hole, since after any error the imports were elaborated again. They no longer are ([[loading-on-demand-misses-facts]]), so `b` shows its hole, and `even(1)` can be used. Before that, checking `rsa.hthr`, `order.hthr` and `field.hthr` of `lib/std/number` with an empty cache failed so, before they imported the instance.

Importing `std::algebra::ring::naturals`, which has the instance, avoids it. `lib/std/number/integers.hthr` does, and that is right there anyway.

The printed text of such a statement can't be read back either. `native_reads_back` in `crates/k1-modules/tests/read_back.rs` found one in `lib/native/machine/handed.hthr`, which imported `std::data::bitvec::ring` without needing it. `std_reads_back` found nine in `lib/std/analysis/functions/approx.hthr` and
`approx/log.hthr`, which import the instance now for this reason only.

## Done when

- `double` checks.
- A theorem with an open universe is refused where it is stated, or can't arise.
- Checking `b` shows the hole.
