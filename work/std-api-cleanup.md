---
title: Clean up std public APIs outside the numeric tower
reviewed: 2026-12-28
---
## Done when
A user importing any of the 17 `lib/std` areas outside the numeric tower gets namespaced `Type::*` operations, standard `Setoid`/`Order`/`Compare`/`CommRing`/`DecSet` instances, implicit proof parameters without `_` spam, and no detached instance modules or umbrella collisions.

## Evidence
- Wave 1 landed on `master` at `ff14622` (184 files, +1,653 / -1,831, 1,463 tests green): un-detached instance modules across all 17 areas, moved `std/data` smoke tests to `lib/std/data/smoke.hthr`, retired dead wrappers and collisions, and added 3 mechanical regression lints in [front_door.rs](../crates/k1-cli/tests/front_door.rs).
- Detailed audit findings, elaborator universe-polymorphism analysis (#2), and per-item checklists live in [std-api-cleanup-plan.md](../docs/library/std-api-cleanup-plan.md).

## Remaining
- Execute Wave 2+ items #1–#8 and #10 in focused, verified commits on `std-api-wave2` (leaving #9 parked until the parallel kernel-perf session lands, and avoiding `lib/std/num/{creal*,nat.hthr}` and `lib/std/float/*` where parallel sessions work).

## Migration
- [x] Wave 1 low-conflict audit wins and `front_door` mechanical lints (`ff14622`)
- [ ] Item #8: modernize `analysis/calculus/{ftc,taylor}` and `topology/locale/{real_point,frame}`
- [ ] Item #6 & #3a: `std/data/set/*` instances, delete `tier2.hthr`, de-pollute `std/data.hthr` and `store/copy` / `tree/tree`
- [ ] Item #5a, #5b & #7b: `std/number` and `std/category` C-prefix namespacing + `List::prod` unification
- [ ] Item #4 & #7a: `SInt(n)` first-class numeric type, move `BitVec` order/compare out of `finite/orders`, deduplicate `Reciprocal::by_mul`
- [ ] Item #1 & #5c: order unification (`Compare`/`Order`/`Max`/`Min`, retire `data/vec/sorting.hthr`, relocate out of `std/finite`) and `cost/native` sub-namespaces
- [ ] Item #2 & #7c–#7e: fix `print/notation.rs` universe-aware matching, unify `Semiring::fast_pow`, un-detach `Remembers<Growing>` and `Short<Rat>`
- [ ] Item #10 & #5d: `Option::{none_ne_some,some_inj}` + high-impact `_`-spam implicits sweep and `std/text` namespacing/polish
- [ ] Item #9 (parked): revisit perf/opacity workarounds after the parallel kernel-perf session lands

## Resume
Execute Wave 2A in parallel across 3 strictly disjoint tracks (`#8`, `#5a/#5b/#7b`, and `#6/#3a`), verify and commit each cleanly, then proceed to Wave 2B (`#4/#7a`, `#1/#5c`, `#2/#10`).

## Handoff
See [std-api-cleanup-plan.md](../docs/library/std-api-cleanup-plan.md) for line-exact scopes, import-cycle checks, `k1_in_k1::core_in_order` rules (`Option::none_ne_some<A, T>` leading generics), `one_of_each` diamond rules (`LocaleFrame`), and `print/notation.rs` universe-matching details.
