---
title: Clean up std public APIs outside the numeric tower
reviewed: 2026-12-28
---
## Done when
A user importing any of the 17 `lib/std` areas outside the numeric tower gets namespaced `Type::*` operations, standard `Setoid`/`Order`/`Compare`/`CommRing`/`DecSet` instances, implicit proof parameters without `_` spam, and no detached instance modules or umbrella collisions.

## Evidence
- Wave 1 landed on `master` at `ff14622` (184 files, +1,653 / -1,831, 1,463 tests green): un-detached instance modules across all 17 areas, moved `std/data` smoke tests to `lib/std/data/smoke.hthr`, retired dead wrappers and collisions, and added 3 mechanical regression lints in [front_door.rs](../crates/k1-cli/tests/front_door.rs).
- Wave 2 landed on `std-api-wave2` across 12 verified commits (`169725f`..`3e3711c`):
  - **#1 Order Unification** (`18079f9`): relaxed `Max<A: PartialOrder>` + added `Min<A: PartialOrder>` (`CReal::min`, `Min::of_abs`, `ℕ`/`Int`), moved `FinSet` out of `order/semilattice`, relocated `Compare`/`Orders`/`Sorted` into `std::order` (with `std::finite` shims), added `List::sort_by` + `SortedBy`, migrated `sys/regalloc.hthr`, and deleted `data/vec/sorting.hthr`.
  - **#2 Universe-Aware Notation Printing & `Path`/`Memory` Setoids** (`671ffde`, `18b33ce`): fixed `print/{notation,format_str}.rs` to match universe arguments so monomorphic instances never match polymorphic globals, and added `Setoid<Path<S: Type, V: Type>>` and `Setoid<Memory<A: Type, C: Type>>`.
  - **#3, #6 `std::data` & Sets** (`498c389`, `81be11b`): added `Setoid`/`PartialOrder`/`JoinSemilattice`/`MeetSemilattice`/`OrderBottom`/`DecSet` across `data/set/*`, deleted `tier2.hthr`, de-polluted `data.hthr`, wrapped `StoreCopy`, renamed `BinTree` and `BoundedBuffer`, and unified `written::stored` onto `List::put_window`.
  - **#4 `SInt(n)` & `BitVec`** (`a4a801e`): made `SInt(n)` first-class (`i8`..`i64`, full operators, `CommRing`, `DecEq`, `Order`, `Compare`), moved `BitVec::{order,compare}` into `data/bitvec/order.hthr`, fixed `Compare::{eq_test,le_test}` to return `Decide` fields directly + added `Pair::eq_decide`.
  - **#5 Namespacing & `Show`** (`d28113c`, `0ae960d`, `18b33ce`): eliminated C-prefix globals in `std/number`, `std/category`, `std/cost/native`, and `std/text/decimal`; added `Show<Char>` and `Show<String>`.
  - **#7 Deduplication** (`d28113c`, `a4a801e`, `81be11b`): unified `List::prod`, `Reciprocal::by_mul`, `Semiring::fast_pow`, and exported `Remembers<Growing>` after privatizing 59 internal helpers.
  - **#8 Modernize `analysis` & `topology`** (`0fb5616`): modernized `calculus/{ftc,taylor}` (extracted `series_tail.hthr`) and `topology/locale/{real_point,frame}` (diamond-free 3-parent `LocaleFrame`).
  - **#10 Implicits & `parse` Ergonomics** (`18b33ce`, `6275ad8`, `3e3711c`): added `Parser::exact`, `Reader::{exact,separated}`, and `parse` implicits; made `Option::{some_inj,none_ne_some}` (239 files, retiring `none_or_some`), `Bool::{and,or}_{true,false}_{split,iff}`, and `BitVec::{ext_bit_at,to_nat_inj}` (191 files) take inferred arguments implicitly while keeping `k1_in_k1::core_in_order` green.
- Detailed elaborator universe-polymorphism analysis (#2) and full per-item checklist live in [std-api-cleanup-plan.md](../docs/library/std-api-cleanup-plan.md).

## Remaining
- Small follow-on items tracked in [std-api-cleanup-plan.md](../docs/library/std-api-cleanup-plan.md):
  - **Numeric-tower / `float` coordinated**: `Nat::iterate` move (#1d), `Short<Rat>` (#7e), `Bool::not_{true,false}_split` & `not_true` dedup, `map_eq` retirement & `num/nat.hthr` implicits (#10b).
  - **Smaller independent polish**: `DataReflects`/`map_option`/`or_pad`/`index_sub` (#3c), `hash/slot_map` cleanup (#3d), `List` implicits (#10b), remaining #10c items (`cost/run` & `memory/lists` shims, `Matrix`/`Vector` `Neg`/`Ring`, `vector_path` → `array_path`, etc.).
  - **Parked (#9)**: perf/opacity workarounds (`parse/reader`, `swiss/ctrl`, `crypto/sha2_stream`) wait until the parallel kernel-perf session lands.

## Migration
- [x] Wave 1 low-conflict audit wins and `front_door` mechanical lints (`ff14622`)
- [x] Item #8: modernize `analysis/calculus/{ftc,taylor}` and `topology/locale/{real_point,frame}` (`0fb5616`)
- [x] Item #6 & #3a/#3b: `std/data/set/*` instances, delete `tier2.hthr`, de-pollute `std/data.hthr` and `store/copy` / `tree/tree` (`498c389`)
- [x] Item #5a, #5b & #7b: `std/number` and `std/category` C-prefix namespacing + `List::prod` unification (`d28113c`)
- [x] Item #4 & #7a: `SInt(n)` first-class numeric type, move `BitVec` order/compare out of `finite/orders`, deduplicate `Reciprocal::by_mul` (`a4a801e`)
- [x] Item #1 & #5c: order unification (`Compare`/`Order`/`Max`/`Min`, retire `data/vec/sorting.hthr`, relocate out of `std/finite`) (`18079f9`) and `cost/native` sub-namespaces (`0ae960d`)
- [x] Item #2a/#2b & #7c–#7d: fix `print/{notation,format_str}.rs` universe-aware matching (`671ffde`), add `Setoid<Path>`/`Setoid<Memory>` (`18b33ce`), unify `Semiring::fast_pow`, un-detach `Remembers<Growing>` (`81be11b`)
- [x] Item #10a/#10b-core & #5d-core: `Option::{none_ne_some,some_inj}` (`6275ad8`), `Bool`/`BitVec` implicits (`3e3711c`), `text/decimal` + `Show<Char>/<String>` (`0ae960d`, `18b33ce`), `parse` ergonomics (`18b33ce`)
- [ ] Follow-on Wave 3: remaining #3c/#3d/#7e/#10b-`List`/#10c polish + numeric-tower/`float`-coordinated implicits (`map_eq`, `num/nat.hthr`, `Bool::not_*_split`, `Nat::iterate`)
- [ ] Item #9 (parked): revisit perf/opacity workarounds after the parallel kernel-perf session lands

## Resume
After `std-api-wave2` merges and the parallel numeric-tower / `float` / kernel-perf sessions land, pick up Wave 3 items from [std-api-cleanup-plan.md](../docs/library/std-api-cleanup-plan.md) (`Short<Rat>` #7e, `map_eq` + `num/nat.hthr` + `List` implicits #10b, `DataReflects`/`or_pad`/`map_option` #3c, and parked #9 perf workarounds).

## Handoff
Branch `std-api-wave2` has all Wave 2 commits cleanly separated by area with zero edits to `lib/std/num/creal*`, `lib/std/num/nat.hthr`, or `lib/std/float/*`. See [std-api-cleanup-plan.md](../docs/library/std-api-cleanup-plan.md) for the exact remaining checkboxes and technical notes (including the `std::tactic::sat::NatMap` collision blocking a naive `DataNatMap → NatMap` rename).
