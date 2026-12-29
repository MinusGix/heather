---
title: Clean up std public APIs outside the numeric tower
reviewed: 2026-12-28
---
## Done when
A user importing any of the 17 `lib/std` areas outside the numeric tower gets namespaced `Type::*` operations, standard `Setoid`/`Order`/`Compare`/`CommRing`/`DecSet` instances, implicit proof parameters without `_` spam, and no detached instance modules or umbrella collisions.

## Evidence
- Wave 1 landed on `master` at `ff14622` (184 files, +1,653 / -1,831, 1,463 tests green): un-detached instance modules across all 17 areas, moved `std/data` smoke tests to `lib/std/data/smoke.hthr`, retired dead wrappers and collisions, and added 3 mechanical regression lints in [front_door.rs](../crates/k1-cli/tests/front_door.rs).
- Wave 2 landed on `master` at `72f579e` (14 commits, 475 files, +7,599 / -7,027, 1,464 tests green):
  - **#1 Order Unification** (`18079f9`, `72f579e`): relaxed `Max<A: PartialOrder>` + added `Min<A: PartialOrder>`, moved `FinSet` out of `order/semilattice`, relocated `Compare`/`Orders`/`Sorted` into `std::order` (with `std::finite` shims), added `List::sort_by` + `SortedBy`, deleted `data/vec/sorting.hthr`, and unified `Compare`/`Int::compare` `Decide` coherence.
  - **#2 Universe-Aware Notation Printing & `Path`/`Memory` Setoids** (`671ffde`, `18b33ce`): fixed `print/{notation,format_str}.rs` to match universe arguments so monomorphic instances never match polymorphic globals, and added `Setoid<Path<S: Type, V: Type>>` and `Setoid<Memory<A: Type, C: Type>>`.
  - **#3, #6 `std::data` & Sets** (`498c389`, `81be11b`): added `Setoid`/`PartialOrder`/`JoinSemilattice`/`MeetSemilattice`/`OrderBottom`/`DecSet` across `data/set/*`, deleted `tier2.hthr`, de-polluted `data.hthr`, wrapped `StoreCopy`, renamed `BinTree` and `BoundedBuffer`, and unified `written::stored` onto `List::put_window`.
  - **#4 `SInt(n)` & `BitVec`** (`a4a801e`): made `SInt(n)` first-class (`i8`..`i64`, full operators, `CommRing`, `DecEq`, `Order`, `Compare`), moved `BitVec::{order,compare}` into `data/bitvec/order.hthr`, and added `Pair::eq_decide`.
  - **#5 Namespacing & `Show`** (`d28113c`, `0ae960d`, `18b33ce`): eliminated C-prefix globals in `std/number`, `std/category`, `std/cost/native`, and `std/text/decimal`; added `Show<Char>` and `Show<String>`.
  - **#7 Deduplication** (`d28113c`, `a4a801e`, `81be11b`): unified `List::prod`, `Reciprocal::by_mul`, `Semiring::fast_pow`, and exported `Remembers<Growing>`.
  - **#8 Modernize `analysis` & `topology`** (`0fb5616`): modernized `calculus/{ftc,taylor}` (extracted `series_tail.hthr`) and `topology/locale/{real_point,frame}`.
  - **#10 Implicits & `parse` Ergonomics** (`18b33ce`, `6275ad8`, `3e3711c`): added `Parser::exact`, `Reader::{exact,separated}`, and `parse` implicits; made `Option::{some_inj,none_ne_some}`, `Bool::{and,or}_{true,false}_{split,iff}`, and `BitVec::{ext_bit_at,to_nat_inj}` implicit.
- Wave 3 merged to `master` at `2962f38` (12 commits `d957d80`..`029bef4`, zero edits to `lib/std/num/creal*`, `lib/std/num/nat.hthr`, or `lib/std/float/*`):
  - **Core/Algebra `()` & `Condition` implicits** (`d957d80`): dropped `()` on all 41 `std/{core,algebra}` `inst fn`s, tightened `front_door::no_unit_arg_types_or_instances` allowlist to `lib/std/num/` only, and made `{ b, then }` implicit on `Condition::{also,unless}_{left,right}` + `Condition::also_fails` (`condition.rs:543,546` → `library_call(..., true)`).
  - **#3c & `world/text`** (`028749d`): folded `DataReflects` onto core `Reflects`, retired `or_pad` → `Option::unwrap_or`, `map_option` → `Option::map`, `index_sub*`/`SegTree::index_sub_eq`/`List::drop_known` → `-` + `len_drop`, `set_any_append` → `List::any_append`, and hoisted generic `List` lemmas out of `world/text.hthr` into `data/list/{facts,loop}.hthr`.
  - **#10b `List`/`Perm` implicits** (`de1adf4`): made inferred args implicit across 14 high-churn `List`/`Perm` theorems (`cons_inj`, `cong_cons`, `nil_ne_cons`, `cons_ne_nil`, `mem_append_{l,r}`, `nth_mem`, `nth_some_below`, `nth_map_some`, `at_of_nth`, `length_replace`, `perm_sym`, `perm_mem`, `List::has_iff_mem`) across 165 files and retired dead `cons_eq`.
  - **#10c `linear` & #2b `topology/locale`** (`b8ae76a`): added `Vector`/`Matrix` `Neg`, `Ring<Matrix<K, n, n>>`, and left scalar `as *` multiplication; replaced K0 `Preorder1` with `Relation::Preorder<A>(le)` and added carrier-polymorphic `Setoid`/`Preorder`/`PartialOrder` for `Omega` and `Opens<X: Type>`.
  - **#3d & #10c `data`/`sys`/`cost`** (`ccc22ae`): cleaned `hash/slot_map.hthr` and `store/store.hthr` (`SlotMap::capacity`), renamed `DataNatMap` → `NatTrie`, renamed `sys/machine/vector_path.hthr` → `array_path.hthr`, deleted `cost/run.hthr`, and aligned `cost/growing_vector.hthr::Vec::new()`.
  - **#5d `std/text`** (`52ac17c`): namespaced `Line::*`, `NumberIn::*`, `LineSearch::*`, `ByteTable::*`, `Marked::State`, and `Pattern::Open` (`scripts/prefixes --least 3 lib/std/text`: 0 hits).
  - **#10c `std/memory`** (`140c8bf`): aligned `HashMap::new()` with `Vec::new()` and retired pre-`if x: _` shims (`Bool::if_*`, `Condition::{on,off}`) in `memory/lists.hthr` (retiring `std::memory::heap::bits::one_round` from `unfinished/std.txt`).
  - **#7e `Short<Rat>` & #1d `Nat::iterate`** (`f13963f`, `4bf12fe`): moved `Short<Rat>` (+ minimal `std/num/gcd.hthr`) into `lib/std/num/rat/short.hthr` (0 unfinished in `mathematics_in_the_small_kernel`) and `Nat::iterate` into `lib/std/num/iterate.hthr`.
- Wave 4 on `std-api-wave4`:
  - **Pre-existing `16c4f2d` CI fixes** (`1504e3c`): cleared `lazy.rs:1316` clippy warning, fixed `Arena::binder` labeling for shared unlabeled nodes (`sets::what_the_signs_refuse`), curried `h` in `Option::bind_guard_some` (`k1_in_k1::core_in_order`), and updated `symbols.hthr`/`products.hthr` after `nat-modernize`.
  - **#4c `bv_limit` & `Word` → `BitVec`** (`a4bb3eb`): retired `bv_limit`/`bv_limit_step` → `2 ^ n`/`pow_two_succ_add` (417 calls) and folded `namespace Word` (`bitvec/facts.hthr` & `number/words.hthr`) into `namespace BitVec` (+ 2 Rust lookups in `condition.rs` & `tactics/facts.rs`).
  - **#1e `std::order::core`** (`bee07f6`): moved `Preorder`, `PartialOrder`, `Monotone`, `Order`, `Max`, and `Min` from `std::algebra::order` into `lib/std/order/core.hthr` (severing `order → ring`, adding explicit `import std::algebra::ring;` in `finite/multiset.hthr`), kept `std/algebra/order.hthr` as a compatibility re-export, and pointed `tactics/{ordered,calc}.rs` at `std::order::core`.
  - **Wave 4 `nat`/`text` polish** (`57ec5db`): renamed `std/text/lines.hthr::Nat::apart` → `Line::gap` (avoiding collision with `std::num::span::Nat::apart`), retired `Num{Iff,And,Or}`, dropped `()` on `nat.hthr`'s last 4 `calc` instances, and narrowed `front_door::no_unit_arg_types_or_instances` to `lib/std/num/creal.hthr` only.
- Detailed elaborator universe-polymorphism analysis (#2) and full per-item checklist live in [std-api-cleanup-plan.md](../docs/library/std-api-cleanup-plan.md).

## Remaining
- Remaining work waits on parallel `float`/`creal`/kernel-perf sessions or future design:
  - **`float` / `creal` coordinated**: `Bool::not_{true,false}_split` & `not_true` dedup (`lib/std/float/round/at.hthr:152`), retiring `map_eq` (`num/sub_repr.hthr`), dropping `()` on `creal.hthr`'s 10 `inst fn`s (removing `front_door`'s final allowlist entry), and adding implicits on `num/nat.hthr`.
  - **Parked (#9)**: perf/opacity workarounds (`parse/reader`, `swiss/ctrl`, `crypto/sha2_stream`) wait until the parallel kernel-perf session lands.
  - **Undecided**: inline example theorems (kept untouched; no `test`/`example` declaration modifier exists in `syntax-v2` yet).

## Migration
- [x] Wave 1 low-conflict audit wins and `front_door` mechanical lints (`ff14622`)
- [x] Wave 2 core/order/set/SInt/namespacing/dedup/analysis-topology/implicits (`72f579e`)
- [x] Wave 3 non-blocked cleanup items (`2962f38`)
- [x] Wave 4 approved design calls (#4c `bv_limit`/`Word`→`BitVec`, #1e `std::order::core`), `16c4f2d` CI fixes, `Line::gap`, `Num{Iff,And,Or}`, `nat.hthr` `()`
- [ ] Wave 5 (after `float` / `creal` / kernel-perf sessions land): `Bool::not_*_split`, `map_eq` + `num/nat.hthr` implicits, `creal.hthr` `()` cleanup, and parked #9 perf workarounds

## Resume
Once the parallel `creal*`, `float/*`, and kernel-perf sessions land on `master`, execute Wave 5 from [std-api-cleanup-plan.md](../docs/library/std-api-cleanup-plan.md).

## Handoff
Branch `std-api-wave4` lands the 5 `16c4f2d` CI fixes, #4c (`bv_limit` → `2 ^ n` + `Word` → `BitVec`), #1e (`std::order::core`), and Wave 4 `num`/`text` cleanups (`Line::gap`, `Num{Iff,And,Or}`, `nat.hthr` `()`, tightened `front_door` allowlist) with zero edits to `lib/std/num/creal*` or `lib/std/float/*`.
