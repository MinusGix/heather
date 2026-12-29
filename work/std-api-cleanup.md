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
- Wave 3 landed on `std-api-wave3` (8 verified commits `d957d80`..`f13963f`, zero edits to `lib/std/num/creal*`, `lib/std/num/nat.hthr`, or `lib/std/float/*`):
  - **Core/Algebra `()` & `Condition` implicits** (`d957d80`): dropped `()` on all 41 `std/{core,algebra}` `inst fn`s, tightened `front_door::no_unit_arg_types_or_instances` allowlist to `lib/std/num/` only, and made `{ b, then }` implicit on `Condition::{also,unless}_{left,right}` + `Condition::also_fails` (`condition.rs:543,546` → `library_call(..., true)`).
  - **#3c & `world/text`** (`028749d`): folded `DataReflects` onto core `Reflects`, retired `or_pad` → `Option::unwrap_or`, `map_option` → `Option::map`, `index_sub*`/`SegTree::index_sub_eq`/`List::drop_known` → `-` + `len_drop`, `set_any_append` → `List::any_append`, and hoisted generic `List` lemmas out of `world/text.hthr` into `data/list/{facts,loop}.hthr`.
  - **#10b `List`/`Perm` implicits** (`de1adf4`): made inferred args implicit across 14 high-churn `List`/`Perm` theorems (`cons_inj`, `cong_cons`, `nil_ne_cons`, `cons_ne_nil`, `mem_append_{l,r}`, `nth_mem`, `nth_some_below`, `nth_map_some`, `at_of_nth`, `length_replace`, `perm_sym`, `perm_mem`, `List::has_iff_mem`) across 165 files and retired dead `cons_eq`.
  - **#10c `linear` & #2b `topology/locale`** (`b8ae76a`): added `Vector`/`Matrix` `Neg`, `Ring<Matrix<K, n, n>>`, and left scalar `as *` multiplication; replaced K0 `Preorder1` with `Relation::Preorder<A>(le)` and added carrier-polymorphic `Setoid`/`Preorder`/`PartialOrder` for `Omega` and `Opens<X: Type>`.
  - **#3d & #10c `data`/`sys`/`cost`** (`ccc22ae`): cleaned `hash/slot_map.hthr` and `store/store.hthr` (`SlotMap::capacity`), renamed `DataNatMap` → `NatTrie`, renamed `sys/machine/vector_path.hthr` → `array_path.hthr`, deleted `cost/run.hthr`, and aligned `cost/growing_vector.hthr::Vec::new()`.
  - **#5d `std/text`** (`52ac17c`): namespaced `Line::*`, `NumberIn::*`, `LineSearch::*`, `ByteTable::*`, `Marked::State`, and `Pattern::Open` (`scripts/prefixes --least 3 lib/std/text`: 0 hits).
  - **#10c `std/memory`** (`140c8bf`): aligned `HashMap::new()` with `Vec::new()` and retired pre-`if x: _` shims (`Bool::if_*`, `Condition::{on,off}`) in `memory/lists.hthr` (retiring `std::memory::heap::bits::one_round` from `unfinished/std.txt`).
  - **#7e `Short<Rat>` & #1d `Nat::iterate`** (`f13963f`): moved `Short<Rat>` (+ minimal `std/num/gcd.hthr`) into `lib/std/num/rat/short.hthr` (0 unfinished in `mathematics_in_the_small_kernel`) and `Nat::iterate` into `lib/std/num/iterate.hthr`.
- Detailed elaborator universe-polymorphism analysis (#2) and full per-item checklist live in [std-api-cleanup-plan.md](../docs/library/std-api-cleanup-plan.md).

## Remaining
- All non-blocked items in [std-api-cleanup-plan.md](../docs/library/std-api-cleanup-plan.md) are complete. Remaining work waits on parallel sessions or optional design calls:
  - **Numeric-tower / `float` coordinated**: `Bool::not_{true,false}_split` & `not_true` dedup (`lib/std/float/round/at.hthr:152`), retiring `map_eq` (`num/sub_repr.hthr`), dropping `()` on `Num{Iff,And,Or}` + `std/num/{nat,creal}` `inst fn`s (and removing `front_door`'s final `lib/std/num/` allowlist), and adding implicits on `num/nat.hthr`.
  - **Parked (#9)**: perf/opacity workarounds (`parse/reader`, `swiss/ctrl`, `crypto/sha2_stream`) wait until the parallel kernel-perf session lands.
  - **Optional follow-ons**: `bv_limit` → `2 ^ n` + `Word` namespace reconciliation (#4c), `Preorder`/`PartialOrder`/`Order` canonical home (#1e), and whether to move inline example theorems into dedicated `examples.hthr` files.

## Migration
- [x] Wave 1 low-conflict audit wins and `front_door` mechanical lints (`ff14622`)
- [x] Wave 2 core/order/set/SInt/namespacing/dedup/analysis-topology/implicits (`72f579e`)
- [x] Wave 3 non-blocked cleanup items (`d957d80`..`f13963f`: `std/{core,algebra}` `()` + `Condition` implicits, #3c/`world/text`, #10b `List`/`Perm` implicits, #10c `linear`/`locale`/`memory`/`cost`/`sys`, #3d `slot_map`/`NatTrie`, #5d `text`, #7e `Short<Rat>`, #1d `Nat::iterate`)
- [ ] Wave 4 (after numeric-tower / `float` / kernel-perf sessions land): `Bool::not_*_split`, `map_eq` + `num/nat.hthr` implicits, `std/num` `()` cleanup, and parked #9 perf workarounds

## Resume
Once the parallel numeric-tower (`nat.hthr`, `creal*`), `float/*`, and kernel-perf sessions land on `master`, execute Wave 4 from [std-api-cleanup-plan.md](../docs/library/std-api-cleanup-plan.md) (`map_eq` retirement, `num/nat.hthr` implicits, `Bool::not_*_split`, removing the final `lib/std/num/` allowlist in `front_door.rs`, and parked #9 perf workarounds).

## Handoff
Branch `std-api-wave3` completes every unblocked item on the cleanup checklist across 8 focused commits with zero edits to `lib/std/num/creal*`, `lib/std/num/nat.hthr`, or `lib/std/float/*`. See [std-api-cleanup-plan.md](../docs/library/std-api-cleanup-plan.md) for the remaining hot-file-coordinated and parked #9 items.
