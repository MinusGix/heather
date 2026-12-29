---
title: Clean up std public APIs outside the numeric tower
reviewed: 2026-12-29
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
- Wave 4 landed on `master` at `48f9dc4`:
  - **Pre-existing `16c4f2d` CI fixes** (`1504e3c`): cleared `lazy.rs:1316` clippy warning, fixed `Arena::binder` labeling for shared unlabeled nodes (`sets::what_the_signs_refuse`), curried `h` in `Option::bind_guard_some` (`k1_in_k1::core_in_order`), and updated `symbols.hthr`/`products.hthr` after `nat-modernize`.
  - **#4c `bv_limit` & `Word` → `BitVec`** (`a4bb3eb`): retired `bv_limit`/`bv_limit_step` → `2 ^ n`/`pow_two_succ_add` (417 calls) and folded `namespace Word` (`bitvec/facts.hthr` & `number/words.hthr`) into `namespace BitVec` (+ 2 Rust lookups in `condition.rs` & `tactics/facts.rs`).
  - **#1e `std::order::core`** (`bee07f6`): moved `Preorder`, `PartialOrder`, `Monotone`, `Order`, `Max`, and `Min` from `std::algebra::order` into `lib/std/order/core.hthr` (severing `order → ring`, adding explicit `import std::algebra::ring;` in `finite/multiset.hthr`), kept `std/algebra/order.hthr` as a compatibility re-export, and pointed `tactics/{ordered,calc}.rs` at `std::order::core`.
  - **Wave 4 `nat`/`text` polish** (`57ec5db`): renamed `std/text/lines.hthr::Nat::apart` → `Line::gap` (avoiding collision with `std::num::span::Nat::apart`), retired `Num{Iff,And,Or}`, dropped `()` on `nat.hthr`'s last 4 `calc` instances, and narrowed `front_door::no_unit_arg_types_or_instances` to `lib/std/num/creal.hthr` only.
- Wave 5 on `std-api-wave5` (18 commits above `48f9dc4`):
  - **#1 Implicits, `map_eq` retirement & Rule U lint** (`02dd332`, `0f7e7ad`, `7d871b0`, `8a8fb01`, `fbc6512`): retired `map_eq` → `cong_fn`, made top 12 `std/num/nat.hthr` lemmas and `Bool::{not_true_split,not_false_split,eq_false_of_not_true,eq_true_of_not_false}` implicit (retiring 4 std duplicates), dropped stale `creal` allowlists in [front_door.rs](../crates/k1-cli/tests/front_door.rs), and added tuned Rule U (`no_new_inferable_explicit_params` ratchet).
  - **#2 Remaining C-prefix islands** (`89d85d6`, `4fa9da2`, `b72d642`, `62ce7a0`): namespaced `DataFin::*`, `Perm::*/Picks::*`, `Squash::*`, `Decide::*` (retiring `decide`/`decide_bit` shims across 32 files), and `bitvec/*` signed ops under `BitVec::*` (privatizing internal helpers).
  - **#3 Universe-polymorphism ergonomics** (`55165d5`): settled theorem statement universes before checking proofs, added `<A: Type + Class>` syntax, inferred inductive/coinductive sorts, added `.[u]`/`Sort(u)` support in `lib/k1`, and added 7 regression tests in `crates/elab-v2-arena/tests/universe_poly.rs`.
  - **#4 Ephemeral `test theorem` & pilot** (`2c57c9d`, `2f0b92d`, `352590c`): added check-only `test theorem` declaration modifier across parser/elaborator/modules/cache/CLI/LSP/refactor and piloted on 72 inline examples across 23 modules (privatizing 29 example helper `fn`s + 1 `struct` and trimming 51 `unfinished/{std,cost}.txt` entries).
  - **#5 `creal*`, `float/*`, facades, `Show`, & v0.1 dogfooding** (`b0a59b7`, `bef84dc`, `3a72951`, `2f0b92d`, `7355ca4`, `802cc11`): modernized `creal*` and `float/*` (`OrderedRing`/`Max`/`Min`/`Decide`/`Order`/`DecEq`/`Neg`, `Float::*`, zero `()` defs/instances), fixed `native/elf/sound` `u64` read-back parity, added `Show<Int/SInt/Rat>`, cleaned `std/num` and `std/tactic/{base,engines}` facades to pure `export import`s (with separate `*_smoke.hthr` files), exported `std::order::orders` in `std::std`, `std::core::relation::setoid` in `std::core`, and `std::data::bitvec::sint` in `std::word`, resolved all 6 silent glob-drop collisions (0 drops at `std::std`/`std::core`/`std::num`/`std::data`/`std::tactic`/`std::linear`/`std::graph`), added `Max::{of,le_left,le_right,le}` / `Min::{of,le_left,le_right,le}`, and added the v0.1 dogfooding suite (`crates/k1-cli/tests/dogfood.rs`, `examples/first-steps/records_and_sets.hthr`).
- Detailed elaborator universe-polymorphism analysis (#2) and full per-item checklist live in [std-api-cleanup-plan.md](../docs/library/std-api-cleanup-plan.md).

## Remaining
- **Parked (#9)**: perf/opacity workarounds (`parse/reader`, `swiss/ctrl`, `crypto/sha2_stream`) wait until the parallel kernel-perf session lands.
- **Incremental follow-ups**:
  - Burn down legacy Rule U ratchet entries (`no_new_inferable_explicit_params` in [front_door.rs](../crates/k1-cli/tests/front_door.rs)) as modules are touched.
  - Decide whether `std::num` should re-export `std::num::creal::approx` (currently `CReal`'s `OrderedField`/`Max`/`Min` come via `std::analysis` rather than `std::num`) and whether bare `nat::max`/`nat::min` should move under `Nat::` so `max`/`min` don't shadow `Max`/`Min`.

## Migration
- [x] Wave 1 low-conflict audit wins and `front_door` mechanical lints (`ff14622`)
- [x] Wave 2 core/order/set/SInt/namespacing/dedup/analysis-topology/implicits (`72f579e`)
- [x] Wave 3 non-blocked cleanup items (`2962f38`)
- [x] Wave 4 approved design calls (#4c `bv_limit`/`Word`→`BitVec`, #1e `std::order::core`), `16c4f2d` CI fixes, `Line::gap`, `Num{Iff,And,Or}`, `nat.hthr` `()` (`48f9dc4`)
- [x] Wave 5 implicits + Rule U lint, core/bitvec C-prefix cleanup, universe-poly ergonomics, `test theorem` + 72-example pilot, `creal`/`float` cleanup, facades + 6 glob-drops, and v0.1 dogfooding (`std-api-wave5`)
- [ ] Parked #9 perf/opacity workarounds (after parallel kernel-perf session lands)

## Resume
Once the parallel kernel-perf session lands on `master`, revisit #9 in [std-api-cleanup-plan.md](../docs/library/std-api-cleanup-plan.md) and burn down remaining Rule U legacy entries as modules are touched.

## Handoff
Branch `std-api-wave5` completes all 5 Wave 5 items on top of `48f9dc4` with full CI verification. Only parked #9 perf/opacity items and incremental Rule U burn-down remain.
