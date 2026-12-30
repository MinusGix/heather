# Standard Library Public-API Cleanup Plan

Status: **Complete** (Wave 1 landed on `master` at `ff14622`; Wave 2 at `72f579e`; Wave 3 at `2962f38`; Wave 4 at `48f9dc4`; Wave 5 at `365bbec`; Wave 6 at `8f47c22`; linear `Op::Digit` / `WordOp` + `swiss/ctrl` retirement + CI sweep at `eacf50f`. Ongoing follow-ups continue in [std-ergonomics-checklist.md](std-ergonomics-checklist.md)).
Scope: All 17 `lib/std/` areas plus `std/core`, `std/num/{nat,creal*}`, `std/float/*`, `std/word`, facades, `test theorem`, and targeted elaborator/core ergonomic fixes.
Guardrails: Keep genuine mathematical theorems; keep `scripts/test` and `heather fmt --check lib` green at every commit.

---

## Wave 1 — Completed (`origin/master` at `ff14622`)

- **Linear / Order / Finite / Number / Algebra**: exported `linear::diagonal`, hoisted `Semiring`/`Field` laws, hosted `Short<Mod(n)>` in `number::modular`, added `Exact`/`Short`/`Setoid` instances, retired duplicates and `Mod::eq_dec`.
- **Graph / Analysis / Topology / Category / Codata**: un-detached `CReal` instances in `analysis`, fixed `()` instances and `Bind` collision, added `ITree` `Setoid`/`Preorder`, dropped leaked tactic export and dead `c*` lemmas.
- **Text / Parse / Crypto**: added & exported `text::order`, added `Char`/`String` `Setoid`/`Exact`, weakened `edit_distance` to `DecEq`, retired dead literal classes and `Sha2`/`Parser` globals.
- **Cost / World / Memory / Sys**: fixed `Asked` collision (`File::Asked`), retired `File::of` via `Result::map`, namespaced `Error::says_*` and `Spot::*`, exported `sys/machine`, modernized `laid.hthr`, hoisted `Option::{or_assoc,none_of_or,some_of_or}` and `Result::{ok_inj,err_inj,ok_ne_err}` to `core/option_result.hthr`.
- **Data**: moved 44 smoke tests out of `lib/std/data.hthr` into `lib/std/data/smoke.hthr`, un-detached `bitvec::{bitwise,facts,single,sresize}`, `lanes::{apart,parts}`, and `list::forall2`, namespaced colliding `array_dense::{Exact,Correct}` under `DataNatMap` (later renamed to `NatTrie` in Wave 3), deleted `data/hash/smaller.hthr`, added `Exact<Interval>`, retired hand-rolled `Nat::add` and 1-op wrappers.
- **Regression lints** (`crates/k1-cli/tests/front_door.rs`): added `instance_modules_are_exported`, `no_trivial_alias_wrappers`, and `no_unit_arg_types_or_instances`.

---

## Elaborator Answer on #2: Default Universe Polymorphism for Classes

Minus asked whether making class/type parameters universe-polymorphic by default is intricate in `crates/elab-v2-arena`.

**Key finding:** Bare `<A>` is **already universe-polymorphic (`Sort(u)`) by default across every declaration kind** in `crates/elab-v2-arena` — including `class`, `struct`, `inductive`, `coinductive`, `instance`, `inst fn`, `fn`, `theorem`, `axiom`, and `namespace`/`section` (`crates/syntax-v2/src/parser/binder.rs:83-98`, `crates/elab-v2-arena/src/levels.rs:39-88`, `nominal/family.rs:519,743-752,861-864`).
- `Setoid<A>`, `Preorder<A>`, `PartialOrder<A: Setoid>`, `Order<A: Setoid>`, `Monoid`, `Ring`, and `OrderedRing` **already elaborate to `A: Sort(u0)` (`univ_params = 1`)** today (`Setoid::statements → Setoid<Sort>` already works at `u0 = 1`).
- `Preorder1<A: Sort(1)>` in `lib/std/topology/locale/frame.hthr` was a K0 leftover; Wave 3 replaced it with `Relation::Preorder<A>(le)` and added carrier-polymorphic `Setoid`/`Preorder`/`PartialOrder` directly for `Omega` and `Opens<X: Type>`.

**Why `Path<S, V>`, `Memory<A, C>`, `CoTree`, and `HSetoid` still hit a wall:**
- The wall is **not** `A: Type` — it is that `Setoid::same: A → A → Sort` has a fixed `Sort(0)` relation codomain, and K1 is predicative (no impredicative `Prop`) and non-cumulative.
- A relation like `Memory::Agrees<A, C>` (`∀ x: A, ...`) lives in `Sort(max(u0, u1))`, so `instance<A, C> Setoid<Memory<A, C>>` silently collapses `A, C` to `Sort(0)`.
- Then a real printer bug (`crates/elab-v2-arena/src/print/notation.rs:157-164` & `print/format_str.rs:426`, which ignored universe args when matching `Global(id, _)`) printed `m ≈ n` on polymorphic `Memory<Sort(u0), Sort(u1)>` theorems, which then failed `read_back` (fixed in Wave 2 at `671ffde`).

**Why we should NOT make `Setoid`/`Preorder` 2-universe (`Setoid.[u, v]`) by default:**
- Carrier level `u` is uniquely determined by `A`, so 1-universe carrier polymorphism is cheap. Relation level `v` in `A → A → Sort(v)` is *not* determined by `A`:
  1. `crates/elab-v2-arena/src/declared.rs:275-279` only resolves `arity 0 | 1` operator classes and silently skips 2-universe classes.
  2. `<A: Setoid>` (`bounds.rs:269-284`) leaves `v` unsolved everywhere unless auto-generalized from arbitrary holes, leaking `Setoid.[u0, u1]` into printed signatures.
  3. Tactics (`tactics/ground.rs:1249`, `ordered.rs:558`, `facts.rs:608`, `grind.rs:121`, `calc.rs:462`) assume single-level or level-0 helper instantiation.
  4. `Setoid.[u, v]` at `v = 1` hits `Sort(2)` and quantifying over it breaches `the_library_needs_no_sort_3` (`crates/k1-cli/tests/universes.rs:97-108`).

**Recommended path for #2:**
- Keep `<A>` defaulting to `Sort(u)` for carriers and explicit `<A: Type>` opt-outs for operationally small classes (`world`, `cost`, `DecEq`) to avoid proof-narrowing rechecks and kernel DAG-copying (`crates/k1/src/expr.rs:291-308`).
- Fix `print/notation.rs` + `print/format_str.rs` so monomorphic instances never pretty-print polymorphic terms (done in `671ffde`).
- Use existing carrier-polymorphic `Preorder`/`PartialOrder`/`Setoid` directly for `Sort(1)` carriers whose relations land in `Sort(0)` (done for `Omega` and `Opens<X: Type>` in `b8ae76a`).
- Settle theorem statement universes before checking proofs, support `<A: Type + Class>`, and infer inductive/coinductive result sorts (done in Wave 5 at `55165d5`).

---

## Master Checklist (Waves 2–5)

### 1. Order Unification (`std::algebra::order` / `std::order` / `std::finite`)
- [x] **1a. Retire `lib/std/data/vec/sorting.hthr`** (`18079f9`): added key-based `SortedBy`, `List::insert_by`, `List::sort_by`, and theorems in `lib/std/order/sorted.hthr`; migrated sole consumer `lib/std/sys/regalloc.hthr`; deleted `data/vec/sorting.hthr`; pruned unused `Relation::TotalPreorder` (kept `Relation::{Preorder,PartialOrder,LinearOrder}`, all actively used).
- [x] **1b. Relocate `Compare`, standard `Order`/`Compare` instances, and `Sorted` out of `std::finite`** (`18079f9`, `72f579e`): moved `finite/{compare,orders,sorted}` → `order/{compare,orders,sorted}` (keeping 1-line `export import` shims in `std::finite`, exporting from `std::order`, updating `bitvec/order.hthr` for cycle-free layering). Fixed `Compare::{le_test,eq_test}` and `Int::compare` to reuse canonical `Decide` fields directly, and added `Pair::eq_decide`.
- [x] **1c. Primitive `Max` + `Min` unified with `JoinSemilattice` / `MeetSemilattice`** (`18079f9`, `802cc11`): relaxed `Max<A: PartialOrder>` and added `Min<A: PartialOrder>` in `std::order::core`; added `Max::{of,le_left,le_right,le}` and `Min::{of,le_left,le_right,le}` generic entry points (`802cc11`), `Min::of_abs` (`algebra/bound.hthr`), `CReal::{max,min}` (`num/creal/approx.hthr`), `Max`/`Min` for `ℕ`/`Int`/`Dyadic`; unified via blanket `PartialOrder + Max/Min → Join/MeetSemilattice`; moved `FinSet` semilattice/bottom instances into `std/finite/set.hthr` to break the `std::order → std::finite` dependency.
- [x] **1d. Move `Nat::iterate` out of `lib/std/order/fixpoint.hthr`** (`f13963f`): moved `Nat::iterate` into lightweight `lib/std/num/iterate.hthr` (no `nat.hthr` edits and no `facts.hthr` `omega` rule leakage), re-exported from `lib/std/num/numbers.hthr` and `lib/std/order/fixpoint.hthr`.
- [x] **1e. Canonicalize `Preorder`/`PartialOrder`/`Order` home** (`bee07f6`): moved `Preorder`, `PartialOrder`, `Monotone`, `Order`, `Max`, and `Min` into `lib/std/order/core.hthr` (depending only on `std::core::relation::{setoid,laws}` and `std::core::bool`, severing the spurious `order → ring` dependency), exported from `std::order`, kept `lib/std/algebra/order.hthr` as a compatibility re-export, updated internal `lib/std/` importers (adding explicit `import std::algebra::ring;` to `std/finite/multiset.hthr`), and pointed `crates/elab-v2-arena/src/tactics/{ordered.rs:21,calc.rs:442}` at `std::order::core`.

### 2. Universe-Polymorphic `Setoid` / `Preorder` / `PartialOrder` & Ergonomics
- [x] **2a. Fix `print`/`read_back` universe-arg matching** (`671ffde`): updated `crates/elab-v2-arena/src/print/{mod,expr,notation,format_str}.rs` and `levels.rs` to preserve instance universe parameters when building notation/claim patterns and match universe arguments so monomorphic `Sort(0)` instances never print `≈` on polymorphic `Sort(u)` declarations; added regression test `monomorphic_instance_does_not_print_polymorphic_notation`.
- [x] **2b. Re-enable `Setoid` on `Path`/`Memory` & modernize `Omega`/`Opens<X>`** (`18b33ce`, `b8ae76a`): added `Setoid<Path<S: Type, V: Type>>` and `Setoid<Memory<A: Type, C: Type>>`, replaced K0 `Preorder1` in `topology/locale/` with `Relation::Preorder<A>(le)`, and added carrier-polymorphic `Setoid`/`Preorder`/`PartialOrder` for `Omega` and `Opens<X: Type>` (staying within `Sort(2)` for `the_library_needs_no_sort_3`).
- [x] **2c. Elaborator universe-polymorphism ergonomics** (`55165d5`): settled theorem statement universes before checking proofs (with `Levels::generation` invalidation in `bars.rs`/`kept.rs` and header-generic slot preference in `levels.rs`/`retry.rs`), added `<A: Type + Class>` syntax, inferred inductive/coinductive result sorts, generalized core logic (`Not`/`Exists`/`eq_subst_{l,r}`) and sketch predicates to `Sort(u)`, added `.[u]`/`Sort(u)` support to `lib/k1`, and added 7 regression tests in `crates/elab-v2-arena/tests/universe_poly.rs`. *(Kernel-side `Fuel::levels` level-free subterm skipping remains tracked with perf work.)*

### 3. `std::data` Umbrella & Global Pollution
- [x] **3a. Delete dead `lib/std/data/tier2.hthr`** (`498c389`): deleted (0 importers) and removed its 2 entries in `crates/k1-cli/tests/unfinished/std.txt`.
- [x] **3b. De-pollute `lib/std/data.hthr`** (`498c389`): removed `store::copy`, `store::graph`, `tree::tree` from the umbrella (adding explicit imports in `lib/std/data/smoke.hthr`); wrapped `store/copy.hthr` in `namespace StoreCopy`; renamed `tree/tree.hthr::Tree` → `BinTree`.
- [x] **3c. Consolidate duplicate helpers** (`81be11b`, `028749d`):
  - Unified `list/written.hthr::stored` onto `List::put_window` (`81be11b`).
  - Folded `DataReflects` (`list/list.hthr`, `list/mem.hthr`, `list/equal.hthr`, `set/dec.hthr`) onto core `Reflects` and retired `set_any_append` → `List::any_append` (`028749d`).
  - Retired `map_option` → `Option::map`, `or_pad` → `Option::unwrap_or`, and `index_sub`/`index_sub_zero`/`index_sub_is`/`SegTree::index_sub_eq`/`List::drop_known` → `-` + `len_drop` (`028749d`).
- [x] **3d. Disambiguate `Buffer` & legacy `Data` prefixes** (`81be11b`, `ccc22ae`):
  - Renamed colliding `std::memory::buffer::Buffer<A, n>` → `BoundedBuffer<A, n>` (`81be11b`).
  - Cleaned `hash/slot_map.hthr` (deleted duplicate list/eq wrappers, privatized proof internals, namespaced `SlotEntry::*`/`SlotMap::*` computational helpers and 7 contract types `Valid`/`SameRead`/`RemoveFrame`/`FreeAt`/`Allocation`/`AllocFrame`/`PoolStep`) and `store/store.hthr` (renamed unused `SlotMap::size` → `SlotMap::capacity`, privatized internals) (`ccc22ae`).
  - Renamed `DataNatMap` → `NatTrie` across 15 files (leaving Rust-hooked `lib/std/tactic/core/support.hthr::NatMap` intact) (`ccc22ae`).

### 4. `SInt(n)` First-Class Numeric Type & `BitVec` Algebra/Order
- [x] **4a. Move `BitVec` `Order`/`Compare` out of `lib/std/finite/orders.hthr` into `lib/std/data/bitvec/order.hthr`** (`a4a801e`, `18079f9`): moved `Order::along`, `Compare::{along,testing}`, `Order::of_lt`, `Int::compare` into `order/compare.hthr` (with `finite/compare` shim) and `BitVec::{order,compare}` into `data/bitvec/order.hthr` (re-exported by `order/orders.hthr`).
- [x] **4b. Make `SInt(n)` first-class (`lib/std/data/bitvec/sint.hthr`)** (`a4a801e`, `802cc11`, `b9a2bf8`): added `i8`/`i16`/`i32`/`i64` aliases, `Operator::{Add,Sub,Mul,Neg,Div,Rem,Bits,Shift,Order,Literal(Some(pow(2, n)))}`, `CommRing<SInt(n)>` (dropping duplicate `SInt::setoid`), `DecEq<SInt(n)>`, `SInt::eq_decide`, `Order<SInt(n)>`, `Compare<SInt(n)>`, `Show<SInt(n)>` (`2f0b92d`), and exported `std::data::bitvec::sint` from `lib/std/std.hthr` (`b9a2bf8`, keeping `std::word` lightweight).
- [x] **4c. Retire `bv_limit` & fold `namespace Word` into `BitVec`** (`a4bb3eb`): removed `bv_limit` and `bv_limit_step` from `lib/std/data/bitvec/nat.hthr` (migrating all 417 `bv_limit(...)` calls to `2 ^ ...` and `bv_limit_step` to `pow_two_succ_add` across `lib/` and `examples/compiler-sketch/sketch.hthr`), and folded `namespace Word` in `lib/std/data/bitvec/facts.hthr` and `lib/std/number/words.hthr` into `namespace BitVec` (updating `omega` registrations, callers, and the 2 Rust lookups in `condition.rs:77` & `tactics/facts.rs:398`).

### 5. Systemic C-Prefix Namespace Passes
Ordered by impact-to-churn ratio (via `scripts/prefixes`):
- [x] **5a. `lib/std/number`** (`d28113c`): namespaced `Montgomery`, `Barrett`, `Chinese`, `Mod::order`, `gcd::*`, `lcm::*`, `bezout::*`, `least_factor::*`, `subtract_once::*`, `sieve::*` (`scripts/prefixes --least 3`: 0 names in 0 files).
- [x] **5b. `lib/std/category`** (`d28113c`): namespaced `Iso`, `Path`, `Groupoid`, `Adjunction`, `HomAdj`, `Cone`, `Terminal`, `Product`, `TripleProduct`, `Initial`, `Coproduct`, `Equalizer`, `IsPullback`, `EMAlgebra`, `Monad`, `Kleisli`, `OptionMonad`, `ListMonad`, `HSetoid`, `NatCat` (`scripts/prefixes --least 3`: 0 names in 0 files).
- [x] **5c. `lib/std/cost/native`** (`0ae960d`): sub-namespaced `Native::{Known,Note,Program,Fit,InsertionSort,UpTo}` across 15 files (`scripts/prefixes --least 4`: 0 hits across all 32 owned files; only 4 `place_*` remain in `lower_bound.hthr`).
- [x] **5d. `lib/std/text`** (`0ae960d`, `18b33ce`, `52ac17c`, `2f0b92d`):
  - Namespaced `text/decimal.hthr` (`decimal::*`, `digit::*`) and `text.hthr` (`Literal::*`) (`0ae960d`).
  - Added `Show<Char>`, `Show<String>` (`18b33ce`), and `Show<Int>`, `Show<SInt>`, `Show<Rat>` (`2f0b92d`) in `lib/std/text/show.hthr` (exported from `std/text.hthr`).
  - Namespaced `lines.hthr` (`Line::*`, `List::window_parts`), `number_in.hthr` (`NumberIn::*`), `search.hthr` (`LineSearch::*`, updating `lib/native/text.hthr`), `regex/bytes.hthr` (`ByteTable::*`, privatized `place_*`), and resolved colliding `Marks` → `Marked::State` and `Open` → `Pattern::Open` (`52ac17c`; `scripts/prefixes --least 3 lib/std/text`: 0 names in 0 files).
- [x] **5e. `lib/std/core` & `lib/std/data/bitvec` remaining islands** (`89d85d6`, `4fa9da2`, `b72d642`, `62ce7a0`):
  - Namespaced `fin_*` → `DataFin::*`, `perm_*/picks_*` → `Perm::*/Picks::*` (`89d85d6`), `squash_*` → `Squash::*` (`b72d642`), and `decide_*` → `Decide::*` (retiring `decide`/`decide_bit` shims across 32 files, `62ce7a0`).
  - Privatized internal `bitvec/*` helpers and namespaced signed ops under `BitVec::*` (`4fa9da2`).

### 6. Unify `std::data::set/*` onto `Setoid` / `PartialOrder` / `DecSet`
- [x] **6a. `lib/std/data/set/bitset.hthr`** (`498c389`): added `Setoid`, `PartialOrder`, `JoinSemilattice`, `MeetSemilattice`, `OrderBottom`, `DecSet<BitSet, ℕ>`, `SetUnion`, `SetInter`, `SetMinus`, `SetInsert`.
- [x] **6b. `lib/std/data/set/span.hthr`** (`498c389`): promoted `Span::{dec_set,union_law,inter_law,minus_law}` to `inst fn`; added `Setoid<SpanSet>`, `PartialOrder<SpanSet>`, `Decide<a <= b>`, `JoinSemilattice`, `MeetSemilattice`, `OrderBottom`.
- [x] **6c. `lib/std/data/set/sparse.hthr`** (`498c389`): added `Setoid<SparseSet>`, `PartialOrder<SparseSet>`, `OrderBottom`.
- [x] **6d. `lib/std/data/set/tree_finite.hthr`** (`498c389`): added `Setoid<SetTree<A>>`, `PartialOrder<SetTree<A>>`, `JoinSemilattice`, `OrderBottom` for `<A: Type>` (plus `DecSet`/`SetUnion` for `<A: DecEq>`).
- [x] **6e. `lib/std/data/set/{dec,finite,list_setoid}.hthr`** (`498c389`): promoted `list_dec_set`/`list_set_reflects`/`list_set_union` to `inst fn`; added named `DecSet::*` and `FiniteSets::*` builders and `List::member_setoid` / `List::member_partial_order` (preserving `Forall2`'s global `Setoid<List<A>>`).

### 7. Cross-Cutting Deduplication & Detached Single-Instance Modules
- [x] **7a. `Reciprocal::by_mul`** (`a4a801e`): delegated `lib/std/data/bitvec/reciprocal.hthr` to `std::number::reciprocal::div_by_multiplying`, deleting 9 legacy helpers.
- [x] **7b. `List::prod`** (`d28113c`): moved `List::sum_perm` + `CommSemiring::product_monoid` to `data/list/sum.hthr`, added `List::prod`, `prod_append`, `prod_map`, `prod_congr`, `prod_perm`, `prod_scale`; retired `Nat::product` and `Mod::product`; simplified `FinSet::prod`.
- [x] **7c. `Semiring::fast_pow`** (`81be11b`): unified `Mod::fast_pow` (`number/modular.hthr`) and `Matrix::fast_pow` (`linear/power.hthr`) into `lib/std/number/fast_pow.hthr` (passes small-kernel check with 0 unfinished entries; retired `Matrix::fast_pow_eq` from `unfinished/std.txt`).
- [x] **7d. `Remembers<Growing>`** (`81be11b`): privatized 59 colliding internal helpers in `lib/std/memory/memory/growing/right.hthr`, split `growing.hthr` → `growing/core.hthr` + facade exporting `core` & `right`, updated `unfinished/std.txt`.
- [x] **7e. `Short<Rat>`** (`f13963f`): extracted lightweight `lib/std/num/gcd.hthr` and `lib/std/num/rat/short.hthr` (0 unfinished entries under `mathematics_in_the_small_kernel`, no edits to `nat.hthr` or `creal*`), re-exported from `lib/std/num/rat.hthr`, slimmed `lib/std/number/{gcd,fractions}.hthr`, and dropped redundant `import std::number::fractions` in `linear/solve.hthr` and `crates/k1-cli/tests/matrices.rs`.

### 8. Modernize Split-Brain `analysis/calculus` & `topology/locale`
- [x] **8a. `lib/std/analysis/calculus/ftc.hthr`** (`0fb5616`): replaced `real::complete` re-export with `real::field`, rewrote `EmbedsClose`, `integral_in_creal`, `Rat::embeds_close`, and `Rat::integral` using `SeqConverges` + `CauchyComplete<CReal>`.
- [x] **8b. `lib/std/analysis/calculus/taylor.hthr`** (`0fb5616`): moved floating-point `Series`/`exp_series` tail bounds into `lib/std/analysis/functions/series_tail.hthr` (exported from `analysis/functions.hthr`), dropped `std::float` import.
- [x] **8c. `lib/std/topology/locale/real_point.hthr`** (`0fb5616`): switched to `std::num::creal::approx` (`OrderedField<CReal>`, `Archimedean<CReal>`, `<`/`≈`/`-` operators, `by linarith`); updated `topology/locale.hthr`.
- [x] **8d. `lib/std/topology/locale/frame.hthr`** (`0fb5616`, `b8ae76a`): refactored `LocaleFrame` to diamond-free 3-parent `extends Relation::Preorder<A>(le) as preorder, FiniteMeets<A>(le, meet) as finite, SupLattice<A>(le, sup) as lattice`, retiring `Preorder1`, `LocaleFrame::finite`, and `LocaleFrame::lattice`.

### 9. Perf / Opacity Workarounds — **COMPLETED (Wave 6)**
- [x] `lib/std/parse/reader.hthr`: fixed root cause in `crates/elab-v2-arena/src/instance.rs` (surface-head `expose` indexing for non-type value args and transparent `Var`-reducing `Sort` marker wrappers, with peel + WHNF fallback), promoting `Reader::{recognize, fail, separated, exact}` to `inst fn` while preserving `Refl()` parsing on `examples/compiler-sketch/parse_numbers.hthr`.
- [x] `lib/std/data/hash/swiss/ctrl.hthr`: deleted `prepend_bits` (`→ BitVec::concat`), `uncons_bv`/`split_bits` (`→ BitVec::truncate`), and `zero8()` (`→ BitVec::zero`); privatized internal `k1` call-by-name helpers (`HalfStep`, `half_step`, `bv_of_nat_fast`, `bv_weighted`, `u8_128`, `u8_127`, `byte_u8`, `set_byte_u8`) pending optional `k1-arena` linear `Op::Digit` support (`issues/small-kernel-doubles-its-work-with-each-bit.md`).
- [x] `lib/std/crypto/{sha2,sha2_stream,aes,gcm,ghash}.hthr`: dropped leaked `digest` and `ShortSpec`/`LongSpec`/`end` opacity parameters (`Sha2Feed::finish(p: Sha2, f: Sha2Feed)` + direct `pad256`/`pad_short`/`pad_long`/`hash_short`/`hash_long`, keeping `Sha2` `Refl()`-computable via `same_calls`), moved big-endian codecs to `lib/std/data/bytes.hthr` (`Bytes::{write_be,be_value,read_be}`) and `pieces` to `lib/std/data/list/window.hthr` (`List::pieces*`), added `Poly2::field` + real `Aes::field → @Field(u8, Aes::ring)`, renamed `Gcm::field` → `Gcm::ring`, and tightened `front_door` `sha2_stream.hthr` Rule U cap (`14` → `9`).

### 10. Implicits & Ergonomic Polish
- [x] **10a. `Option::none_ne_some` & `Option::some_inj`** (`6275ad8`): switched `lib/std/core/option.hthr` to `Option::some_inj<A>({ a, b: A }, p)` and `Option::none_ne_some<A, T>({ a: A }, p)` (leading `<A, T>` verified against `k1_in_k1::core_in_order`), updated 239 files (~1,100 calls), and retired the 64-caller `none_or_some` shim in `lib/std/memory/heap/blocks.hthr`.
- [x] **10b. High-impact `_`-spam implicits & Rule U lint**:
  - [x] `Bool::{and_true_iff,or_true_iff,and_true_split,and_false_split,or_true_split,or_false_split}` and `BitVec::{ext_bit_at,to_nat_inj}` across 191 files (`3e3711c`; `k1_in_k1::core_in_order` green).
  - [x] `Condition::{also_left,also_right,unless_left,unless_right,also_fails}` (`d957d80`, updating `crates/elab-v2-arena/src/condition.rs:543,546` to `library_call(..., true)` and removing 46 `(_, _, ...)` sites across 12 files).
  - [x] 14 high-churn `List`/`Perm` lemmas across 165 files (`de1adf4`: `cons_inj`, `cong_cons`, `nil_ne_cons`, `cons_ne_nil`, `mem_append_{l,r}`, `nth_mem`, `nth_some_below`, `nth_map_some`, `at_of_nth`, `length_replace`, `perm_sym`, `perm_mem`, `List::has_iff_mem`, plus retiring dead `cons_eq`).
  - [x] Retired unit-arg `Num{Iff,And,Or}` (`std/num/sub_repr.hthr`), dropped `()` on `std/num/nat.hthr`'s last 4 `calc` instances, and resolved `Nat::apart` collision (`Line::gap`) (`57ec5db`).
  - [x] `Bool::{not_true_split,not_false_split,eq_false_of_not_true,eq_true_of_not_false}` with implicit `b` and retired 4 std duplicates (`7d871b0`, curried for `k1_in_k1` in `8a8fb01`); retired `map_eq` → `cong_fn` (`0f7e7ad`); top 12 `lib/std/num/nat.hthr` lemmas made implicit (`02dd332`); dropped `()` on `std/num/creal.hthr` and removed final `creal` allowlists in `front_door.rs` (`b0a59b7`, `fbc6512`).
  - [x] Added **Rule U** (`no_new_inferable_explicit_params` ratchet in `crates/k1-cli/tests/front_door.rs`, `fbc6512`, tightened in `7355ca4`, `7fd523f`, and Wave 6): blocks new public `lib/std` theorems with equality-inferable explicit parameters while excluding `Refl()`-unfolding witnesses and `by omega`-discharged `<`/`<=` bounds.
- [x] **10c. Remaining polish**:
  - [x] `std/parse` ergonomics (`18b33ce`): `Parser::exact`, `Parser::separated_only`, non-`inst` `Reader::{exact,separated}` (promoted to `inst fn` in Wave 6), and `parse` implicits.
  - [x] Dropped `()` on all legacy `inst fn`s in `std/{core,algebra,num/nat,num/creal,float}` (`d957d80`, `57ec5db`, `b0a59b7`, `bef84dc`), emptying `front_door::no_unit_arg_types_or_instances`'s allowlist (`fbc6512`).
  - [x] Hoisted generic `List` lemmas out of `lib/std/world/text.hthr` into `lib/std/data/list/{facts,loop}.hthr` and retired `len_rest` (`028749d`).
  - [x] Added `Vector`/`Matrix` `Neg`, `Ring<Matrix<K, n, n>>`, and left scalar `as *` multiplication (`b8ae76a`).
  - [x] Renamed `lib/std/sys/machine/vector_path.hthr` → `array_path.hthr` (`Path::in_array*`, `Apart::in_array`), retired `lib/std/cost/run.hthr`, and aligned `cost/growing_vector.hthr::Vec::new()` (`ccc22ae`).
  - [x] Aligned `HashMap::new()` with `Vec::new()` and retired pre-`if x: _` shims (`Bool::if_*`, `Condition::{on,off}`) in `lib/std/memory/lists.hthr` (`140c8bf`).
  - [x] Verified `Ring::of_nat as ↑` already works natively via `Semiring::of_nat as 2` + `crates/elab-v2-arena/src/cast.rs:148` (`crates/k1-cli/tests/casts.hthr:35`).

### 11. Wave 5 — `test theorem`, `creal`/`float`, Facades & v0.1 Dogfooding (`365bbec`)
- [x] **11a. Ephemeral `test theorem` modifier** (`2c57c9d`, `2f0b92d`, `352590c`): implemented check-only `test theorem` across parser/elaborator/modules/cache/CLI/LSP/refactor (elaborated when checking a file directly, skipped on import, omitted from module interface) and piloted on **70 inline examples** across 23 modules (`world/error`, `text/show`, `algebra`, `float`, `linear/{matrix,inverse,power}`, `graph/shortest`, `crypto/{aes,gcm}`, `data/bitvec/polynomial`, `number/rsa`, `cost/{euclid,growing_vector,growth,kruskal,lower_bound,merge_sort,recurrence,union_find}`, `data/map/examples`, `data/uf/{,cc/}examples`), privatizing 29 example helper `fn`s + 1 `struct` and trimming `crates/k1-cli/tests/unfinished/{std,cost}.txt` (now 644 / 15).
- [x] **11b. `creal*` & `float/*` modernization** (`b0a59b7`, `bef84dc`, `3a72951`, `7fd523f`): converged with `origin/master`'s transparent `OrderedField<CReal>` in `std::num::creal`, deleted `creal/field.hthr`, placed `CReal::{max,min}` in `creal/approx.hthr` (exported by both `std::num` and `std::analysis`), kept zero-`()` defs/instances, `OrderedRing`/`Max`/`Min`/`Decide` on `Dyadic` (tightening `dyadic.hthr` Rule U cap `7` → `3`), and `Setoid`/`Order`/`DecEq`/`Operator::Neg` on `Finite`/`Float`.
- [x] **11c. Facade cleanup & silent glob-drop elimination** (`7355ca4`, `802cc11`, `b9a2bf8`): moved inline smoke tests out of `std/num.hthr` → `num/smoke.hthr`, `std/tactic/base.hthr` → `tactic/base_smoke.hthr`, and `std/tactic/engines.hthr` → `tactic/engines_smoke.hthr`; exported `std::order::orders` in `std::std` and `std::core::relation::setoid` in `std::core`; resolved all 6 top-level silent glob-drop collisions leaving **0 dropped names** across top-level facades.
- [x] **11d. v0.1 facade dogfooding suite** (`802cc11`, `b9a2bf8`, `7fd523f`): added `crates/k1-cli/tests/dogfood.rs` (`dogfood_core_data.hthr`, `dogfood_linear_float.hthr`) and `examples/first-steps/records_and_sets.hthr`.

### 12. Wave 6 — Elaborator Perf (`std::word` + `sint`), `Nat::max`/`Nat::min`, & `#9` Cleanups (`8f47c22`)
- [x] **12a. Elaborator operator/`Decide`/trie perf fixes & `std::word` exporting `sint` without splitting `sint.hthr`**:
  - Fixed minimal `Question.params` & non-retryable `Answer::Rejected` (`ask.rs`), lazy `format_local` in `has_room` (`operators.rs`), `Head::Fst(pkg)` indexing for `Sealed` projections (`instance.rs`, `linked.rs`), declaration-local ground `OpCache` + observation level canonicalization (`declared.rs`, `operators.rs`, `conversion.rs`), and surface-head `expose` indexing for non-type value args and transparent `Var`-reducing `Sort` markers (`instance.rs`, `module.rs`, `hydration.rs`).
  - Moved `export import std::data::bitvec::sint;` back from `lib/std/std.hthr` into `lib/std/word.hthr` with zero `sint.hthr` split (`ifs that ask it, 40`: `263,140` elab / `3,951` kernel — faster than even the pre-`sint` baseline).
- [x] **12b. Un-shadow `Nat::max` / `Nat::min`**: renamed `std::num::nat::{max, min}` → `Nat::{max, min}` in place across `nat.hthr`, Rust hooks (`condition.rs`, `kept.rs`), tests (`kept.rs`, `meanings.rs`, `dogfood_core_data.hthr`), `scripts/rattle-import/heather.py`, `docs/proof-guide.md`, and 98 `.hthr` files (436 sites), verifying dot-notation (`a.max(b)`) and zero shadowing of `Max`/`Min`.
- [x] **12c. Parked `#9` cleanups**: promoted `Reader::{recognize, fail, separated, exact}` to `inst fn` (`lib/std/parse/reader.hthr` + `crates/elab-v2-arena/tests/reader_instances.rs`), cleaned `std::crypto` (`Sha2Feed::finish(p: Sha2, f)`, `Bytes::{write_be,be_value,read_be}`, `List::pieces*`, `Poly2::field` / `Aes::field` / `Gcm::ring`), and cleaned `lib/std/data/hash/swiss/ctrl.hthr`.

### 13. Linear `Op::Digit` / `WordOp` & `swiss/ctrl` Retirement (`eacf50f`)
- [x] Extended `k1-arena` (`fast.rs`, `words.rs`, `value.rs`) to recognize tagged `HalfStep` `Op::Digit`, `OfNat` forms, and `mul`-based `ToNat`; switched `BitVec::digit` to `BitVec::HalfStep` and `BitVec::to_nat` to `Nat::of_bit(b) + ih * 2` (keeping `BitVec::of_nat` lazy at `BCons` for symbolic WHNF).
- [x] Deleted the ~96-line private `HalfStep`/`half_step`/`bv_of_nat_fast`/`bv_weighted` stack in `lib/std/data/hash/swiss/ctrl.hthr`, closed `issues/small-kernel-doubles-its-work-with-each-bit.md`, retired 195 proofs from `crates/k1-cli/tests/unfinished/std.txt` (`654 → 459`), and fixed convertible-alias `Use::Term` firing in `crates/elab-v2-arena/src/tactics/facts.rs`.



