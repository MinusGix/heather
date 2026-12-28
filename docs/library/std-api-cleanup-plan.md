# Standard Library Public-API Cleanup Plan

Status: **Active** (Wave 1 landed on `master` at `ff14622`; Wave 2+ tracked below).
Scope: All 17 `lib/std/` areas outside the numeric tower (`number`, `finite`, `linear`, `graph`, `analysis`, `topology`, `category`, `codata`, `order`, `text`, `parse`, `crypto`, `cost`, `memory`, `sys`, `world`, `data`), plus targeted elaborator/core ergonomic fixes.
Guardrails: Keep genuine mathematical theorems; avoid parallel-session hot files (`lib/std/num/creal*`, `lib/std/num/nat.hthr`, `lib/std/float/*`) until coordinated; keep `scripts/test` and `heather fmt --check lib` green at every commit.

---

## Wave 1 — Completed (`origin/master` at `ff14622`)

- **Linear / Order / Finite / Number / Algebra**: exported `linear::diagonal`, hoisted `Semiring`/`Field` laws, hosted `Short<Mod(n)>` in `number::modular`, added `Exact`/`Short`/`Setoid` instances, retired duplicates and `Mod::eq_dec`.
- **Graph / Analysis / Topology / Category / Codata**: un-detached `CReal` instances in `analysis`, fixed `()` instances and `Bind` collision, added `ITree` `Setoid`/`Preorder`, dropped leaked tactic export and dead `c*` lemmas.
- **Text / Parse / Crypto**: added & exported `text::order`, added `Char`/`String` `Setoid`/`Exact`, weakened `edit_distance` to `DecEq`, retired dead literal classes and `Sha2`/`Parser` globals.
- **Cost / World / Memory / Sys**: fixed `Asked` collision (`File::Asked`), retired `File::of` via `Result::map`, namespaced `Error::says_*` and `Spot::*`, exported `sys/machine`, modernized `laid.hthr`, hoisted `Option::{or_assoc,none_of_or,some_of_or}` and `Result::{ok_inj,err_inj,ok_ne_err}` to `core/option_result.hthr`.
- **Data**: moved 44 smoke tests out of `lib/std/data.hthr` into `lib/std/data/smoke.hthr`, un-detached `bitvec::{bitwise,facts,single,sresize}`, `lanes::{apart,parts}`, and `list::forall2`, namespaced colliding `array_dense::{Exact,Correct}` under `DataNatMap`, deleted `data/hash/smaller.hthr`, added `Exact<Interval>`, retired hand-rolled `Nat::add` and 1-op wrappers.
- **Regression lints** (`crates/k1-cli/tests/front_door.rs`): added `instance_modules_are_exported`, `no_trivial_alias_wrappers`, and `no_unit_arg_types_or_instances`.

---

## Elaborator Answer on #2: Default Universe Polymorphism for Classes

Minus asked whether making class/type parameters universe-polymorphic by default is intricate in `crates/elab-v2-arena`.

**Key finding:** Bare `<A>` is **already universe-polymorphic (`Sort(u)`) by default across every declaration kind** in `crates/elab-v2-arena` — including `class`, `struct`, `inductive`, `coinductive`, `instance`, `inst fn`, `fn`, `theorem`, `axiom`, and `namespace`/`section` (`crates/syntax-v2/src/parser/binder.rs:83-98`, `crates/elab-v2-arena/src/levels.rs:39-88`, `nominal/family.rs:519,743-752,861-864`).
- `Setoid<A>`, `Preorder<A>`, `PartialOrder<A: Setoid>`, `Order<A: Setoid>`, `Monoid`, `Ring`, and `OrderedRing` **already elaborate to `A: Sort(u0)` (`univ_params = 1`)** today (`Setoid::statements → Setoid<Sort>` already works at `u0 = 1`).
- `Preorder1<A: Sort(1)>` in `lib/std/topology/locale/frame.hthr` is a K0 leftover; `Preorder<A>` already accepts `Sort(1)` carriers whenever the relation lands in `Sort(0)`.

**Why `Path<S, V>`, `Memory<A, C>`, `CoTree`, and `HSetoid` still hit a wall:**
- The wall is **not** `A: Type` — it is that `Setoid::same: A → A → Sort` has a fixed `Sort(0)` relation codomain, and K1 is predicative (no impredicative `Prop`) and non-cumulative.
- A relation like `Memory::Agrees<A, C>` (`∀ x: A, ...`) lives in `Sort(max(u0, u1))`, so `instance<A, C> Setoid<Memory<A, C>>` silently collapses `A, C` to `Sort(0)`.
- Then a real printer bug (`crates/elab-v2-arena/src/print/notation.rs:157-164` & `print/format_str.rs:426`, which ignore universe args when matching `Global(id, _)`) prints `m ≈ n` on polymorphic `Memory<Sort(u0), Sort(u1)>` theorems, which then fail `read_back`.

**Why we should NOT make `Setoid`/`Preorder` 2-universe (`Setoid.[u, v]`) by default:**
- Carrier level `u` is uniquely determined by `A`, so 1-universe carrier polymorphism is cheap. Relation level `v` in `A → A → Sort(v)` is *not* determined by `A`:
  1. `crates/elab-v2-arena/src/declared.rs:275-279` only resolves `arity 0 | 1` operator classes and silently skips 2-universe classes.
  2. `<A: Setoid>` (`bounds.rs:269-284`) leaves `v` unsolved everywhere unless auto-generalized from arbitrary holes, leaking `Setoid.[u0, u1]` into printed signatures.
  3. Tactics (`tactics/ground.rs:1249`, `ordered.rs:558`, `facts.rs:608`, `grind.rs:121`, `calc.rs:462`) assume single-level or level-0 helper instantiation.
  4. `Setoid.[u, v]` at `v = 1` hits `Sort(2)` and quantifying over it breaches `the_library_needs_no_sort_3` (`crates/k1-cli/tests/universes.rs:97-108`).

**Recommended path for #2:**
- Keep `<A>` defaulting to `Sort(u)` for carriers and explicit `<A: Type>` opt-outs for operationally small classes (`world`, `cost`, `DecEq`) to avoid proof-narrowing rechecks and kernel DAG-copying (`crates/k1/src/expr.rs:291-308`).
- Fix `print/notation.rs` + `print/format_str.rs` so monomorphic instances never pretty-print polymorphic terms (unblocking safe `Setoid<Path<S: Type, V: Type>>` / `Setoid<Memory<A: Type, C: Type>>` or explicit higher-universe classes without breaking `read_back`).
- Use existing carrier-polymorphic `Preorder`/`PartialOrder`/`Setoid` directly for `Sort(1)` carriers whose relations land in `Sort(0)` (e.g., `Opens<X>`, `Omega`).
- Separately track settling statement universes before proof checking (resolves open-universe `match`/`rw` issues) and level-free subterm skipping in `k1::expr::Fuel::levels`.

---

## Master Checklist (Wave 2+)

### 1. Order Unification (`std::algebra::order` / `std::order` / `std::finite`)
- [x] **1a. Retire `lib/std/data/vec/sorting.hthr`** (`18079f9`): added key-based `SortedBy`, `List::insert_by`, `List::sort_by`, and theorems in `lib/std/order/sorted.hthr`; migrated sole consumer `lib/std/sys/regalloc.hthr`; deleted `data/vec/sorting.hthr`; pruned unused `Relation::TotalPreorder` (kept `Relation::{Preorder,PartialOrder,LinearOrder}`, all actively used).
- [x] **1b. Relocate `Compare`, standard `Order`/`Compare` instances, and `Sorted` out of `std::finite`** (`18079f9`): moved `finite/{compare,orders,sorted}` → `order/{compare,orders,sorted}` (keeping 1-line `export import` shims in `std::finite`, exporting from `std::order`, updating `bitvec/order.hthr` for cycle-free layering; `meanings.rs` & `objects.rs` green). Also fixed `Compare::{le_test,eq_test}` to return `A.le_decide`/`A.eq_decide` directly and gave `Pair::comparable` a dedicated `Pair::eq_decide` (`a4a801e`).
- [x] **1c. Primitive `Max` + `Min` unified with `JoinSemilattice` / `MeetSemilattice`** (`18079f9`): relaxed `Max<A: PartialOrder>` and added `Min<A: PartialOrder>` in `std::algebra::order`; added `Min::of_abs` (`algebra/bound.hthr`), `CReal::min` (`analysis/real/field.hthr`), `Max`/`Min` for `ℕ`/`Int`; unified via blanket `PartialOrder + Max/Min → Join/MeetSemilattice`; moved `FinSet` semilattice/bottom instances into `std/finite/set.hthr` to break the `std::order → std::finite` dependency.
- [ ] **1d. Move `Nat::iterate`** out of `lib/std/order/fixpoint.hthr` into `std/num` (`std/num/facts.hthr` or `std/num/nat.hthr` once numeric-tower session is clear); update its 2 callers (`fixpoint.hthr`, `galois.hthr`).
- [ ] **1e. Canonicalize `Preorder`/`PartialOrder`/`Order` home** (optional: if moved from `std::algebra::order` → `std::order`, update `crates/elab-v2-arena/src/tactics/{ordered.rs:21,calc.rs:442}` and re-export from `std::algebra::order`).

### 2. Universe-Polymorphic `Setoid` / `Preorder` / `PartialOrder`
- [x] **2a. Fix `print`/`read_back` universe-arg matching** (`671ffde`): updated `crates/elab-v2-arena/src/print/{mod,expr,notation,format_str}.rs` and `levels.rs` to preserve instance universe parameters when building notation/claim patterns and match universe arguments so monomorphic `Sort(0)` instances never print `≈` on polymorphic `Sort(u)` declarations; added regression test `monomorphic_instance_does_not_print_polymorphic_notation`.
- [x] **2b. Re-enable `Setoid` on `Path` and `Memory` (for `Type` carriers)** (`18b33ce`): added `instance<S: Type, V: Type> Setoid<Path<S, V>>` (`sys/machine/path.hthr`) and `instance<A: Type, C: Type> Setoid<Memory<A, C>>` (`sys/machine/memory.hthr`), verified with `std_reads_back`. *(Optional follow-on: audit `Opens<X>` / `Omega` in `topology` to use carrier-polymorphic `Preorder`/`Setoid` directly.)*
- [ ] **2c. Track follow-on elaborator/kernel improvements**: settle statement universes before checking proofs; skip level-free subterms in `crates/k1/src/expr.rs::Fuel::levels`.

### 3. `std::data` Umbrella & Global Pollution
- [x] **3a. Delete dead `lib/std/data/tier2.hthr`** (`498c389`): deleted (0 importers) and removed its 2 entries in `crates/k1-cli/tests/unfinished/std.txt`.
- [x] **3b. De-pollute `lib/std/data.hthr`** (`498c389`): removed `store::copy`, `store::graph`, `tree::tree` from the umbrella (adding explicit imports in `lib/std/data/smoke.hthr`); wrapped `store/copy.hthr` in `namespace StoreCopy`; renamed `tree/tree.hthr::Tree` → `BinTree`.
- [ ] **3c. Consolidate duplicate helpers**:
  - [x] Unify `list/written.hthr::stored` onto `List::put_window` (`81be11b`).
  - [ ] Fold `DataReflects` (`list/list.hthr:1562`, 3 files) onto `NatReflects`/`Decide`.
  - [ ] Replace `map_option` (13 files) → `Option::map`, `or_pad` (20 files) → `Option::unwrap_or`, `index_sub` (13 files) → `sub`/`-`.
- [ ] **3d. Disambiguate `Buffer` & legacy `Data` prefixes**:
  - [x] Rename colliding `std::memory::buffer::Buffer<A, n>` → `BoundedBuffer<A, n>` (`81be11b`).
  - [ ] Clean/namespace internal helpers in `hash/slot_map.hthr` and align `SlotMap::len` vs `store/store.hthr::SlotMap::size`. *(Note: `DataNatMap` cannot use bare `NatMap` without colliding with `std::tactic::sat`'s `NatMap<V> := ℕ → Option<V>` — pick a distinct name like `NatTrie` or namespace `sat::NatMap` first.)*

### 4. `SInt(n)` First-Class Numeric Type & `BitVec` Algebra/Order
- [x] **4a. Move `BitVec` `Order`/`Compare` out of `lib/std/finite/orders.hthr` into `lib/std/data/bitvec/order.hthr`** (`a4a801e`, `18079f9`): moved `Order::along`, `Compare::{along,testing}`, `Order::of_lt`, `Int::compare` into `order/compare.hthr` (with `finite/compare` shim) and `BitVec::{order,compare}` into `data/bitvec/order.hthr` (re-exported by `order/orders.hthr`).
- [x] **4b. Make `SInt(n)` first-class (`lib/std/data/bitvec/sint.hthr`)** (`a4a801e`): added `i8`/`i16`/`i32`/`i64` aliases, `Operator::{Add,Sub,Mul,Neg,Div,Rem,Bits,Shift,Order,Literal(Some(pow(2, n)))}`, `CommRing<SInt(n)>` (dropping duplicate `SInt::setoid`), `DecEq<SInt(n)>`, `SInt::eq_decide`, `Order<SInt(n)>`, and `Compare<SInt(n)>`.
- [ ] **4c. Optional follow-on**: retire `bv_limit` → `2 ^ n` (30 files, 290 hits) and reconcile `namespace Word` (`bitvec/facts.hthr`, updating 2 Rust hardcodes in `condition.rs:76` & `tactics/facts.rs:316`, plus `number/words.hthr`).

### 5. Systemic C-Prefix Namespace Passes
Ordered by impact-to-churn ratio (via `scripts/prefixes`):
- [x] **5a. `lib/std/number`** (`d28113c`): namespaced `Montgomery`, `Barrett`, `Chinese`, `Mod::order`, `gcd::*`, `lcm::*`, `bezout::*`, `least_factor::*`, `subtract_once::*`, `sieve::*` (`scripts/prefixes --least 3`: 0 names in 0 files).
- [x] **5b. `lib/std/category`** (`d28113c`): namespaced `Iso`, `Path`, `Groupoid`, `Adjunction`, `HomAdj`, `Cone`, `Terminal`, `Product`, `TripleProduct`, `Initial`, `Coproduct`, `Equalizer`, `IsPullback`, `EMAlgebra`, `Monad`, `Kleisli`, `OptionMonad`, `ListMonad`, `HSetoid`, `NatCat` (`scripts/prefixes --least 3`: 0 names in 0 files).
- [x] **5c. `lib/std/cost/native`** (`0ae960d`): sub-namespaced `Native::{Known,Note,Program,Fit,InsertionSort,UpTo}` across 15 files (`scripts/prefixes --least 4`: 0 hits across all 32 owned files; only 4 `place_*` remain in `lower_bound.hthr`).
- [ ] **5d. `lib/std/text`**:
  - [x] Namespaced `text/decimal.hthr` (`decimal::*`, `digit::*`) and `text.hthr` (`Literal::*`) (`0ae960d`; `scripts/prefixes --least 4 lib/std/text`: 0 names in 0 files).
  - [x] Added `Show<Char>` and `Show<String>` in `lib/std/text/show.hthr` (exported from `std/text.hthr`) (`18b33ce`).
  - [ ] Remaining small polish: `line_*` in `lines.hthr` (5 names), `number_in`/`search`/`regex/bytes`, colliding `Marks`/`Open`.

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
- [ ] **7e. `Short<Rat>`**: extract minimal `std/num/gcd.hthr` + `std/num/rat/short.hthr` (verified inside `mathematics` 100M-step small-kernel budget) and re-export from `std/num/rat.hthr` (or re-export `number/fractions` from `linear/short.hthr` if keeping `gcd` in `std/number`).

### 8. Modernize Split-Brain `analysis/calculus` & `topology/locale`
- [x] **8a. `lib/std/analysis/calculus/ftc.hthr`** (`0fb5616`): replaced `real::complete` re-export with `real::field`, rewrote `EmbedsClose`, `integral_in_creal`, `Rat::embeds_close`, and `Rat::integral` using `SeqConverges` + `CauchyComplete<CReal>`.
- [x] **8b. `lib/std/analysis/calculus/taylor.hthr`** (`0fb5616`): moved floating-point `Series`/`exp_series` tail bounds into `lib/std/analysis/functions/series_tail.hthr` (exported from `analysis/functions.hthr`), dropped `std::float` import.
- [x] **8c. `lib/std/topology/locale/real_point.hthr`** (`0fb5616`): switched to `std::num::creal::approx` (`OrderedField<CReal>`, `Archimedean<CReal>`, `<`/`≈`/`-` operators, `by linarith`); updated `topology/locale.hthr`.
- [x] **8d. `lib/std/topology/locale/frame.hthr`** (`0fb5616`): refactored `LocaleFrame` to diamond-free 3-parent `extends Preorder1<A>(le) as preorder, FiniteMeets<A>(le, meet) as finite, SupLattice<A>(le, sup) as lattice`, retiring `LocaleFrame::finite` and `LocaleFrame::lattice`.

### 9. Perf / Opacity Workarounds — **DEFERRED**
- [ ] *(Parked until the parallel kernel-perf session lands)*:
  - `lib/std/parse/reader.hthr`: `Reader` instance synthesis fuel cliff on `examples/compiler-sketch/parse_numbers.hthr:98`.
  - `lib/std/data/hash/swiss/ctrl.hthr`: parallel `bv_of_nat_fast` / `prepend_bits` / `split_bits`.
  - `lib/std/crypto/sha2_stream.hthr`: leaked `end`/`digest` opacity parameters; `Sha2` grab-bag (`pieces`/`be_bytes`); typed `CommRing`/`Field` for `Aes::field`/`Gcm::field`.

### 10. Implicits & Ergonomic Polish
- [x] **10a. `Option::none_ne_some` & `Option::some_inj`** (`6275ad8`): switched `lib/std/core/option.hthr` to `Option::some_inj<A>({ a, b: A }, p)` and `Option::none_ne_some<A, T>({ a: A }, p)` (leading `<A, T>` verified against `k1_in_k1::core_in_order`), updated 239 files (~1,100 calls), and retired the 64-caller `none_or_some` shim in `lib/std/memory/heap/blocks.hthr`.
- [ ] **10b. High-impact `_`-spam implicits**:
  - [x] `Bool::{and_true_iff,or_true_iff,and_true_split,and_false_split,or_true_split,or_false_split}` and `BitVec::{ext_bit_at,to_nat_inj}` across 191 files (`3e3711c`; `k1_in_k1::core_in_order` green).
  - [ ] Remaining `std/core`/`List` implicits (`List` `length_replace`, `at_nth`, `mem_append_{l,r}`, `nth_*`, `cong_cons`, `nil_ne_cons`/`cons_ne_nil`, `perm_sym`, `List::has_iff_mem`; `Condition::also_left` if updating `condition.rs:542` to `library_call(..., true)`).
  - [ ] *(Wait for parallel `float` & numeric-tower sessions)*: `Bool::{not_true_split,not_false_split}` (called by `lib/std/float/round/at.hthr:152`) and consolidating the 8+ `not_true` copies; retiring `map_eq` (`num/sub_repr.hthr:13`, 1,627 `_` calls), dropping `()` on `Num{Iff,And,Or}`, and adding implicits on `num/nat.hthr`.
- [ ] **10c. Remaining polish**:
  - [x] `std/parse` ergonomics (`18b33ce`): added `Parser::exact` (+ `exact_{only,reads,refuses}`), `Parser::separated_only`, non-`inst` `Reader::exact` and `Reader::separated`, and implicit proof params across `parse/{combinators,contracts,primitives,repetition,reader}.hthr`.
  - [ ] Retire pre-`if x: _` shims (`cost/run.hthr`, `memory/lists.hthr`), drop `()` on legacy `inst fn`s in `std/{core,algebra}` so `front_door`'s allowlist shrinks, move generic `List` lemmas out of `world/text`, align `HashMap::new` vs `Vec::new()`, add `Matrix`/`Vector` `Neg`/`Ring` + scalar mul, `Ring::of_nat as ↑`, rename `sys/machine/vector_path` → `array_path`, isolate inline example theorems.
