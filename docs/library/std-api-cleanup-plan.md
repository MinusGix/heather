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
- [ ] **1a. Retire `lib/std/data/vec/sorting.hthr`**: add key-based `List::sort_by` / `SortedBy`, migrate sole consumer `lib/std/sys/regalloc.hthr`, delete `data/vec/sorting.hthr`, prune unused `Relation::{PartialOrder,TotalPreorder}`.
- [ ] **1b. Relocate `Compare`, standard `Order`/`Compare` instances, and `Sorted`/`Increasing` out of `std::finite`**: move `finite/{compare,orders}` → `order/{compare,orders}` (preserving `Compare::testing` for native codegen; keep `meanings.rs` & `objects.rs` green) and list sorting out of `finite/{sorted,distinct}` → `data/list/sorted` (or `order/sorted`), keeping thin `export import` shims in `std::finite`.
- [ ] **1c. Primitive `Max` + `Min` unified with `JoinSemilattice` / `MeetSemilattice`**: relax `Max<A: PartialOrder>` + add `Min<A: PartialOrder>` in `std::order` (free of `std::finite::set`), move `FinSet` instances to `std/finite/set.hthr`, migrate `std/graph/flow.hthr` (sole external `JoinSemilattice` consumer).
- [ ] **1d. Move `Nat::iterate`** out of `lib/std/order/fixpoint.hthr` into `std/num` (`std/num/facts.hthr` or `std/num/nat.hthr` once numeric-tower session is clear); update its 2 callers (`fixpoint.hthr`, `galois.hthr`).
- [ ] **1e. Canonicalize `Preorder`/`PartialOrder`/`Order` home** (if moved from `std::algebra::order` → `std::order`, update `crates/elab-v2-arena/src/tactics/{ordered.rs:21,calc.rs:442}` and re-export from `std::algebra::order`).

### 2. Universe-Polymorphic `Setoid` / `Preorder` / `PartialOrder`
- [ ] **2a. Fix `print`/`read_back` universe-arg matching** (`crates/elab-v2-arena/src/print/notation.rs:157-164` & `print/format_str.rs:426`) so monomorphic `Sort(0)` instances don't print `≈` on polymorphic `Sort(u)` declarations.
- [ ] **2b. Re-enable `Setoid` on `Path`/`Memory` (for `Type` carriers)** once 2a lands, and audit `Opens<X>` / `Omega` (`topology`) to use carrier-polymorphic `Preorder`/`Setoid` directly.
- [ ] **2c. Track follow-on elaborator/kernel improvements**: settle statement universes before checking proofs; skip level-free subterms in `crates/k1/src/expr.rs::Fuel::levels`.

### 3. `std::data` Umbrella & Global Pollution
- [ ] **3a. Delete dead `lib/std/data/tier2.hthr`** (0 importers) and remove its 2 entries in `crates/k1-cli/tests/unfinished/std.txt:157-158`.
- [ ] **3b. De-pollute `lib/std/data.hthr`**: remove `store::copy`, `store::graph`, `tree::tree` from the umbrella (adding explicit imports in `lib/std/data/smoke.hthr`); namespace/`priv`-hide colliding globals in `store/copy.hthr` (`Table`, `Code`, `Stored`, `Bound`, `Rep`, `Copy`, `Slot`, etc.) and `store/graph.hthr` (`Key`, `Store`); rename `tree/tree.hthr::Tree` → `BinTree` (0 direct importers).
- [ ] **3c. Consolidate duplicate helpers**:
  - Fold `DataReflects` (`list/list.hthr:1562`, 3 files) onto `NatReflects`/`Decide`.
  - Unify `list/written.hthr::stored` (2 files) onto `List::put_window`.
  - Replace `map_option` (13 files) → `Option::map`, `or_pad` (20 files) → `Option::unwrap_or`, `index_sub` (13 files) → `sub`/`-`.
- [ ] **3d. Disambiguate `Buffer` & legacy `Data` prefixes**: rename 1-caller `std::memory::buffer::Buffer<A, n>` (bounded `len <= n`) to eliminate collision with 44-importer `std::data::list::buffer::Buffer(A, n)` (at least `n` items); rename `DataNatMap` → `NatMap` (15 files, 0 collisions); clean/namespace ~45 internal helpers in `hash/slot_map.hthr` and align `SlotMap::len` vs `store/store.hthr::SlotMap::size`.

### 4. `SInt(n)` First-Class Numeric Type & `BitVec` Algebra/Order
- [ ] **4a. Move `BitVec` `Order`/`Compare` out of `lib/std/finite/orders.hthr` into `lib/std/data/bitvec/order.hthr`** (cycle-free: move `Order::along`, `Compare::{along,testing}`, `Order::of_lt`, `Int::compare` into `finite/compare.hthr`; `finite/orders.hthr` `export import`s `data/bitvec/order`).
- [ ] **4b. Make `SInt(n)` first-class (`lib/std/data/bitvec/sint.hthr`)**:
  - Add `i8`, `i16`, `i32`, `i64` type aliases.
  - Add `Operator::{Add,Sub,Mul,Neg,Div,Rem,Bits,Shift,Order}` instances (`op_sub` co-located with `struct SInt` for `declared.rs::comes_first`).
  - Add `Operator::Literal<SInt(n)>` with `Some(pow(2, n))` (blocks lossy `↑k: SInt(n)` and keeps `-128: i8` working; revisit if `operators.rs::negated` gains signed-min awareness for `Some(pow(2, n.pred()))`).
  - Add `CommRing<SInt(n)>` (delegating ring laws via `eq_of_bits`) and drop duplicate standalone `SInt::setoid`.
  - Add `DecEq<SInt(n)>`, `SInt::eq_decide`, `Order<SInt(n)>`, `Compare<SInt(n)>`.
- [ ] **4c. Optional follow-on**: retire `bv_limit` → `2 ^ n` (30 files, 290 hits) and reconcile `namespace Word` (`bitvec/facts.hthr`, updating 2 Rust hardcodes in `condition.rs:76` & `tactics/facts.rs:316`, plus `number/words.hthr`).

### 5. Systemic C-Prefix Namespace Passes
Ordered by impact-to-churn ratio (via `scripts/prefixes`):
- [ ] **5a. `lib/std/number`** (`montgomery_*`, `gcd_*`, `barrett_*`, `chinese_*`, `order_*`, `prime.hthr` `least_*`/`factor_*`; 53–64 names, 1 external file `examples/mathematics/numbers.hthr` + 1 entry in `unfinished/std.txt:720`; also review `limbs.hthr` and `LimbsLe` → `Forall2`).
- [ ] **5b. `lib/std/category`** (`path_*`, `option_*`, `list_*`, `product_*`, `extend_*`, `kleisli_*`, plus remaining bare prefixes; 0 external `.hthr` files, update `crates/k1-cli/tests/library.rs:129-132`).
- [ ] **5c. `lib/std/cost/native`** (`known_*` → `Native::Known::*`, `note_*` → `Native::Note::*`, `program_*`, `fit_*`, `up_*`, `sort_*`, `place_*`; 0 external callers).
- [ ] **5d. `lib/std/text`** (`decimal_*` → `Decimal::*`, 4 external files in `std/world` + `examples`; `number_in`, `lines`, `search`, `regex/bytes`, colliding `Marks`/`Open`, plus `Show<String>`/`Show<Char>`).

### 6. Unify `std::data::set/*` onto `Setoid` / `PartialOrder` / `DecSet`
- [ ] **6a. `lib/std/data/set/bitset.hthr`**: add `Setoid`, `PartialOrder`, `JoinSemilattice`/`Max`, `MeetSemilattice`/`Min`, `OrderBottom`, `DecSet<BitSet, ℕ>`, `SetUnion`, `SetInter`, `SetMinus`, `SetInsert`.
- [ ] **6b. `lib/std/data/set/span.hthr`**: promote `Span::{dec_set,union_law,inter_law,minus_law}` to `inst fn`; add `Setoid<SpanSet>`, `PartialOrder<SpanSet>` (`SpanSetWithin`), `Decide<a <= b>`, `JoinSemilattice`, `MeetSemilattice`, `OrderBottom`.
- [ ] **6c. `lib/std/data/set/sparse.hthr`**: add `Setoid<SparseSet>`, `PartialOrder<SparseSet>`, `OrderBottom` (`empty(0)`). (Do not add unconditional `SetInsert` due to fixed capacity.)
- [ ] **6d. `lib/std/data/set/tree_finite.hthr`**: add `Setoid<SetTree<A>>`, `PartialOrder<SetTree<A>>`, `JoinSemilattice`, `OrderBottom` for `<A: Type>` (plus `DecSet`/`SetUnion` for `<A: DecEq>`).
- [ ] **6e. `lib/std/data/set/{dec,finite,list_setoid}.hthr`**: promote `list_dec_set`/`list_set_reflects`/`list_set_union` to `inst fn`; add named (non-instance) `DecSet::*` and `FiniteSets::*` `Setoid`/`PartialOrder` builders; expose named `List::member_setoid<A: Type>` (do **not** add global `instance Setoid<List<A>>` — collides with `Forall2` in `list/forall2.hthr:346`).

### 7. Cross-Cutting Deduplication & Detached Single-Instance Modules
- [ ] **7a. `Reciprocal::by_mul`**: delegate `lib/std/data/bitvec/reciprocal.hthr` to `import std::number::reciprocal::{ div_by_multiplying };`, deleting 9 legacy helpers (keep `Reciprocal::by_mul` signature intact so `lib/native/optimize/reciprocal.hthr` needs zero edits).
- [ ] **7b. `List::prod`**: move `List::sum_perm` + `CommSemiring::product_monoid` from `finite/sum.hthr` to `data/list/sum.hthr`, add `List::prod`, `List::prod_perm`, `List::prod_scale`, retire `Nat::product` (`number/factorization.hthr`) and `Mod::product` (`number/euler.hthr`), simplify `FinSet::prod`.
- [ ] **7c. `Semiring::fast_pow`**: unify `Mod::fast_pow` (`number/modular.hthr`) and `Matrix::fast_pow` (`linear/power.hthr`) into `Semiring::fast_pow<K: Semiring + Short>` in the `std` small-kernel group (not `mathematics`, to keep `mathematics` unfinished-free).
- [ ] **7d. `Remembers<Growing>`**: privatize ~40 colliding internal helpers in `lib/std/memory/memory/growing/right.hthr` (`same_with`, `Began`, `place`, `Place`, `first_long`, `shifted`), split `growing.hthr` → `growing/core.hthr` + facade exporting `core` & `right`, update `unfinished/std.txt`.
- [ ] **7e. `Short<Rat>`**: extract minimal `std/num/gcd.hthr` + `std/num/rat/short.hthr` (verified inside `mathematics` 100M-step small-kernel budget) and re-export from `std/num/rat.hthr` (or re-export `number/fractions` from `linear/short.hthr` if keeping `gcd` in `std/number`).

### 8. Modernize Split-Brain `analysis/calculus` & `topology/locale`
- [ ] **8a. `lib/std/analysis/calculus/ftc.hthr`**: replace `export import std::analysis::real::complete;` with `real::field`, rewrite `EmbedsClose`, `integral_in_creal`, `Rat::embeds_close`, and `Rat::integral` using `SeqConverges` + `CauchyComplete<CReal>`.
- [ ] **8b. `lib/std/analysis/calculus/taylor.hthr`**: move floating-point `Series`/`exp_series` tail block (L5–63) out of `calculus/taylor.hthr` into `analysis/functions/series_tail.hthr` (exported from `analysis/functions.hthr`, keeping `std::analysis` `RESULTS` intact and `lib/std/float/*` untouched).
- [ ] **8c. `lib/std/topology/locale/real_point.hthr`**: switch from raw `std::num::creal` to `std::num::creal::approx` (`OrderedField<CReal>`, `Archimedean<CReal>`, `<`/`≈`/`-` operators, `by linarith`); update `topology/locale.hthr`.
- [ ] **8d. `lib/std/topology/locale/frame.hthr`**: refactor `FiniteMeets` / `SupLattice` / `LocaleFrame` to diamond-free 3-parent `extends Preorder1<A>(le), FiniteMeets<A>(le, meet), SupLattice<A>(le, sup)` (avoiding `one_of_each` diamond error), retiring manual `LocaleFrame::finite` and `LocaleFrame::lattice`; update the 4 construction sites (`frame`, `nucleus`, `formal_topology`).

### 9. Perf / Opacity Workarounds — **DEFERRED**
- [ ] *(Parked until the parallel kernel-perf session lands)*:
  - `lib/std/parse/reader.hthr`: `Reader` instance synthesis fuel cliff on `examples/compiler-sketch/parse_numbers.hthr:98`.
  - `lib/std/data/hash/swiss/ctrl.hthr`: parallel `bv_of_nat_fast` / `prepend_bits` / `split_bits`.
  - `lib/std/crypto/sha2_stream.hthr`: leaked `end`/`digest` opacity parameters; `Sha2` grab-bag (`pieces`/`be_bytes`); typed `CommRing`/`Field` for `Aes::field`/`Gcm::field`.

### 10. Implicits & Ergonomic Polish
- [ ] **10a. `Option::none_ne_some` & `Option::some_inj`** (`lib/std/core/option.hthr`): switch to `Option::some_inj<A>({ a, b: A }, p)` and `Option::none_ne_some<A, T>({ a: A }, p)` (leading `<A, T>` required by `lib/k1/elab/elab.hthr:164` for `k1_in_k1::core_in_order`!), eliminate ~920 `_`-spam call sites, and retire 64-caller `none_or_some` in `lib/std/memory/heap/blocks.hthr:68`.
- [ ] **10b. High-impact `_`-spam implicits** (outside `num/nat.hthr` until numeric-tower session clears):
  - `Condition::also_left` (16/16 = 100% `_`), `Bool::and_true_split` (163 `_`), `Bool::and_true_iff` (83 `_`), `Bool::or_true_iff` (49 `_`) — verifying `k1_in_k1::core_in_order`.
  - Consolidate 8+ copies of `not_true` (107 `_`) into `Bool::not_true({ b: Bool }, h)`.
  - `BitVec::{ext_bit_at,to_nat_inj}` (99 `_`), `List` helpers (`length_replace`, `at_nth`, `mem_append_{l,r}`, `nth_*`, `cong_cons`, `nil_ne_cons`/`cons_ne_nil`), `perm_sym`, `List::has_iff_mem`.
  - *(Coordinate with numeric-tower session)*: retire `map_eq` (`num/sub_repr.hthr:13`, **1,627 `_` calls** — duplicate of `cong_fn`!), drop `()` on `Num{Iff,And,Or}`, and add implicits on `num/nat.hthr` (`le_of_leb` 366 `_`, `le_trans` 248 `_`, `leb_true` 221 `_`, `le_refl` 175 `_`, `lt_of_lt_of_le` 123 `_`, `same_sound` 114 `_`, `le_unique` 42 `_`, `le_cast`/`lt_cast`/`le_of_lt`/`le_antisym`).
- [ ] **10c. Remaining polish**: retire pre-`if x: _` shims (`cost/run.hthr`, `memory/lists.hthr`), drop `()` on legacy `inst fn`s in `std/{core,algebra}` so `front_door`'s allowlist shrinks, move generic `List` lemmas out of `world/text`, align `HashMap::new` vs `Vec::new()`, add `Matrix`/`Vector` `Neg`/`Ring` + scalar mul, `Ring::of_nat as ↑`, rename `sys/machine/vector_path` → `array_path`, tighten `Parser::exact`/`Reader::separated`, isolate inline example theorems.
