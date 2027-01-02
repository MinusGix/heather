# `tactic:ground` (`27.94 s` / 5,351 calls across 222 jobs) — Root-Cause & Drop-In Implementation Blueprint

*(Research blueprint for Wave A1 against `master` `1ab363b1` / `fc5bfd43`.)*

Profile cross-check (`target/library-profile.json`): `tactic:ground` is **27.94 s** (5,351 calls), heavily concentrated in two distinct regimes:
- **Regime 1 — Non-step pretty-printing (`2.1–5.75 µs/step`):** `operations_drawn` (`2.42 s`, 160 calls; `Outline::step_right` `2,287.9 ms`, `994,605` steps = `2.30 µs/step`, `kern 4.3 ms`; `plain_gives` `173.2 ms`, `3.00 µs/step`), `words_drawn` (`255.1 ms`, 68 calls; `plain_types` `258.8 ms`, `46,441` steps = `5.56 µs/step`), plus `Slots::one_fields` (`432 ms`, `0.85 µs/step`), `Parsed::escape_ends` (`155 ms`, `1.70 µs/step`), `Fits::key_eq` (`139.5 ms`, `0.95 µs/step`), `Complete::not_before` (`101.8 ms`, `1.19 µs/step`), `Sound::clear` (`83.2 ms`, `1.05 µs/step`), `Sound::selected` (`57.2 ms`, `1.65 µs/step`), `Beginning::fits_left` (1st run `60.21 ms / 10,464 steps = 5.75 µs/step` vs 2nd run `1.15 ms`), `Text::starts_with_iff` (1st run `54.06 ms / 24,192 steps = 2.23 µs/step` vs 2nd run `2.61 ms`).
- **Regime 2 — Eager record/context saturation, call-by-value projection, O(N²) equation/rule/BFS churn (`~20 s` across `x86::Proofs::Encode::*` + `std::graph`):** `Encode::Sound` (`3.01 s`, 295 calls; `Sound::spent` `1,012 ms / 6.78M` steps), `Encode::Complete` (`2.14 s`, 439 calls), `Encode::PutsPrefix` (`1.47 s`; `Reads::maskField` `607 ms / 6.78M` steps), `Encode::Parsed` (`1.37 s`), `Encode::Slots` (`1.20 s`), `Encode::Head` (`1.17 s`; `Head::withSeg` `266 ms / 4.20M` steps), `Encode::GetsBase` (`1.10 s`), `Encode::PutsOperand` (`1.04 s`), `Encode::Reads` (`0.97 s`), `Encode::Address` (`0.94 s`), `Encode::PutsConstant` (`0.89 s`), `std::graph::dominator_tree` (`0.83 s`).

---

## 1. Exact Root Cause(s) of the `2.1–5.75 µs/step` Non-Step Rust Overhead

**The #1 smoking gun is NOT a loop in `ground`'s solver at all — it is thrown-away `Printer::meanings()` pretty-printing inside `self.a.aside()`/`end_aside()`, which resets `levels.fuel` on exit so MILLIONS of arena operations charge `0` elab steps!**

### 1.1 Unconditional `report_goal` on postponed `by ground` call arguments
- **Call sites:**
  - `lib/native/owning/proofs/operations_drawn.hthr:449-450` (`step_right`): `words_right(S, sh, _, by ground, by ground, ...)` across 26 wildcard arms + `lanes` = **53 `by ground` calls**, each with arg 3 `_` unsolved when arg 4/5 are checked. Profile shows `tactic:ground count = 160` (= `(27 + 53) * 2`!).
  - `lib/native/owning/proofs/operations_drawn.hthr:54-55` (`plain_gives`): `Inl(by ground)` (27 calls × 2).
  - `lib/native/owning/proofs/words_drawn.hthr:153` (`plain_types`): `Inl(by ground)` (26 calls × 2 + 16 in `lanes_numeric` = `68` calls; contrast `lanes_numeric` `_ => by ground` at `1.7 ms / 0.13 µs/step` vs `plain_types` `_ => Inl(by ground)` at `258.8 ms / 5.56 µs/step` in the exact same file!).
  - Same pattern in `Sound::clear` (`Sound.hthr:218-228`, 11× `kept(_, _, by ground(...))`), `Sound::spent` (`Sound.hthr:1149`, `u(_, by ground(...))`), `Parsed::escape_ends` (`Parsed.hthr:740`), `Sound::selected` (`Sound.hthr:1503`), `Complete::not_before` (`Complete.hthr:2242-2244`).
- **Exact hot path:**
  1. `crates/elab-v2-arena/src/lib.rs:530-548` (`Elab::argument`): when expected type `t` has unsolved metas (`self.a.unsolved(t)? != 0`), `Refl()` defers immediately (line 540), but `by ground` falls into line 545 `first_tried` (`self.again = true`) → `by_call("ground", ...)` → `with_first_proofs` (`bars.rs:151`, walking all 22 context types!) → `Ground::ground`.
  2. `crates/elab-v2-arena/src/tactics/ground.rs:243` (and `254`):
     `if self.a.unsolved(goal)? != 0 && !self.guessing { return Err(self.report_goal("ground: the goal isn't known in full", goal)) }`
     — does **not** check `self.again` or `self.module.tells_all()`!
  3. `crates/elab-v2-arena/src/tactics.rs:369-377` (`report_goal`) calls `self.format_plain(expected, self.ctx.len())` AND `self.format_context(&goal)` (`tactics.rs:629-668`), which calls `self.format_plain(self.ctx[idx].1, idx)` on **every** context variable and `let` (`23` times per call in `step_right` → `53 × 23 = 1,219` calls!).
  4. `crates/elab-v2-arena/src/print/mod.rs:158-169` (`format_with`) wraps each call in `let outer = self.a.aside(); ... self.a.end_aside(outer);` (`solve/mod.rs:578-590`, which gives `FUEL = 1 << 22` and **restores `self.levels.fuel` on exit — erasing 100% of steps from `levels.steps()`!**), constructs a **brand-new `Printer::new`** (`meanings: None`, `shows: None`), and on the first `App` calls **`Printer::meanings()` (`crates/elab-v2-arena/src/print/notation.rs:66-103`)**.
  5. **`Printer::meanings()` iterates every typeclass (`m.families.iter().filter(|(_, f)| f.class)`) and every instance in the module, calling `self.a.import_raw` on every instance body from scratch** (`~1.5–1.8 ms` per `format_with` in `operations_drawn` / `x86`!), then `end_aside` throws all imported nodes + `meanings` away, and `postpone` (`lib.rs:547,757`) throws the entire `Error` away once the second attempt succeeds!
  - Math check: `step_right` = `53 × 23 = 1,219 × ~1.8 ms ≈ 2,194 ms` with `0` steps recorded (measured: `2,288 ms`!). `plain_types` = `26 × ~6 = 156 × ~1.6 ms ≈ 250 ms` (measured: `258.8 ms`!).

### 1.2 Eager 81-term pretty-printing in `Ground::fail()` on speculative/transient failures
- `crates/elab-v2-arena/src/tactics/ground.rs:1720-1736` (`fail` & `shown`):
  On the **first** leaf dead-end of ANY sub-search, `fail` eagerly calls `self.shown(...)` up to **1 + 40 + 40 = 81 times** (`81 × format_with` → `81 × Printer::meanings()` → **`~55–100 ms` with `0` elab steps!**).
- Discarded immediately on every speculative/intermediate failure:
  - `near` pass before full search (`ground.rs:589`, discarded at `594`: `(self.splits, self.stuck) = (0, None)` — hits `Fits::key_eq` `139.5 ms`, `Complete::not_before` `101.8 ms`, `Slots::one_fields` `432 ms`, `ParentTable::above_place` `425 ms`!).
  - `arms` 1st try before `arm_steps` (`ground.rs:261`, discarded if `arm_steps` succeeds).
  - `run_alone` (`ground.rs:540`, discarded at `542`).
  - `witness::leaf` (`witness.rs:151-153`, restored to `before`).
  - Multi-witness loop (`ground.rs:1696-1699`) and disjunction `sum` loop (`ground.rs:1702-1710`).
  - Lazy-import restarts (`Beginning::fits_left` 1st run `60.21 ms` → 2nd run `1.15 ms`; `Text::starts_with_iff` 1st run `54.06 ms` → 2nd run `2.61 ms`!): `learn.rs:314` (`instance`) swallows `VACANT` when `LawfulEq` isn't loaded yet, so `ground` searches to failure, runs `fail()` (`~55–60 ms`!), then module restarts on `lacks_import()`.

### 1.3 Secondary non-step / low-step overhead in `step_right` (`994K` steps on the 2nd succeeding pass)
- `ground.rs:533-544` (`run_alone`) only runs when `self.el.a.is_closed(goal)`. In `step_right`, `AllNumeric(Native::takes(arith(k, w)))` mentions local vars `k, w`, so `run_alone` skips; `run()` then runs `enter_variables` (22 huge dependent types: `Speaks(L)`, `Shown`, `Args`, `Fine`, `Next`, `FarAll`, `step_of = ok(step)`), `facts_around` + `known_fields` (depth 3!), and `solve()` line `1475` runs `saturate(&mut s)` on the entire context queue **before** line `1476` even evaluates `s.goal` (which reduces to `Unit × (Unit × Unit)` in ~20 steps!).
- `learn.rs:214` (`is_word`), `evaluate.rs:465`, `learn.rs:306,329,333,343`, `ground.rs:465,1661,1747`, `numbers.rs:440,504,515`: repeated uncached `el.module.known(...)` calls lock the global `Symbol::read_table()` (`k1-modules/src/lazy.rs:109`) on every type check without charging `tick()`.

---

## 2. Exact Root Cause(s) of `x86::Proofs::Encode::{Sound, Complete}` (`5.15 s` + `~15 s` in sibling `Encode::*` modules)

Besides Regime 1 (`Sound::clear`, `Sound::selected`, `Fits::key_eq`, `Complete::not_before`, `Parsed::escape_ends`, `Slots::one_fields`), the `6.78M`-step `Sound::spent`, `6.78M`-step `PutsPrefix::maskField`, `4.20M`-step `Head::withSeg`, `3.89M`-step `Carries::split`, and `Complete::holds_at` are driven by **six concrete algorithmic cliffs**:

1. **Eager depth-3 `known_fields` + full-context `saturate` BEFORE `near` pass (`ground.rs:579-590`, `ground.rs:801-817`, `learn.rs:1203-1223`):**
   - `x86` theorems carry giant record hypotheses in scope: `c: Ctx(f)` (`Reads.hthr:54-78` — 7 complex proof fields `valid`, `digit`, `recorded`, `notMem`, `notReg`, `mem`, `vsib` referencing `Form::head(d, f)`!), `su: Suits(E, f)` (9 fields), `l: Only`, `r: Ready`, `k: Complete::Fits` (containing `w: Seen` → `Head` + `Parsed`).
   - `ground.rs:579` (`given_alone`) only checks if `given` is self-contradictory — it never attempts to prove `goal` from `given` alone.
   - `ground.rs:580` (`facts_around`) then dumps ALL depth-3 `known_fields` of `Ctx`/`Suits`/`Only`/`Fits` into `state.queue` **before** `self.near` starts (`self.near` only filters `waits` at `learn.rs:1086,1097,1112`, NOT `saturate`!).
   - When `Form::head` (or 50 fns in `PutsPrefix::maskField`) is in `self.listed`, `saturate` explodes `c.valid`, `c.recorded`, `c.mem`, `c.vsib` into huge terms even when the proof only needs `e` (`maskField`) or `v`+`u` (`Sound::spent` goals 2–4)!

2. **Call-by-value normalization before record projection & match dispatch (`evaluate.rs:293-304`, `evaluate.rs:404-441`):**
   - `head()` line 294 does `for a in &mut args { *a = self.value(*a)?; }` **before** `step()`/`projected()`.
   - `Form::head(d, f)` (`lib/x86/Encode/Form.hthr:112-143`) constructs a **25-field `Head` record** under 8 nested `let`s; `Slots::fields(o)` constructs a **20-field `Operands` record** calling `keep`/`List::contains` 20 times; `Ctx::stateWith` constructs a 5-field `DecodeState`.
   - Projecting ONE field (`c.h().x4`, `c.h().aaa`, `T.fields(o).size`, `c.state(q).unused`) eagerly normalizes **all 24 other fields** (including `rex`, `prefix66`, `prefix67`, `rep`, `seg`, `List::contains`, `Option::any`) and discards them!
   - Same for `List::lookup(c, [(0xF0, plain with {..}), ...])` in `Head::withPrefix` (`Decode/Head.hthr:132`): line 294 eagerly normalizes all 11 25-field `Head` structs (275 field evaluations!) before `List::lookup` even checks `beq(c, 0xF0)`, and `Bool::and(false, huge)` / `Option::or(Some(x), huge)` eagerly normalizes dead right-hand arguments.

3. **O(E·(F+E)) full-state rescan & full `HashMap` rebuild on every equation (`learn.rs:926-939`, `learn.rs:689-692`, `ground.rs:1828`):**
   - Every `learn_equation` scans all `s.facts` and all `s.equations` calling `self.touches(..., left)`, pulls every touching equation out into `s.queue` to be completely re-settled/re-ranked/re-proved (`O(N²)` `J` proof chains!), and rebuilds `s.index = equations.iter().enumerate().map(|(i, e)| (e.left, i)).collect()` from scratch!
   - `try_cases` (`ground.rs:1828`) deep-clones `State` (including `s.index: HashMap`) on every branch; `numbers.rs:38,446`, `learn.rs:1285`, `ground.rs:1682` clone the entire `State` just to swap `s.goal` for `arithmetic`.

4. **Unindexed rule matching & `law_at` allocation storm (`rules.rs:332-350, 483-515`, `learn.rs:445-548, 674-695`):**
   - Nearly every `x86` `by ground` passes 4 rules (`Native::{shr_number, shift_number, bit_number, not_number}`, heads `BitVec::to_nat` / `BitVec::bit_at`).
   - `rule_at` (`rules.rs:333`) linearly tests all rules on **every subterm `x`** in `redex_within` with **no head index**, allocating a fresh `HashMap` per rule and two `Vec`s per `App` node in `fits()` (`rules.rs:506`) all the way down every `App` spine before noticing `head(x) != BitVec::to_nat`!
   - `law_at` (`learn.rs:508-548`) calls `head_args(x)` (heap `Vec<Local>`!) up to **3 times** per visited node (`511`, `584`, `458`).
   - `solve()` (`ground.rs:1478`) creates a fresh `done = self.walks.start()` on every goal rewrite step (re-walking the whole unfolded goal per step); `renewed()` (`learn.rs:674-695`) rescans from index `0` after every single match (`O(N²)`), and `solve()` (`ground.rs:1473`) clones `self.rules` unconditionally on every recursive call.

5. **Uncached `exposed`, `type_of`, `structure`/`alternatives`/`existence`, `type_variables`, and `leave_branch` cache wipes:**
   - `evaluate.rs:771` (`exposed`): allocates `sealed: Vec<u32>` from `self.known` on **every single call** + calls `zonk` + `expose` + `copy` even on already-exposed `Id`/`Pi`/`Sigma`/`Unit`/`Nat`/ctor nodes!
   - `learn.rs:1315` (`type_of`): completely unmemoized — runs `neutral_type` + `copy` + `value` + `exposed` + `value` on every call!
   - `learn.rs:176,193`, `witness.rs:47` (`structure`, `alternatives`, `existence`): unmemoized, repeatedly calling `constructor_type` (`fields` + `copy`) inside `claims`/`learn`/`obvious`/`close`/`waits`.
   - `ground.rs:1307`: `self.type_variables()` iterates `self.context` inside the inner loop of `has_guarded_part` even though `self.context` is immutable!
   - `evaluate.rs:98-100` (`leave_branch`): unconditionally clears `self.guarded`, `self.typed_by`, `self.fixed` on every branch even when no `scope`-dependent term was queried. `ground.rs:944` (`block`) wipes the entire `self.masks` table whenever any already-masked call becomes blocked.

6. **O(N²) BFS in `distances()` (`learn.rs:1125-1150`) & `arithmetic()` (`numbers.rs:88-121`), linear `lemmas` scans (`lemmas.rs:46,87,99`), and uncached failing `digits()` (`numbers.rs:457-509`):**
   - `distances` scans all `facts` per BFS hop and loops over all `equations` to fixpoint at every split; `lemmas` scans up to 2,048 lemmas linearly in `recall`/`nearly`/`remember` with linear `scope.contains`; `digits(s, x)` re-runs `arithmetic` (cloning `State`) on every `redex_within` visit to `key % 0x100` / `m / 64` even when already proved impossible.

---

## 3. Concrete Drop-In Optimization Plan

Execute in 4 clean, independently testable waves (keep `crates/k1` untouched; `ground` only produces untrusted proof terms checked by K1):

### Wave 1 — Eliminate the Non-Step Formatting Cliff (`~4–6 s` saved; `step_right` `2,288 ms → ~20 ms`, `plain_types` `259 ms → ~3 ms`)
1. **Defer 0-arg `by ground` on open goal types (`crates/elab-v2-arena/src/lib.rs:540`):**
   - In `Elab::argument`, add an arm matching `X::By(block)` when the inner call is `ground` with 0 args (parallel to `Refl` at line 540, checked with `!self.guessing && self.a.unsolved(t)? != 0`): push `Late { source: i, ty: t, hole: self.a.fresh(self.ctx, t)?, depth: self.ctx.len(), proof, failed: None }` without invoking `by_call` / `with_first_proofs` / `Ground::new` / `report_goal`.
2. **Guard `report_goal` on speculative/non-diagnostic passes (`crates/elab-v2-arena/src/tactics.rs:369`, `crates/elab-v2-arena/src/lib.rs:968`):**
   - In `Elab::report_goal(label, expected)`: if `self.again || !self.module.tells_all()`, return `err(label)` immediately (skipping `format_plain` + `format_context`).
   - **Diagnostic invariant (`crates/k1-cli/tests/diagnostics.rs:304`):** in `lib.rs:965-968` (`settle`'s `self.guessing = true` final attempt where `self.again == false`), when `value?` returns `Err(e2)`, return `Err(e2)` if `e.message == "ground: the goal isn't known in full"` and `e2.message.starts_with(&e.message)` (or re-run `self.report_goal(&e.message, ty)` if `e.message == "ground: the goal isn't known in full" && self.module.tells_all()`). Preserves exact `"ground: the goal isn't known in full: twice(n) == ?..."` on genuine errors.
3. **Lazy `Stuck` snapshot in `Ground::fail()` (`crates/elab-v2-arena/src/tactics/ground.rs:228, 598, 1720-1736`):**
   - Replace `stuck: Option<String>` with:
     ```rust
     struct Stuck { goal: Local, facts: Vec<Local>, equations: Vec<(Local, Local)> }
     ```
   - `fail(&mut self, s: &State)` records `Stuck { goal: s.goal, facts: s.facts.iter().take(40).map(|f| f.prop).collect(), equations: s.equations.iter().take(40).map(|e| (e.left, e.right)).collect() }` in O(1) without calling `self.shown()`.
   - Format `stuck` **only once** at `ground.rs:598` (before `with_ground` line 294 retires `variables`!), gated on `!self.el.again && self.el.module.tells_all()` (and if `self.el.module.lacks_import()`, return `Err(err(VACANT))` immediately without formatting!).
   - In `ground/learn.rs:314` (`Ground::instance`), if `self.el.module.lacks_import()`, propagate `Err(err(crate::hydration::VACANT))` instead of swallowing it as `Ok(None)` so missing lazy imports abort immediately (`Beginning::fits_left` `60 ms → ~1 ms`, `Text::starts_with_iff` `54 ms → ~2 ms`).
4. **Reuse ONE `Printer` per error & cache `Printer::meanings` (`crates/elab-v2-arena/src/print/mod.rs:158`, `crates/elab-v2-arena/src/tactics.rs:369,629`):**
   - Add `Elab::format_batch(&mut self, f: impl FnOnce(&mut Printer<'_>) -> T) -> T` running a **single** `aside()` / `Printer::new` / `end_aside()` across `report_goal` (`goal` + all `ctx` + `lets` entries) and `Ground::format_stuck` (all ≤81 terms), so `Printer::meanings()` runs **at most 1×** per actual error instead of 23–81×.

### Wave 2 — Demand-Driven Context & Lazy Record Projection (`~10–14 s` saved across `x86` + `native`)
1. **Tiered goal-only / given-only / demand-driven `known_fields` passes (`crates/elab-v2-arena/src/tactics/ground.rs:533-601, 801-817`, `learn.rs:1203-1223`):**
   - **Pass 0a (Goal-only with local vars, `facts.is_empty()`):** generalize `run_alone` to enter variables (cheap `enter_variables`, NO `facts_around`, NO `known_fields`!) and run `solve` with empty `queue`, `SHALLOW_FUEL = 100_000`, `splits <= 16`. Rollback/clear `stuck` if `None`. Closes all 53 `step_right` calls, `plain_types`, `plain_gives`, `all_set`, `no_x4`, `all_spent` without touching context records!
   - **Pass 0b (`given` + `goal` without `facts_around`):** replace `given_alone` (`ground.rs:579`, which only checks `Empty`) with a bounded `solve` pass on `State { queue: given, goal, ... }` (`fuel / 10`, `NEAR_SPLITS`, `self.near = Some(...)`, NO `facts_around` / `known_fields`!). Closes `PutsPrefix::maskField`, `Slots::one_fields`, `Sound::clear`, `Head::withSeg`, `Fits::map`/`opcode`, etc. before `Ctx(f)` is ever opened!
   - **Pass 1 (Direct claims + demand-driven `known_fields`):** in `facts_around(types)` (`ground.rs:801`), push direct `claims(ty)` immediately, and for non-claim records push `(ty, x, 0)` into a `pending_records` list instead of eagerly projecting depth 3! Only call `known_fields` for records `x` whose variable `x` appears in `focus` (goal/given), and only expand the remaining `pending_records` in Pass 2 (`"in full"`) if Pass 1 fails. **Completeness invariant:** Pass 2 sees the exact superset of facts previously built by `facts_around`, so 0 existing proofs break.
2. **Lazy record projection & scrutinee-first match evaluation (`crates/elab-v2-arena/src/tactics/ground/evaluate.rs:274-305, 404-441`):**
   - In `head()` (`evaluate.rs:293`) **before** `for a in &mut args { *a = self.value(*a)?; }`:
     - **Lazy eta projection:** if `let Some(&(family, _)) = self.el.module.observations.get(&id)` with `f.eta && !f.class && !self.kept.contains(&id)` and `args.len() > params`:
       Add `head_to_ctor(&mut self, family: u32, mut x: Local) -> Result<Option<Local>>` (bounded depth 16) that reduces `Lam` beta-redexes (`let` bindings in `Form::head`!), `Fst`/`Snd` on `Pair`, and unfolds `Global(g, ls)` when `!self.kept.contains(&g)` and (`self.listed.contains(&g)` or `self.is_small(g)?` or maker body head is `family + 1`) **without normalizing constructor arguments**. If it reaches `Global(family + 1, _)` with `parts.len() > at`, project `parts[at]` immediately (`x = self.el.a.apply(parts[at], &args[params + 1..])?; continue;`)!
     - **Lazy `Fst`/`Snd` (`evaluate.rs:274`):** if `p` is already `N::Pair(_, a, b)` (or head-reduces to `Pair`), project `a`/`b` directly without calling `self.value(p)` on the unused half.
     - **Scrutinee-first `Bool::and`/`Bool::or` & `Start::Match`:**
       - For `Known::And` / `Known::Or` (`args.len() == 2`, `!self.kept.contains(&id)`): normalize `args[0]` FIRST; if `args[0] == truth[0]` (`And`) or `truth[1]` (`Or`), return `args[0]` immediately without normalizing `args[1]`; if `truth[1]` (`And`) or `truth[0]` (`Or`), `x = args[1]; continue;`.
       - For `N::Global(id, levels)` with `Start::Match(frame)` (`!self.kept.contains(&id) || self.listed.contains(&id)`), if `frame.parts[frame.at]` is a single parameter `N::Var(v)`: normalize ONLY that scrutinee argument first and try `entered(id, levels, &args)`; only normalize the remaining arguments if `Entered::Stuck` / `Entered::Unknown`!
   - **Soundness/confluence invariant:** every skipped subterm is discarded by definitional beta/iota/eta-projection reduction (100% conversional in K1); any stuck call still normalizes all remaining arguments before returning, preserving the invariant that returned values have normalized subterms.

### Wave 3 — Trail-Based Proof-Producing Union-Find E-Graph, Head-Indexed Rules & Incremental Saturation (`~5–8 s` saved)
1. **Backtrackable proof-producing Union-Find + inverted use-list (`crates/elab-v2-arena/src/tactics/ground/egraph.rs` [new] + `ground.rs:58-69` + `learn.rs:654-737, 879-941`):**
   - Replace `State::{equations, index}` (and `s.clone()` on every `try_cases` branch) with a trail-backed `EqStore` on `Ground` (or lightweight `State` handle + trail marks `(facts_len, eq_trail, uf_trail, use_trail)`):
     - **Union-Find (`Uf`):**
       - `parent: Table<(Local, Local, Local, bool)>` mapping `node -> (parent, ty, proof, reversed)` (proof edge `node = parent` or `parent = node`).
       - `find(x) -> Local` (no path compression across checkpoints, or trail-logged compression) and `explain(x, rep) -> Result<Option<Local>>` building the exact `J`-transitivity proof chain on demand only when a rewrite actually uses `x = rep`!
       - Merging `x = y` chooses representative by existing `rank()` + `is_in_types()` invariant (`learn.rs:886-896`), keeping orientation and termination identical.
     - **Use-list & bitmask wake index (eliminating `O(|F| + |E|)` scans in `learn_equation` at `learn.rs:926-939`):**
       - Store `FactEntry { prop: Local, proof: Local, mask: u128, active: bool }` in `Ground` with trail-based deactivation/restoration on `try_cases` rollback (eliminates cloning `Vec<Fact>`, `Vec<Equation>`, `HashMap<Local, usize>` on every branch and every `arithmetic` call!).
       - Maintain `watches: HashMap<Local, Vec<Watch>>` (or `Table<Vec<Watch>>` with trail truncation) registering which active facts / blocked calls / e-nodes mention `x` (plus `f.mask & own_bit(left) != 0` O(1) pre-filter). On `merge(left -> right)`, wake **only** `watches[left]` (and merge `watches[left]` into `watches[right]`), instead of scanning all `s.facts` and re-queuing all `s.equations`!
       - Maintain a congruence table `congr: HashMap<(u32, SmallVec<[Local; 4]>), Local>` (head `Global` + canonical `find(arg)`s) for non-dependent / non-`is_fixed` applications: when a child rep changes, check `congr` in O(1) and emit a single congruence `J` proof on hit (still checking `is_fixed` before rewriting any dependent argument!).
   - **Rollback & fuel invariant:** every mutation pushes a tiny undo record to `trail`; `try_cases` (`ground.rs:1828`) takes `mark = self.mark_state()` and calls `self.rollback_state(mark)` instead of `s.clone()`. Zero stale `Local`s, exact parity with `Arena` rollback.
   - Also change `arithmetic(&mut self, s: &State, goal: Local)` (`numbers.rs:70, 38, 446`, `learn.rs:1285`, `ground.rs:1682`) to take `goal` directly — zero `State::clone()`!

2. **Head-indexed rules/offers/sides & zero-alloc `law_at`/`fits` (`crates/elab-v2-arena/src/tactics/ground/rules.rs`, `learn.rs:445-548, 674-695`, `ground.rs:1473-1484`):**
   - Add `rules_by_head: HashMap<u32, Vec<usize>>` + `wildcard_rules: Vec<usize>` (and same for `offers` and `sides`), rebuilt only when `rules` changes (`general`, `refresh_rules`). In `rule_at(s, x)` (`rules.rs:332`), inspect `head_of(x)` in O(1) and iterate only matching rule indices!
   - In `rules.rs:506` (`fits`): replace `let (a, b): (Vec<_>, Vec<_>) = (p.children().collect(), t.children().collect());` with stack iteration `for (a, b) in p.children().zip(t.children())` (checking `N::App` bars before zip) — zero heap allocation!
   - In `learn.rs:508-548` (`law_at`): dispatch on `self.el.a.head_of(x)` FIRST (zero allocation!); only call `head_args(x)` ONCE when `head` is in `known` (`Beq`, `Plus`, `Times`, `Or`, `And`, `Number`, `Over`, `Rest`) or `rules_by_head` or `x` is an `App(App(..), Refl(..))` (`told_value` fast pre-check!).
   - In `ground.rs:1473-1484` (`solve`): only clone `self.rules` when `!self.rules.is_empty()` (better: store `Rc<Rule>` + undo log for `refresh_rules`!); keep `done: Seen` across the goal rewrite loop (clear only when `saturate` adds an equation) just like `settled()` (`learn.rs:716`).
   - In `learn.rs:674-695` (`renewed`): batch-requeue all matching facts/equations in one pass instead of returning after 1 and rescanning from index `0`, and only re-check terms whose mask/heads intersect a conditional rule's head!

### Wave 4 — Memoization, Micro-Hotspots & Cache Hygiene (`~2–4 s` saved)
1. **Cache known IDs once in `Ground::new` (`ground.rs:451-480`, `learn.rs:214,306,329,333,343`, `evaluate.rs:465`, `numbers.rs:504,515`):**
   - Store `bitvec`, `decidable_eq`, `lawful_eq`, `and_id`, `to_nat_inj`, `to_nat_lt_pow`, `to_nat_of_nat_mod`, `same_sound`, `word_apart`, `sealed_orders: [Option<u32>; 2]` as `Option<u32>` fields on `Ground`!
   - Fix `ground.rs:465`: only prepend `"std::num::nat::"` for Nat functions (`sub`, `div`, `mod`, `pow`, `Nat::le_bool`, `Nat::eq_bool`), not `"std::num::nat::Bool::and"` / `"std::num::nat::BitVec::to_nat"`!
2. **Memoize `exposed`, `type_of`, and `PropShape` (`structure`/`alternatives`/`existence`) (`evaluate.rs:770`, `learn.rs:176,193,1315`, `witness.rs:47`):**
   - `exposed(x)`: fast-path return `Ok(x)` for `Id|Pi|Sigma|Unit|Empty|Nat|Meta|Lit|Big|Zero|Succ`, check `exposed_cache: Table<Local>`, use `[Option<u32>; 2]` `sealed_orders` instead of allocating `sealed: Vec<u32>`!
   - `type_of(x)`: memoize in `type_cache: Table<Option<Local>>` (cleared only if `passing` shrinks in `leave_branch`).
   - `structure`/`alternatives`/`existence`: memoize in `prop_shape: Table<PropShape>` (avoids repeated `constructor_type` → `fields` + `copy`).
3. **O(1) lookups & linear BFS (`ground.rs:1307`, `learn.rs:1125-1150`, `numbers.rs:88-121,457-509`, `lemmas.rs:37-115`, `evaluate.rs:98-100`):**
   - Precompute `type_vars_mask: u128` once after `enter_variables()` (fixes inner-loop scan at `ground.rs:1307`).
   - Add `context_set`, `variables_set`, `scope_set`, and running `scope_mask: u128` (eliminates linear `Vec::contains` and `bits(&self.scope)` scans).
   - Index `lemmas` by goal (`lemmas_by_goal: HashMap<Local, Vec<Lemma>>`) in `lemmas.rs:46,87,99`.
   - Use an inverted `atom -> Vec<usize>` adjacency map in `distances()` (`learn.rs:1125`) and `arithmetic()` (`numbers.rs:88-121`).
   - Add negative cache for `digits(s, x)` keyed by `(x, nat_fact_epoch)` so `redex_within` doesn't re-invoke `arithmetic` on hopeless `%`/`/` subterms.
   - In `leave_branch` (`evaluate.rs:98-100`), log branch-local inserts to `guarded`/`typed_by`/`fixed` (only when `x`/`part` touches `scope`, using `open(x) & scope_mask != 0`) instead of unconditionally wiping all three maps on every branch!

### Estimated End-to-End Speedup
- **Wave 1:** `~4–6 s` saved (`step_right` `2,288 ms → ~80–120 ms` immediately, `plain_types` `259 ms → ~3 ms`, `plain_gives` `173 ms → ~4 ms`, `fits_left` `60 ms → ~1 ms`, `starts_with_iff` `54 ms → ~2 ms`, `Sound::clear`/`Fits::key_eq`/`Parsed::escape_ends`/`Slots::one_fields` cut 2–5×).
- **Wave 2:** `~10–14 s` saved (`step_right` drops further `~100 ms → ~15 ms` [~150× total!], `PutsPrefix::maskField` `607 ms → ~40–80 ms`, `Sound::spent` `1,012 ms → ~100–200 ms`, `Head::withSeg` `266 ms → ~40–80 ms`, `Encode::Sound` `3.01 s → ~0.5–0.8 s`, `Encode::Complete` `2.14 s → ~0.5–0.8 s`).
- **Wave 3 + 4:** `~5–8 s` additional saved across remaining `x86` & `std::graph` proofs.
- **Combined `tactic:ground` projection:** **`27.94 s → ~4–7 s` (4×–7× faster overall; 10×–150× on the worst cliffs!)**.

---

## 4. New Microbenchmark Cases to Add to `crates/k1-bench/src/scale.rs`

Add these three `ScaleCase` entries right after `ground/small fn bitvec eq` (`crates/k1-bench/src/scale.rs:511`) to permanently guard every cliff above:

1. **`"ground/postponed match args"`** (guards `step_right` / `plain_types` / `plain_gives` / `Sound::clear` — postponed `by ground` + `report_goal` / `Printer::meanings` + eager `facts_around`):
   - `bucket: "tactics"`, `unit: "ctor"`, `imports: &["std::word", "std::tactic::ground"]`, `sizes: &[4, 8, 16, 32]`, `expected_max_slope: 1.35`, `budget_us_per_unit: 300.0`.
   - Generates an `n`-constructor `inductive Op { K0(w: u64), ..., K{n-1}(w: u64) }`, a `fn ok(o: Op) → Sort { match o { K0(_) => Unit, ... } }`, a `struct Ctx` with `n` dependent proof fields, a `theorem use_ok(o: Op, p: ok(o), q: ok(o), e: o = o): Unit { () }`, and `theorem t(c: Ctx, o: Op, h0..h{n-1}): Unit { match o { _ => use_ok(_, by ground, by ground, Refl()) } }`.
   - Before fix: `2n` postponed calls × `O(n)` `report_goal` `format_with`/`Printer::meanings()` → `QUAD` / `HIGH_US` (`> 2 µs/step`). After fix: `O(n)`, `< 150 µs/ctor`.

2. **`"ground/wide record projection"`** (guards `Form::head` / `Slots::fields` / `PutsPrefix::maskField` / `Sound::spent` — call-by-value record projection + eager `known_fields` of `Ctx`):
   - `bucket: "tactics"`, `unit: "field"`, `imports: &["std::word", "std::tactic::ground", "std::data::list::list"]`, `sizes: &[4, 8, 16, 32]`, `expected_max_slope: 1.35`, `budget_us_per_unit: 400.0`.
   - Generates an `n`-field `struct Head { f0: Bool, ..., f{n-1}: Bool }`, `fn build(xs: List<u64>, b: Bool) → Head` where `f0: b` and each `f{i}: xs.contains(i)` (expensive listed calls!), a `struct Ctx(xs: List<u64>, b: Bool)` with `n` irrelevant proof fields referencing `build(xs, b).f{i}`, and `theorem t(xs: List<u64>, b: Bool, c: Ctx(xs, b), h: b = true): build(xs, b).f0 = true { by ground(h, build, List::contains, List::any) }`.
   - Before fix: `known_fields(Ctx)` + eager `build(xs, b)` normalization evaluates all `n` `List::contains` fields across `n` `Ctx` fields → `QUAD` / `HIGH_US`. After fix: `O(1)` in `build` fields (linear only in struct declaration size).

3. **`"ground/rules in wide context"`** (guards unindexed `rule_at`/`fits` + O(E²) `learn_equation` rescan + `s.index` rebuild):
   - `bucket: "tactics"`, `unit: "eq"`, `imports: &["std::word", "std::tactic::ground"]`, `sizes: &[8, 16, 32, 64]`, `expected_max_slope: 1.45`, `budget_us_per_unit: 400.0`.
   - Generates `n` unrelated hypotheses `h{i}: g(x{i}) = y{i}`, an `n`-step chain `e{i}: a{i} = a{i+1}`, plus 4 universally quantified rewrite rules on an unrelated head `k0..k3(z) = z`, proving `f(a0) = f(a{n})` via `by ground(r0, r1, r2, r3, e0, ..., e{n-1})`.
   - Directly exposes O(N²) `learn_equation` rescans, `s.index` rebuilds, and unindexed `rule_at` `App`-spine `fits()` storms.
