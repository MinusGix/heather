# Wave A3 Elaborator Blueprint: `elab:lift`, `decreases`/`while` Scale, and `[NEAR-GAS!]` Cliffs

*(Research blueprint for Wave A3 against `master` `1ab363b1` / `fc5bfd43`.)*

Grounded in `target/library-profile.json` (`9.71 s` `elab:lift`, `90.40 s` `elaborate`, `17.41 s` `kernel:questions`) and read-only source inspection. All fixes stay outside `crates/k1` (keeping the offline auditor untouched) and preserve `size_of::<k1_arena::Node>() == 32`, wire compatibility, and rollback invariants.

---

## 1. `elab:lift` (`9.71 s` / `25,549` calls, `380 µs/call`)

### Profile Evidence (`target/library-profile.json`)
- Top modules: `native::examples::lanes` (`0.546 s` / `75` calls, `7.3 ms/call`), `native::examples::loops` (`0.462 s` / `54`, `8.6 ms/call`), `native::cli` (`0.365 s` / `80`, `4.6 ms/call`), **`std::cost::lower_bound` (`0.343 s` / ONLY `4` calls = `85.8 ms/call`!)**, `native::examples::buffers` (`0.311 s` / `20`, `15.6 ms/call`), `native::examples::plain_loops` (`0.296 s` / `35`), `native::elf::parse` (`0.282 s` / `271`), `native::heap` (`0.275 s` / `13`, `21.1 ms/call`).
- Two dominant workloads hit `lift.rs`: (a) `fn foo::native → Native(foo) { by read }` (huge non-proof `Code`/`Ins` AST + one massive `right` proof), and (b) `while`/`for` loops (`lift_loop_def` + `reuse_loop_eq`) with large `by omega` proofs (`lower_bound`, `loops`, `cli`).

### Root Causes in `crates/elab-v2-arena/src/lift.rs` & `module.rs`
1. **Per-declaration cache wipe (`module.rs:985`)**: `Lifter::new` is created fresh per `fn` (`25,549×`), discarding `const_irr_memo`, `const_ty_cache`, `proof_ty_memo`, `irr_target_memo`, `clean_memo`, `norm_memo` every time.
2. **Unconditional `const_type` + `subst_metered` on every `Const` call (`lift.rs:847-944`)**: `walk_const_app` instantiates the declaration type (`instantiate_const_levels`) and runs `db.subst_metered(cod, new_arg, &mut fuel)` at **every dependent Pi parameter of every `Const` call**, even when `!in_loop && !inside_squash` and `fn_id` is a plain data constructor (`Code::*`, `Ins::*`, `List::Cons`) where `can_lift` is guaranteed `false` for all arguments.
3. **Reuse-only sub-walk explosion (`lift.rs:1016-1020`, `550`, `574`, `584`, `1172-1185`)**:
   - In `try_lift_or_walk:1016`: whenever `self.create && !self.cache.is_empty()` (e.g. `lower_bound::loop`'s 2nd `omega` proof, or a 2nd proof field in a record), it flips `self.create = false` and calls `self.walk(arg)` over the entire massive proof term **without** `has_irr_target` pruning (`550`/`574` guard only `if self.create`) and **without** `MAX_FN_WALK_STEPS` (`584` guards only `if self.create && !self.in_loop`).
   - Every sub-proof inside that walk runs `lift_proof` → `clean_dead` (allocating `HashMap`s + `beta_drop_dead`) → `close_over_kept` → `norm_for_key` (budget 4,096 + `subst_metered` + fresh `HashMap`) → linear scan `for entry in &self.loop_entries { match_lifted(...) }` (`1173`).
   - `reuse_loop_eq` (`188-200`) repeats this **twice** (`eq_ty` and `eq_proof`), calling `self.begin("", false, true)` twice and wiping `walk_memo` + `scope_trie` between two DAGs that share ~90% of their nodes.
4. **Eager `norm_for_key` on single-lift functions (`lift.rs:1141-1142`)**: Every `fn foo::native { by read }` lifts only 1 `right` proof, yet `lift_proof` runs `norm_for_key` (walking the entire `by read` proof + type) even when `self.cache.is_empty()` and `!self.in_loop`.
5. **No O(1) syntactic skip bits & redundant allocations**:
   - `beta_drop_dead` (`lift.rs:2079`) walks up to 4,096 nodes + allocates a fresh `HashMap` even on beta-free subtrees.
   - `norm_for_key_uncached` (`1966`) allocates a fresh `HashMap` per call.
   - `unwind_app` (`1292`) heap-allocates a `Vec<K>` at 12 sites (even `raw_prop_pos:1450` drops it).
   - `mentions_unit_effect` (`1375`) scans `module.families.values().any(|f| f.linear)` on every `Unit` argument.

### Line-Numbered Implementation Blueprint (Area 1)

#### 1A. Zero-Overhead `k1_arena::Node::flags: u8` (`crates/k1-arena/src/arena.rs`, `facts.rs`)
- **`crates/k1-arena/src/arena.rs:42-100`**:
  - Change `Tag` from `#[repr(u32)]` (only 31 variants `0..=30`) to `#[repr(u8)]`.
  - Add `pub flags: u8; _pad: u16;` right after `pub tag: Tag` inside `#[repr(C)] pub struct Node` — keeps `size_of::<Node>() == 32` (`arena.rs:95` static assert passes unchanged). Wire v1 (`wire.rs:50`) casts `n.tag as u32`; wire v2 (`wire_v2.rs:132`) already casts `node.tag as u8`.
  - Define purely syntactic bottom-up flags propagated in `Arena::push` (`arena.rs:640-705`) and `CanonNode` (`facts.rs:903,916-982`, the only other `Node` constructor):
    - `FLAG_MK_SQUASH = 1 << 0`: `tag == Tag::MkSquash` or any child has it.
    - `FLAG_PAIR = 1 << 1`: `tag == Tag::Pair` or any child has it.
    - `FLAG_LAM_SPINE = 1 << 2`: `tag == Tag::Lam` or `(tag == Tag::App && child0.has(FLAG_LAM_SPINE))` (NOT propagated through arbitrary children).
    - `FLAG_BETA = 1 << 3`: `(tag == Tag::App && child0.has(FLAG_LAM_SPINE))` or any child has `FLAG_BETA`.
    - `FLAG_CONST = 1 << 4`: `tag == Tag::Const` or any child has it.
    - `FLAG_IRR_TYPE = 1 << 5`: `matches!(tag, Tag::SEq | Tag::Squash | Tag::Unit | Tag::Empty | Tag::SEmpty)` or any child has it.
  - **Invariant**: Purely structural function of `(tag, children.flags)`, recomputable on deserialization in `wire.rs`/`wire_v2.rs`, completely excluded from `Node` equality/hashing (`Arena::intern` hashes only `(tag, operands)`). No trust-base rule changes; `kernel-damage` and `kernel-mutants` unaffected.
  - **Immediate O(1) wins**:
    - `beta_drop_dead` (`lift.rs:2079`): `if !db.flags(expr).contains(FLAG_BETA) { return expr; }` → skips 99% of calls in O(1).
    - `walk` (`lift.rs:562`): if `flags & (FLAG_MK_SQUASH | FLAG_PAIR | FLAG_BETA | FLAG_CONST) == 0`, return `Ok(expr)` in O(1).
    - `clean_dead` (`lift.rs:1082`): if `!db.flags(arg).contains(FLAG_BETA)`, `arg_clean == arg` in O(1) without walking `arg`.

#### 1B. Module-Persistent `ConstLiftInfo` + Lazy Multi-Substitution (`crates/elab-v2-arena/src/lift.rs`, `module.rs`, `k1-arena/src/arena.rs`)
- Add `lift_const_info: Vec<Option<ConstLiftInfo>>` (indexed by `decl_id`, truncated on `rewind` if needed) on `Module`:
  ```rust
  struct ConstLiftInfo {
      pi_arity: u8,
      type_mask: u64,       // bit i: is_type_domain(raw_dom[i])
      dep_mask: u64,        // bit i: depends_on(raw_cod[i], 0)
      guaranteed_mask: u64, // bit i: raw_prop_pos == Guaranteed
      type_param_mask: u64, // bit i: raw_prop_pos == TypeParam
      irr_mask: u64,        // bit i: raw_dom[i] is syntactic irrelevant type (Squash/SEq/Unit/Empty/SEmpty)
      may_lift_fn: bool,    // true iff ctor of eta non-co record/class OR guaranteed_mask != 0
      may_lift_loop: bool,  // true iff any non-TypeParam/non-type arg can be proof
      takes_irr_fn: bool,   // replaces const_irr_memo for !in_loop
      takes_irr_loop: bool, // replaces const_irr_memo for in_loop
      is_opaque: bool,
      is_prop_record_ctor: bool,
  }
  ```
- **Fast path in `walk_const_app` (`lift.rs:847`)**:
  - Look up `info = module.const_lift_info(db, fn_id)`.
  - When `!self.in_loop && !inside_squash && !info.may_lift_fn` (all `Code::*`, `Ins::*`, `List::*`, `Nat::*`, plain functions!):
    **Skip `const_type()` and ALL `subst_metered()` completely!** Just iterate `args` with `type_mask` (`walk_type`) and `dep_mask & !irr_mask` (`only_irrelevant = true`) → `walk(arg)`.
  - Even when `may_lift_fn` or `in_loop` is true: expose `k1_arena::Arena::subst_many_metered(expr, args, fuel)` (already implemented internally as `Arena::rewrite(expr, 0, None, args, fuel)` at `crates/k1-arena/src/arena.rs:809`!) and **only instantiate/substitute `raw_dom[idx]` lazily for parameter positions where `can_lift` could be true**, instead of eagerly substituting `cod` at every preceding non-proof parameter!

#### 1C. Module-Persistent Flat `lift_summary: Vec<u8>` Indexed by `k1_arena::ExprId` (`lift.rs`, `module.rs`)
- Replace `Lifter::irr_target_memo: HashMap<(K, bool, bool), bool>` (`lift.rs:475`) with a flat `Vec<u8>` on `Module` indexed by `k1_arena::ExprId::index()` (persisted across `fn`s; on `k1_arena::Arena::truncate`, truncate `lift_summary` to `db.len()`):
  - Bits: `COMP_FN = 1`, `FN_ANY = 2`, `FN_IRR = 4`, `COMP_LOOP = 8`, `LOOP_ANY = 16`, `LOOP_IRR = 32`.
  - Compute lazily via iterative post-order / memoized traversal using `Node::flags` + `ConstLiftInfo` (O(1) per visited node, **never recomputed** across `fn`s or between `lift_loop_def` and `reuse_loop_eq`!).
  - **Use in `walk()` (`lift.rs:562`) for BOTH `create=true` AND `create=false`**:
    - If `only_irrelevant` and `!summary.has_irr(in_loop)` → O(1) return `Ok(expr)`.
    - If `!only_irrelevant` and `!summary.has_any(in_loop)` → O(1) return `Ok(expr)`.
    - **Crucially**, in `!self.create` (reuse-only mode, `lift.rs:553,574,1016`), ALSO check `if self.cache.is_empty()` AND `summary` (skipping subtrees with no liftable positions at all!) AND guard `reuse_loop_eq` / `try_lift_or_walk:1016` with `summary.has_any` / `summary.has_irr`!

#### 1D. Fix `try_lift_or_walk`, `reuse_loop_eq`, `lift_proof`, and Scratch Reuse (`lift.rs`)
1. **Defer `norm_for_key` until a 2nd lift (`lift.rs:1141-1167`)**:
   - Store `pending_first: Option<(K, K, u32, usize, K, K)>` (`lifted_ty`, `lifted_body`, `thm_id`, `kept_len`, `inner_ty`, `inner_body`).
   - When `self.create && self.cache.is_empty() && self.pending_first.is_none()`: allocate `thm_id` and save in `pending_first` **without calling `norm_for_key`**. Only normalize & insert `pending_first` into `self.cache` if a 2nd `lift_proof` call happens! (Zero `norm_for_key` calls on every single-proof `fn ...::native { by read }`!)
2. **Don't wipe `walk_memo` / `scope_trie` inside `reuse_loop_eq` (`lift.rs:188-200`)**:
   - Call `self.begin("", false, true)` **once** before walking `eq_ty` and `eq_proof` (not twice!).
   - Index `self.loop_entries` by `(body_head_tag: Tag, body_head_const: u32)` (`HashMap<(Tag, u32), SmallVec<[usize; 4]>>`) so `lift.rs:1173` only calls `match_lifted` on entries with matching outer head!
3. **Cap / prune `try_lift_or_walk:1016` reuse sub-walk**:
   - Only run the `create = false` sub-walk inside `try_lift_or_walk:1016` when `summary.has_any(self.in_loop)` AND (in `!in_loop`, respect a `walk_steps` cap). In `lift_proof`, when `!self.create`, check the head-indexed `loop_entries` / `cache` BEFORE running `clean_dead` + `norm_for_key` on subterms whose `(head_tag, head_const)` matches no lifted theorem!
4. **Eliminate per-call allocations**:
   - Pass reusable `clean_memo` / `norm_memo` into `beta_drop_dead` (`2080`) and `norm_for_key_uncached` (`1966`).
   - Replace `unwind_app` `Vec` with a reusable stack buffer / `SmallVec<[K; 8]>` and add a zero-alloc `app_head(db, expr) -> K` for `raw_prop_pos:1450`.
   - Cache `has_linear_family: bool` on `Module` instead of scanning `module.families.values()` in `mentions_unit_effect:1375`.

**Expected Win (Area 1)**: `elab:lift` `9.71 s` → **`~1.0–1.5 s`** (`6–9×` faster; saves `~8.2–8.7 s` CPU across `lib/`, cutting `std::cost::lower_bound` from `343 ms` to `<15 ms` and `lanes`/`loops`/`cli` by `~80–90%`).

---

## 2. `elab/decreases wf recursion` (`302.7 ms`, `QUAD` slope `1.93`, `104k steps/arm`, `13.3 KB/arm`) & `elab/while loop state` (`38.8 ms`)

### 2A. `elab/decreases wf recursion` (`crates/k1-bench/src/scale.rs:940-956`)
Benchmark generates `fn step_down(k: ℕ) → ℕ decreases k` with an `n`-deep `if k == 0 { 0 } else if k == 1 { 1 + step_down(k - 1) } ... else { 1 + step_down(k - 1) }` chain (nested dependent `Bool::rec` from `condition.rs:1060-1084` with motive `λ b. Id(Bool, bit_i, b) → Nat`).

#### Exact Root Causes of `slope 1.93`, `104k steps/arm`, and `13.3 KB/arm` (`213 KB` at `n=16`)
1. **`O(n²)` shifted motive duplication in `Walk::arms` (`crates/elab-v2-arena/src/decreases/walk.rs:712-744`) — primary cause of `13.3 KB/arm` AND `O(n²)` kernel checking**:
   - At every depth `i = 0..n-1` of the `if` chain, `Walk::arms` constructs `family`:
     - `old = e.build(..., up(&e.minors)?, at, k + m)` (`walk.rs:715`) shifts the **entire remaining `O(n-i)` `else` subtree** under `k + m = 2` new binders (`b: Bool`, `h: bit_i = b`).
     - `new = e.build(..., up(&minors)?, at, k + m)` (`walk.rs:717`) shifts the **entire remaining `O(n-i)` rewritten `else` subtree** under those 2 binders.
   - Because each level `i` shifts its subtree by `+2` at a distinct depth, **zero DAG sharing occurs across levels** in `k1_arena` or wire encoding: `step_down#agrees` has `∑ 2·O(n-i) = O(n²)` unique nodes (`213 KB` wire bytes at `n=16`!) and K1 checks `O(n²)` motive/arm nodes.
2. **Unmemoized `k::Expr` cloning traversals + `O(n³)` variable-usage loops (`decreases/walk.rs:182-195, 309-312, 674-693`)**:
   - `any()` (`walk.rs:182`) calls `t.map(...)` (**cloning every `k::Node` without memoization!**) just to check a predicate; `uses()` (`194`) calls `any()` once per variable!
   - `Walk::closed` (`walk.rs:309-312`): for each of the `n` recursive calls (at scope depth `O(i)`), loops `(0..len).rev()` calling `uses(&ty, ...)`, `uses(&proof, ...)`, and `uses(&scope[j].1, ...)` → `O(n³)` unmemoized tree walks over `omega` proofs!
3. **`O(n)` redundant kernel `sort_of` calls at depth `O(i)` (`decreases/walk.rs:698-702`)**:
   - Because `Walk::share` hoists the `omega` proof out of `new`, `keep` drops `h: bit_i = b` (`keep.len() = 0 < m = 1`) at **every** `if` level, calling `sort_of(self.env, self.universes, &scope, &result)` (`701`) where `scope.len() = O(i)` and `result = Nat` (`Sort(0)`!) — exporting a depth-`O(i)` `Pi` chain into `k1_arena::infer` `n` times (`O(n²)`).
4. **`O(n²)` `omega` context growth & `self.choices` cloning (`condition.rs:1061`, `decreases.rs:845`)**:
   - `condition.rs:1061` pushes `(self.ctx.iter().map(|x| x.1).collect(), c.clone())` (`O(i)` per `if` → `O(n²)`).
   - At arm `i`, `decrease(k - 1 < k)` (`condition.rs:1088`) runs `by omega` against all `i` accumulated `k != 0, ..., k != i-1, k == i` hypotheses (all `n` `omega` proofs stay inline in `step_down#step` and get copied/shifted by `Walk`).

#### Line-Numbered Implementation Blueprint (Area 2A)
1. **Eliminate `O(n²)` shifted motives in `Walk::arms` via hoisted non-recursive eliminator congruence (`decreases/walk.rs:712-744`)**:
   - When an eliminator `e` is **non-recursive** (i.e. `arms.iter().all(|a| a.fields.iter().enumerate().all(|(j, d)| !uses(d, j)))` — true for `Bool::rec`, `Option::rec`, `Sum::rec`, all `if/else` and flat enum matches!), **do NOT inline `up(&e.minors)` and `up(&minors)` inside `family` under `k + m` binders**.
   - Instead, emit a single closed congruence helper `Lam` (hoisted once per `(rec_id, keep_mask)` shape at the top of `f#agrees` via `Walk::helpers`, just like `SHARED` proofs, OR abstracting `m_0..m_{c-1}, n_0..n_{c-1}, p_0..p_{c-1}`):
     - For `Bool::rec` with `m=1, keep=[]` (`if` chains):
       ```
       congr := λ (T : Sort u) (bit : Bool)
                  (f0 : bit = false → T) (f1 : bit = true → T)
                  (g0 : T) (g1 : T)
                  (p0 : ∀ h : bit = false, f0 h = g0)
                  (p1 : ∀ h : bit = true,  f1 h = g1).
                  Bool::rec (λ b. ∀ h : bit = b,
                    Bool::rec (λ b'. bit = b' → T) f0 f1 b h = Bool::rec (λ _. T) g0 g1 b)
                    p0 p1 bit (Refl Bool bit)
       ```
     - At level `i`, `proof = congr(T, bit_i, e.minors[0], e.minors[1], minors[0], minors[1], proof_0, proof_1)`.
     - **Why this kills `O(n²)` wire size & `O(n²)` shifting**: `congr` is emitted **once** (`O(1)` nodes); `e.minors[0]` and `minors[0]` are passed at **shift 0** (exact same `k1_arena::ExprId` sub-DAGs already present in `step_down#step` and `rhs` — **100% hash-cons shared across all `n` levels**, dropping unique nodes & wire bytes from `O(n²)` to **`O(n)`**!).
     - Generalizes cleanly to **any** non-recursive `Rec` (any `c` ctors, any `k, m, keep`) with zero new axioms or kernel rules.
2. **Replace `any`/`uses` in `decreases/walk.rs:182-195` with 1-pass pointer-memoized `collect_used_vars`**:
   - Never call `t.map(...)` to inspect a `k::Expr`! Write `collect_used_vars(t: &KE, depth: usize, out: &mut [bool], seen: &mut HashSet<(*const k::Node, usize)>)` with `if t.loose_bvars() <= depth { return; }` pruning.
   - Replace the `O(len²)` loop in `Walk::closed` (`walk.rs:308-312`) and `Walk::arms` (`674-693`) with single-pass `collect_used_vars` → `O(n³)` becomes `O(n)`.
   - Also memoize `kshift` (`decreases.rs:147`), `bind` (`walk.rs:247`), and `abstract_all` (`walk.rs:197`) by `(*const k::Node, depth)`.
3. **Fast-path `sort_of` (`decreases/walk.rs:698-702`)**:
   - If `matches!(*result, k::Node::Nat)` → `KL::zero()`.
   - If `result.loose_bvars() == 0` → compute once in empty scope `[]` and cache in `Walk::sort_cache: HashMap<*const k::Node, KL>`. Eliminates `O(n²)` kernel `infer` calls on `step_down`.
4. **Fast-path `decrease` (`condition.rs:1088-1095`)**:
   - Before invoking full `by omega` over all `i` context hypotheses, try a fast local-most-recent subset (the innermost `if` condition `h_i` + `k` — 1 hypothesis — e.g. `k = i` for `i >= 1` or `k != 0` for `else`!), falling back to full context only if that fails.

**Expected Win (Area 2A)**: `elab/decreases wf recursion` at `n=16`: wire size **`13.3 KB/arm` → `~1.5–2.5 KB/arm`** (`O(n²)` → `O(n)`), slope **`1.93` → `~1.05–1.15`**, wall time **`302.7 ms` → `~30–50 ms`** (`6–10×` faster).

---

### 2B. `elab/while loop state` (`38.8 ms` at `n=16`, `crates/k1-bench/src/scale.rs:899-921`)
Benchmark generates `n` `let mut s{k}: u64 := k;` + `let mut i: u64 := 0;` (`n+1` mutable state vars) updated in a `while i < lim` loop.

#### Exact Root Causes (`loops.rs`, `block.rs`, `named.rs`, `lend.rs`)
1. **`on_state` (`loops.rs:268-293`) does `n+1` sequential `self.a.sub` rewrites AND recomputes all `n+1` `first_and_rest` projections 12× per `while` loop**:
   - `library_loop` (`loops.rs:756-757`) calls `over_state` on 6 parts (`m`, `claim`, `decision`, `(whole, out)`, `less`, `(here, result)`) = **12 `on_state` calls**.
   - Each `on_state` calls `first_and_rest` `n` times (`block.rs:518` → `part_names` + `part("fst")` + `part("snd")` → `named_part` → `part_names` again → `whnf` → `project`, substituting tail types of size `O(n-k)` = `O(n²)` per `on_state`!), AND wraps `x` in `n+1` dummy `Lam`s and calls `self.a.sub(body, value)` `n+1` times sequentially (`O(n²)`).
2. **`pack_named` (`block.rs:499-510`) calls `self.paired` (`loops.rs:521` → `known_call(PAIR, "Pair::mk", ...)`) `n` times on every pack (4× per `while` loop)**:
   - Each `known_call("Pair::mk", ...)` allocates fresh metas `?A, ?B` and unifies `whole.1` (a size-`O(k)` nested `Pair` type) → `O(n²)` unification steps per `pack_named`!
   - `with_names` (`named.rs:46-60`) calls `carrier_level(ty, 0)` (recursing down the size-`n` `Pair` type) + `known_call("Pair::Named", ...)`.
3. **Eager speculative `Loop::repeat_rule` on every `while` loop (`loops.rs:938-978`)**:
   - Calls `known_call(LOOP, "Loop::repeat_rule", ...)` with 8 arguments whose types embed `state.ty` (size `O(n)`) even when `while_facts` is never queried after the loop!
4. **Bloated `closed_block(start, less, goal)` (`loops.rs:359`) & redundant `after_lets` (`block.rs:51-78`)**:
   - `loops.rs:359` wraps all `n+1` `lets` (`s0'..s15', i'`) around `less` (the `omega` proof), even though `less` only mentions `i`, duplicating all `n+1` updated terms inside the measure proof and enlarging `run::loop` & `run::loop_eq`!
   - `loops.rs:333-337` substitutes `n+1` slots one-by-one via `self.a.sub` into each candidate measure instead of a single `self.a.instantiate`.

#### Line-Numbered Implementation Blueprint (Area 2B)
1. **Direct O(1) `Pair::mk` / `Pair::fst` / `Pair::snd` helpers (`loops.rs:521`, `block.rs:499-521`, `named.rs:46-60`)**:
   - Add `direct_pair_mk((a, ta), (b, tb))` (parallel to `cons` at `loops.rs:523-529`): compute universe levels `la, lb` (O(1) for closed `u64`/`Nat`/known-level types, memoized in `pack_named`!), construct `Pair<la,lb>(ta, tb)` and `Pair::mk<la,lb>(ta, tb, a, b)` directly via `self.a.put`/`apply` with **zero metas and zero `known_call`/`unify`**.
   - Add `direct_pair_fst_snd(state, pair_ty)` in `block.rs:518`: peel `Pair::Named` once, match `Global(pair_id, ls)` with args `[a_ty, b_ty]`, and construct `Pair::fst(ls, a_ty, b_ty, state)` and `Pair::snd(ls, a_ty, b_ty, state)` directly without calling `part` / `named_part` / `project` / `decl_type` import!
   - In `with_names` (`named.rs:46-60`), construct `Pair::Named(ls, names_nat, ty)` directly when `level` is known (avoiding `known_call` unification).
2. **Precompute state projections ONCE + single-pass `instantiate` in `on_state` (`loops.rs:268-301, 740-785`)**:
   - Add `state_projections(state, by) -> Vec<E>` returning `[p_0, ..., p_{n-1}(, kept_proof)]` (computed once per `by` value in `library_loop` instead of 12×!).
   - Replace the `n+1`-iteration `Lam`+`sub` loop in `on_state` (`loops.rs:270-291`) with a single `self.a.shift(x, 1)` + single-pass **`self.a.instantiate_at(x, &projs)`** (using existing `Arena::instantiate` at `solve/mod.rs` — 1 DAG walk instead of `n+1` walks!).
   - Use the same single-pass `instantiate` for measure substitution at `loops.rs:333-337`.
3. **Prune unused `lets` in `closed_block(start, less, goal)` (`loops.rs:359`)**:
   - `whole` (`loops.rs:358`) already retains all `lets` for deferred conversions; `less` is only the termination proof, so pass only `lets` reachable from `less` or `goal` (or skip `after_lets` for pure `let`s already embedded in `whole`).
4. **Make `while_facts` (`Loop::repeat_rule`, `loops.rs:938-978`) lazy**:
   - Store a lightweight `PendingWhileFact { ctx_tys, call, wknown, p_fn, state_ty, start }` on `Elab` and only call `known_call("Loop::repeat_rule", ...)` if `tactics/facts.rs` / `condition.rs` actually consumes `while_facts` later in the same scope.

**Expected Win (Area 2B)**: `elab/while loop state` at `n=16`: **`38.8 ms` → `~8–12 ms`** (`3–5×` faster, slope drops from `~1.7` to `~1.15–1.25`), and cuts `elab:loops` overhead across `native::cli`, `std::cost::lower_bound`, and `native::examples::loops`.

---

## 3. Top Remaining `[NEAR-GAS!]` Silent Elab Cliffs

### Profile Diagnosis (`target/library-profile.json`)
| Declaration | Elab Steps | Total | Non-K | Kernel | Key Module Signal |
|---|---:|---:|---:|---:|---|
| `Native::product64` | `17.88M` | `1212.5 ms` | `1021.0 ms` | `191.5 ms` | `elab:retry_forward` `n=1` (`546 ms`!), vs `product32` `249k` (`28.5 ms`) |
| `Native::begins_system_below` | `16.90M` | `795.7 ms` | `237.1 ms` | `558.7 ms` | `kernel:questions` `601 ms`, `elab:retry_forward` `n=1` (`414 ms`) |
| `Aes::cipher_by` | `11.48M` | `703.3 ms` | `460.7 ms` | `242.6 ms` | `kernel:questions` `426 ms`, `retry_forward` `n=1`, `retry_certain` `n=1` |
| `Sees::copied` | `10.06M` | `987.6 ms` | `528.4 ms` | `459.2 ms` | **`kernel:questions` `647 ms` vs `kernel:declarations` `11.3 ms`!** |
| `Spread::halves_right` | `10.05M` | `686.5 ms` | `651.5 ms` | `35.1 ms` | Pure `elaborate`, `0` retries, `48 ms` `kernel:questions` |
| `PcmProof::step_op_sound` | `6.42M` | `1234.4 ms` | `1195.5 ms` | `39.0 ms` | **`186 ns/step`**! Siblings: `apply_call_args_summary` (`7.0M`/`992 ms`), `apply_call_args_len` (`6.3M`/`850 ms`) = **`3.08 s` total** |

### Five Shared Structural Fixes Covering All Six Cliffs (+ Siblings)

#### Fix 3A: Smart `Id`/`SEq` Side Ordering + `agree_by_arguments` Inside `unlike` → **Fixes `Native::product64` (`17.9M → <300k`) & helps `Sees::copied` / `begins_system_below`**
- **Root cause (`lib/native/machine/facts.hthr:217-218`, `solve/unify.rs:1126-1128`, `calls.rs:25-33`)**:
  - `mul_low(64, 128, by omega, ?a, ?b)` has inferred type `BitVec::resize(64, BitVec::mul(128, ?a, ?b)) = BitVec::mul(64, BitVec::resize(64, ?a), BitVec::resize(64, ?b))` vs expected `product_low(Size::b64, x, y) = BitVec::mul(64, Bits::sext(128, x).resize(64), Bits::sext(128, y).resize(64))`.
  - `solve/unify.rs:1126` visits `Id` children `[ty, lhs, rhs]` blindly left-to-right. On `lhs`, heads differ (`BitVec::resize` vs `product_low`) while `?a, ?b` are still unsolved. `unlike` (`calls.rs:25-33`) unfolds both to the shared head `BitVec::of_nat(64, ...)`, then **only** calls `try_arguments` (`trying = true`, cannot solve `?a, ?b`, returns `UNDECIDED`), so `unlike` unfolds `BitVec::of_nat(64)` into 64 `BCons` nodes × `BitVec::mul(128)` into 128 `BCons` nodes! Meanwhile `rhs` has identical heads (`BitVec::mul` / `BitVec::resize`) and would solve `?a, ?b` in ~20 steps!
- **Exact changes**:
  1. **`crates/elab-v2-arena/src/solve/unify.rs:1126`**: Add an explicit arm before the generic `(x, y)` fallback:
     ```rust
     (Id(ta, a1, a2), Id(tb, b1, b2)) | (SEq(ta, a1, a2), SEq(tb, b1, b2)) => {
         self.compare(module, ta, tb, d + 1, defer)?;
         let rhs_first = !self.same_rigid_or_flex_head(a1, b1) && self.same_rigid_or_flex_head(a2, b2);
         if rhs_first {
             self.compare(module, a2, b2, d + 1, defer)?;
             self.compare(module, a1, b1, d + 1, defer)?;
         } else {
             self.compare(module, a1, b1, d + 1, defer)?;
             self.compare(module, a2, b2, d + 1, defer)?;
         }
         Ok(None)
     }
     ```
     where `same_rigid_or_flex_head(x, y)` returns true if `self.alike_head(x, y)` (same `Global(id)`/`Rec(id)`/`Var(i)` head or either side `is_flex`) after `solved()`.
  2. **`crates/elab-v2-arena/src/calls.rs:27`**: Inside `unlike`'s `while` loop, when `i == j && self.same_head_levels(x, y)?`: after `try_arguments` returns `false`, if `self.eager && !self.trying && self.unsolved(x)? + self.unsolved(y)? != 0 && self.agree_by_arguments(module, x, y, d, defer)?`, return `Ok(None)`.
- **Invariant**: `agree_by_arguments` already sets `module.presumed.set(true)` and rolls back cleanly on failure, so `retry_certain` remains sound.

#### Fix 3B: Persistent Hole-Free Conversion Cache (`decided_closed`) Surviving `rollback` & `discard_steps` + `attempt` Early-Return Fix → **Fixes `Native::begins_system_below` (`16.9M`), `main_ok_system_below` (`6.5M`), `main_works_step_system_with` (`9.3M`), & slashes `kernel:questions` (`17.41 s`)**
- **Root cause (`solve/unify.rs:396-407, 798-816`, `solve/mod.rs:568-573, 607-618`, `lib/native/machine/main/elf.hthr:1935-1946`)**:
  - `begins_system_below` constructs a 10-field `Linux::Begins(...)` literal; 9 fields compare projections of `main_program_with(..., b1, ..., StackMode::system).at(bias)` vs `main_program_with(..., b2, ..., StackMode::system).at(bias)`.
  - `compare_here` (`unify.rs:805,814`) **only** caches `self.decided` when `if self.trying`! Normal (`!self.trying`) hole-free comparisons never populate `self.decided`.
  - Worse: `discard_steps` (`solve/mod.rs:615-617`, called after each field's `equate_in` whenever `nodes.len() - n >= 4096`) and `rollback` (`569, 572-573`) **wipe `self.decided`, `self.heads`, and `self.imported` completely**, even for hole-free nodes with index `< n` that were NOT discarded! So fields 2..9 re-unfold and re-ask K1 for the exact same `main_program_with` equivalence 9× (18× after `retry_forward`).
  - Also `solve/unify.rs:396-397` returns `attempt_once` when `slots.len() == trail.len()` or `unsolved(a) + unsolved(b) == 0` **before** line 402 checks `if self.expectant`, leaving `self.expectant = true` stale and bypassing `self.proving = true`.
- **Exact changes**:
  1. **`crates/elab-v2-arena/src/solve/mod.rs`**: Add `decided_closed: HashMap<(ExprId, ExprId), bool>` (keyed by unordered pair `(a.min(b), a.max(b))` for hole-free `!self.about[a].holes && !self.about[b].holes` with closed universe levels; retain entries with `a.index() < n && b.index() < n` on `rollback`/`discard_steps` unless any level meta was rolled back!).
  2. **`crates/elab-v2-arena/src/solve/unify.rs:797-816` & `779`**:
     - At the top of `compare_here` (right after `self.alike(a, b)`), check `decided_closed` when `!self.about[a].holes && !self.about[b].holes`.
     - Populate `decided_closed` on `compare_here` `Ok(None)` AND `ask_same` `Some(same)` (`unify.rs:779, 810, 1020`) whenever `!about[a].holes && !about[b].holes` and both have closed universe levels.
     - In `solve/mod.rs:568-573` (`rollback`) and `615-617` (`discard_steps`), retain `decided_closed` entries with `a.index() < n && b.index() < n` (and retain `self.heads` entries `(k, v)` with `k.index() < n && v.index() < n && !about[k].holes && !about[v].holes` during `discard_steps`!).
  3. **`crates/elab-v2-arena/src/solve/unify.rs:395-407`**: Move the `if self.expectant` check (clearing `self.expectant = false`) **above** lines 396-397 so `expectant` never leaks across calls and `proving` activates cleanly.

#### Fix 3C: Try `turned_to` Before `fit_starved` Abort + Structural Same-Head Swap in `crossed()` → **Fixes `Aes::cipher_by` (`11.5M → <300k`)**
- **Root cause (`lib/std/crypto/aes.hthr:687`, `retry.rs:15, 71-80, 104`, `tactics/calc.rs:185-191`)**:
  - `eq_congr(cong_fn(round, so_far), same_at(round_key(w), by omega, _, _))` has inferred type `round(s, round_key(w, ?a, ?pa)) = round(state(k), round_key(w, ?b, ?pb))` against closed expected type `round(state(k), round_key(w, Succ(k), there)) = round(s, round_key(w, k + 1, ...))`.
  - `crossed()` (`calc.rs:190`) returns `false` because `from` has open holes `?a, ?b, ?pa, ?pb`.
  - `fits_goal` (`retry.rs:68`) runs `equate(u, t)` capped at `FIT_TRIAL = 500_000`, which unfolds AES `round` until hitting `fuel`.
  - **`retry.rs:76-78` immediately sets `self.fit_starved = true` and returns `Err(e)` BEFORE `retry.rs:104` (`turned_to`) ever runs!** Then `lib.rs:436-460` falls into uncapped `check_once`, burning 10M steps before getting `"type mismatch"` and finally calling `turned_to` at `retry.rs:104` (which succeeds immediately!).
- **Exact changes**:
  1. **`crates/elab-v2-arena/src/retry.rs:72-79`**: On `Err(mut e) if e.message == "fuel" && !stop`: if `!is_arg`, before setting `self.fit_starved = true` and returning `Err(e)`, check if `self.turned_to((x, u), t, d)?` succeeds (bounded to `200_000`, which already checks `Id` + `unsolved(t) == 0` at `calc.rs:157`). If `Some(flipped)`, return `Ok(flipped)`!
  2. **`crates/elab-v2-arena/src/tactics/calc.rs:185-191` (`crossed`)**: Also detect open-hole same-head argument swap: when `a, b, x, y` share the same `Global(id)` head with arity `k >= 1` (`round(s, ...)` vs `round(state(k), ...)`), if there exists an explicit argument position `p` where `alike(a_args[p], y_args[p]) && alike(b_args[p], x_args[p]) && !alike(a_args[p], x_args[p]) && !alike(b_args[p], y_args[p])` (and `unsolved(to) == 0`), return `Ok(true)`.

#### Fix 3D: Defer Continuation Lambdas with Open Codomain Metas + Allow `agree_by_arguments` to Defer in `patient` Mode → **Fixes `Sees::copied` (`10.1M`) & `Spread::halves_right` (`10.05M`)**
1. **Continuation lambda deferral (`crates/elab-v2-arena/src/lib.rs:539, 887-897`) → Fixes `Sees::copied` (`10.1M` / `988 ms`, `459 ms` `kernel:questions`)**:
   - **Root cause (`lib/x86/Thread/Insn/Elements.hthr:543`)**: `then(_, find, found, λ locs at => then(_, s.aliased(...), ..., λ b e => ...))` passes `_` (`?k`) as the monadic continuation. For the 4th arg `λ locs at => ...`, its expected type is `∀ locs, D(locs) → Sees(..., ?Q, ?k(locs))`. The parameter *domains* are closed, so `has_open_domain` (`lib.rs:887`) returns `false`! `argument` therefore checks the huge nested lambda body via `first_tried` **before** the outer goal solves `?k` and `?Q`.
   - **Exact change (`lib.rs:539` & new helper `has_open_codomain_app` at `lib.rs:897`)**:
     Extend the deferral guard at `lib.rs:539`:
     ```rust
     X::Lambda(ps, _) if !self.a.arguments_need(rest.rest, d)?
         && (self.has_open_domain(ps, t, d)? || self.has_open_codomain_app(ps, t, d)?) => self.a.fresh(self.ctx, t)?,
     ```
     where `has_open_codomain_app(ps, t, d)` peels `ps.len()` `Pi` binders from `t` to reach `cod`, and returns `true` iff `self.a.unsolved(cod)? != 0` AND `cod` contains a flex term `?m(... Var(i) ...)` applied to one of the lambda's own parameters (`i < ps.len()`) (or `self.a.open_head(cod)`).
2. **Allow `agree_by_arguments` to keep deferred constraints when `self.patient == true` (`crates/elab-v2-arena/src/calls.rs:226`) → Fixes `Spread::halves_right` (`10.05M` / `687 ms`)**:
   - **Root cause (`lib/native/machine/lanes/shorter.hthr:225`, `calls.rs:226`, `solve/unify.rs:430`)**:
     Comparing `?u(j / 2).lane(64, j % 2).resize(32)` vs `both_at(...).lane(64, j % 2).resize(32)` reaches non-Miller-pattern `?u(j / 2) =?= both_at(...)` and calls `wait()`, incrementing `open_other()`. Even in `self.patient = true` mode (`unify.rs:430`), `calls.rs:226` rejects `self.open_other() <= open`, forcing `.resize(32)` / `.lane(64, l)` to unfold into 32×64 `BCons` spines for 10M steps!
   - **Exact change (`crates/elab-v2-arena/src/calls.rs:226`)**:
     Change `if matches!(result, Ok(true)) && self.open_other() <= open` to:
     `if matches!(result, Ok(true)) && (self.patient || self.open_other() <= open)`.

#### Fix 3E: Memoize `values::fits` / `known_type` / `neutral_type`, Guard `rw`'s `with_calls` on Non-Recursive Functions, and Fuse `about_old`/`carried` → **Fixes `PcmProof::step_op_sound` (`1.23 s`), `apply_call_args_summary` (`0.99 s`), & `apply_call_args_len` (`0.85 s`) — `3.08 s` combined!**
- **Root causes (`values.rs:171-247, 364-376`, `tactics/step.rs:403-414, 495-571, 636-759`, `nominal/matrix.rs:258-298`)**:
  1. **`values.rs:182-247` (`fits` + `known_type`)**: unmemoized binary `App(f, a)` recursion re-infers `known_type(f)` at every node in the spine (`O(k²)`) and re-infers 150-line minor arms that don't even mention `v`!
  2. **`tactics/step.rs:517, 532-571` (`with_calls`)**: runs unconditionally even when `id` is NOT recursive (`step_op`), or matches against unrelated `Rec`/`ElimNat` nodes.
  3. **`tactics/step.rs:403, 413, 414`**: calls `abstracted(goal, from)` 3× and runs unmemoized `neutral_type` separately in `about_old` and `carried`.
- **Exact changes**:
  1. **`crates/elab-v2-arena/src/values.rs:171-247`**: Add `fits_memo` + `type_memo`; peel full `App` spines once via `head_args(x)` (`O(k²)` → `O(k)`); skip `known_type(arg)` & `equal_within` when `!depends_on(arg, v) && !depends_on(dom, v)` (already well-typed before `abstracted`!).
  2. **`crates/elab-v2-arena/src/tactics/step.rs:517, 532-571`**: Inspect `module.definitions[id]` once; skip `with_calls` completely for non-recursive fns; for recursive fns, filter `places` to matching `target_rec` / `ElimNat` and compare cheap non-minor args before huge minor arms.
  3. **`crates/elab-v2-arena/src/tactics/step.rs:403-414, 592-759`**: Compute `abs_goal = self.a.abstracted(goal, rule.from)?` once and share `type_memo` across `stays_old` and `carry`.

---

## Summary Implementation Order & Combined Expected Impact

| Wave Step | Files | Expected Impact | Risk / Trust-Base |
|---|---|---|---|
| **1. `elab:lift` (`1A`–`1D`)** | `k1-arena/src/{arena,facts,wire,wire_v2}.rs`, `elab-v2-arena/src/{lift,module}.rs` | **`-8.2 to -8.7 s`** (`elab:lift` `9.71s → ~1.2s`), `lower_bound` `-330 ms` | Zero `k1` changes; `size_of::<Node>() == 32` preserved |
| **2. `[NEAR-GAS!]` Core (`3A`–`3D`)** | `elab-v2-arena/src/{solve/unify,solve/mod,calls,retry,lib,tactics/calc}.rs` | **`product64` `17.9M → <300k` (`-1.15s`)**, **`begins_system_below` `16.9M → ~2M` (`-0.6s`)**, **`cipher_by` `11.5M → <300k` (`-0.65s`)**, **`Sees::copied` `10.1M → ~1.5M` (`-0.7s`)**, **`halves_right` `10.0M → ~400k` (`-0.6s`)**, plus **`-4 to -8 s`** library-wide in `kernel:questions` & `elaborate` | Preserves `retry_certain` / `presumed` & `rollback` invariants |
| **3. `values::fits` + `rw` (`3E`)** | `elab-v2-arena/src/{values,tactics/step}.rs` | **`step_op_sound` + `apply_call_args_{len,summary}` `3.08s → ~0.4–0.6s`** (`-2.5s`+), broad `native::resource` & `match` speedup | Purely elaborator-side; K1 still verifies all terms |
| **4. `decreases` & `loops` (`2A`–`2B`)** | `elab-v2-arena/src/{decreases/walk,decreases,condition,loops,block,named}.rs` | **`elab/decreases wf recursion` `302.7ms → ~35ms`, slope `1.93 → ~1.1`, `13.3 → ~2 KB/arm`**; **`elab/while loop state` `38.8ms → ~10ms`** | Zero new axioms/kernel rules; pure K1 `Bool::rec`/`Rec` congr helper |
