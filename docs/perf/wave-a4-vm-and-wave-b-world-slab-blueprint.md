# Kernel VM (Wave A4) & Cross-Module `World` Slab / Sub-30ms Warm Check (Wave B) — Forensic Blueprint

*(Research blueprint for Wave A4 + Wave B against `master` `1ab363b1` / `fc5bfd43`, workspace lint `unsafe_code = "forbid"` in `Cargo.toml:28-29`. `crates/k1` remains untouched as the offline auditor.)*

---

# PART 1 — Wave A4: Safe-Rust Kernel VM (`crates/k1-arena/src/{vm.rs, value.rs, judge.rs, calls.rs, recheck.rs}`)

## 1A. Supporting `Src::Node` and Open / Neutral Terms Under Binders (`!self.vm.ctx.is_empty()`)

### Root Causes of Current Bypasses & Bailouts
1. **Explicit open-term guard (`vm.rs:2783-2785`)**:
   `if n.loose_bvars > 0 && !self.vm.ctx.is_empty() { return Ok(None); }` skips **every** open `Src::Term(e, env)` under binders. This forces every `by bv_decide` proof (e.g. `lib/std/tactic/bv/clause.hthr:131-360`, where `BvDecide::outcome(P, other, steps).set.to_nat() = 0` lives under theorem binders `x, y, h` even though `P.world` / `Val::Var` are never forced!) and most of the 710 kernel-dominated decls (`52.69 s`) straight back to slow NbE.
2. **Explicit `Src::Node` guard (`vm.rs:2807-2810`)**:
   `Src::Node(tag @ (App | Fst | Snd | ElimNat), xs) if self.vm.ctx.is_empty()` skips all `Src::Node` heads under binders. Worse, `calls.rs:94,122` (`unlike` / `project`) → `value.rs:697-698` (`unfold`) turns `Def` calls and `StructProj`s into `Src::Node(App, ...)` chains before calling `force()`, so reducible calls under binders hit `Src::Node(App)` and bypass the VM completely.
3. **`Arena::doubts` / `recheck()` isolation gap (`vm.rs:2712`, `recheck.rs:22`)**:
   `recheck.rs:22` sets `self.vm.whole = true` **without** setting `self.vm.in_vm_recheck = true` and calls `infer_node` → `force`. `try_vm_force` (`vm.rs:2712`) currently checks `self.open.is_some() || self.vm.in_vm_recheck` — it **must** also check `|| self.vm.whole` so `recheck()` always runs pure NbE.
4. **Why naive removal of `vm.rs:2783` & `2807` fails or slows down**:
   - Under binders, `infer_value`/`same_term` force millions of trivial neutral `Var(i)` / `App(Var(i), ...)` / type apps (`List A`, `BitVec n`).
   - `lift_open_term` (`vm.rs:2926-2952`) calls `compile_open_cached(e, 0)` → `collect_free` (`vm.rs:1161`, walks up to 262k AST nodes). In `bv_decide`, `steps`/`hints`/`clauses` are 10k-node open constructor trees + 500-deep `let`-chains (`App(Lam, arg)`); compiling every open sub-AST would thrash compile caches and hit `collect_free` limits.
   - `MAX_LIFT_DEPTH = 16` (`vm.rs:2956, 2976-2980`) bails whenever `unfold` produces an `App` spine with >16 args.
   - Four concrete bailouts fire on open/neutral terms:
     1. `vm.rs:6505-6507`: `readback_val` bails if a lifted `Val::Bind { tag: Lam, .. }` (`is_lam_body == true`) escapes unapplied.
     2. `vm.rs:3098-3123` & `4968-4979`: `lift_nbe_val` falls back to `TAG_NBE(orig)` for `Val::App` with stuck `Val::Node` head, and `apply_one` bails on `TAG_NBE` unless closed `Lam`.
     3. `vm.rs:3257-3259` & `5067-5072`: `VmThunk::RecIh` pushes `u64::MAX` placeholders for `indices > 0` (`BitVec`, `Vec`, `Fin`), causing `copy_cont_pap_to_heap` to bail whenever `RecIh` gets stuck on neutral `Val::Var`.
     4. `vm.rs:2985-2986`: `lift_nbe_thunk` bails on `Src::Node(ElimNat)` when `add_step.is_some()`.

### Ready-to-Code Design for 1A
1. **Guard & Fast Head-Peek Filter (`vm.rs:2712`, `2765-2820`)**:
   - Line `2712`: change guard to `if self.open.is_some() || self.vm.in_vm_recheck || self.vm.whole || !self.vm.vm_enabled { return Ok(None); }`.
   - Remove the `!self.vm.ctx.is_empty()` skip at `2783-2785` and `if self.vm.ctx.is_empty()` at `2807`.
   - Add a zero-alloc, O(spine ≤ 64) `is_vm_worthwhile(t: T) -> bool` pre-check when `!self.vm.ctx.is_empty()`:
     - For `Src::Term(e, env)`: peel `App` spine (max 64) to head `h`. Return `false` if:
       - `h` is `Var(i)` and `env[i]` is already settled to `Val::Var(_)` or stuck non-reducible;
       - `h` is `Const(cid)` with `body.is_none()` and NOT a saturated `StructProj` (`argc > params`) or saturated `Rec` (`argc > prefix + indices`) or `Fast` op;
       - `h` is `ElimNat`/`Fst`/`Snd` whose scrutinee is `Var(i)` settled to `Val::Var(_)`.
       - Otherwise `true` (e.g., `BvDecide::outcome`, `Def` calls, `App(Lam, arg)`, saturated `Rec`/`StructProj`, `ElimNat`).
     - For `Src::Node(App, xs)`: iteratively peel `Src::Node(App, [f, x])` (max 64) to `(head_t, argc)`. Return `false` if `head_t` is settled `Val::Var(_)` or non-reducible `Val::Const` (not saturated `StructProj`/`Rec`), or `Src::Term` failing the check above. **Never** skip just because an argument is `Val::Var(_)` (needed by `same_eta` and `bv_decide`!).
2. **`VmThunk::OpenAst { expr: E, env: N }` (replaces eager `compile_open_cached` for open data trees & `let`-chains)**:
   - Add variant `OpenAst { expr: E, env: N }` to `VmThunk` (`vm.rs:140`, 8 bytes — keeps `size_of::<VmThunk>() == 24`).
   - Add transaction-local `open_ast: HashMap<(E, N), VmVal>` on `VmExec` (cleared in `reset_persistent`) for DAG sharing of identical `(e, env)` subterms.
   - Generalize `enter_ast` (`vm.rs:4496-4755`) into `enter_term(&mut self, mut cur: E, mut env: Option<N>, ls: LSlice)`:
     - `Var(i)`: `let t = self.entry(env.unwrap(), i)?;` (preserves exact `i/16` fuel & NbE sharing of `Val::Var(lvl)`!) → `VmVal::nbe(t)` and force via `TAG_NBE`.
     - `App(Lam(_, body), arg)` (`let`-chain): `let t = self.delay(arg, env)?; env = Some(self.vm.extend(env, t)?); cur = body; continue;` — O(1), zero closure alloc, zero compilation!
     - `Const(cid)` with `body.is_some()` and `ls` closed: jump straight to precompiled `Arena::vm_code` (`call_def`), pushing remaining `App` args as `VmThunk::OpenAst { expr: arg, env }`!
     - Data constructors (`Ctor`, `Pair`, `Succ`, `Zero`, `NatLit`, `NatBig`, `Sort`, `Pi`, `Sigma`, etc.): build `VmVal` directly in O(1) with `OpenAst` children — **zero compilation** for 10k-node `bv_decide` `Steps`/`Hints`/`Clause` trees!
     - Open `Lam`: compile lazily on demand via `compile_open_cached(cur, 1)` — and accelerate `collect_free` (`vm.rs:1161`) by using `Node::free_mask()` (`arena.rs:86`, O(1) bitmask!) whenever `n.loose_bvars <= 63` instead of walking the AST DAG!
   - **`readback_val` for unforced `VmThunk::OpenAst { expr, env }` (`vm.rs:6400+`)**:
     - One line: `let t = self.delay(expr, env)?;` — preserves the exact original `env: N`, eliminates dummy-env readback corner cases (`build_readback_env_ts`), and guarantees 100% parity with `Values::open` / `reused` / `spell` / `quote`.
3. **Iterative `Src::Node(App, ...)` Spine Lifting (`vm.rs:2956-2980`)**:
   - Peel `Src::Node(App, [f, x])` in a flat loop collecting `args` (no recursion depth increment per arg). At root (`vm_eval_root`), push `VmCont::ApplyArg` frames directly without allocating intermediate `VmThunk::App` cells.
4. **Fix All 4 Open/Neutral Bailouts + 2 Cache-Consistency Bugs**:
   - **Bailout 1 (`vm.rs:3073-3096, 6505-6507`)**: In `lift_nbe_val` for `Val::Bind { tag: Lam, .. }`, append `orig_v.0` as an extra heap word on the `TAG_CLOSURE` (`is_lam_body == true`). In `readback_val` (`6505-6507`), when `applied == 0`, return `orig_v` in O(1) instead of `Bail`.
   - **Bailout 2 (`vm.rs:3098-3123, 4968-4979`)**: In `lift_nbe_val` for `Val::App(h, arg)`, recursively lift `h` (handling `Val::Node` heads, not only `Val::Const`/`Val::Var`). In `apply_one` (`4968-4979`), when forcing `TAG_NBE(t)` yields a settled stuck value (`Val::Var`, stuck `Val::App`/`Val::Node`), wrap as `make_node(App, &[f, arg])` instead of bailing.
   - **Bailout 3 (`vm.rs:3257-3259, 5067-5072`)**: For `VmThunk::RecIh` with `indices > 0` (`BitVec`, `Vec`, `Fin`), on the cold stuck path (`copy_cont_pap_to_heap` when `RecIh` hits neutral `Val::Var`), materialize the actual index args from `FieldDecl::Rec { indices, .. }` / `self.templates(ctor_id)` (matching existing `readback_val` logic at `vm.rs:6787-6802`) instead of bailing on `u64::MAX` placeholders.
   - **Bailout 4 (`vm.rs:2985-2986`)**: In `lift_nbe_thunk` for `Src::Node(ElimNat)` with `add_step = Some((c, step_env))`, lift `c` via `OpenAst { expr: c, env: step_env }` instead of bailing.
   - **Cache bug 1 (`vm.rs:5460-5464`)**: In `gather_vm_nat`, when collapsing `TAG_PLUS` heap words in place, evict `v.0` from `val_rb_v` and `val_rb_t` so stale readbacks cannot be served.
   - **Cache bug 2 (`vm.rs:4081`)**: Store `raw_p` (not forced `p`) in stuck `Fst`/`Snd` node construction to preserve thunk sharing.

---

## 1B. Slashing Per-Step Interpreter Overhead (`30–49 ns/step` → Target `8–15 ns/step`)

### Measured Bottlenecks Across All Three Workloads
| Workload | Current Cost | Root Causes Found in `vm.rs` |
|---|---|---|
| `kernel/closed bitvec loop` (`scale.rs:693-716`, `mix(n, acc)`) | `1.4 µs/n` (`30 steps/n`, `47 ns/step`) | (1) `PAYLOAD_MASK = 2^60 - 1` (`vm.rs:625-640`): **93.75%** of 64-bit `u64`s miss `TAG_NAT_SMALL`, SipHash-probe `big_nat_intern`, and `malloc` `Box<[u64]>`. (2) `FastCall(Op::Mul)` (`vm.rs:3759`) only handles `TAG_NAT_SMALL * TAG_NAT_SMALL` with `u64::checked_mul`, so 93.75% of 64-bit multiplies exit the bytecode loop, allocate 3 `Vec<u64>`s, and probe `big_nat_intern`! (3) `SwitchNat` allocates `VmThunk::ElimNat` + partial `TAG_CLOSURE` per iteration because `mix`'s accumulator `acc` is a higher-order `ElimNat` lambda. |
| `Native::pass_ok` (`lib/native/examples/pass.hthr`, 17M steps) | `44 ns/step` | (1) `BranchRec` (`vm.rs:2591`) forbids recursive inductives (`!any_rec`), so `List`, `Way`, etc. fall back to `SwitchRec` (pushes all `prefix` closures, exits inner loop, copies `cont_args`, does 2 `db.kinds` HashMap lookups per cons cell, allocates `rec_env` + `VmThunk::RecIh` + partial closure!). (2) 24-byte `VmOp` + 3 pointer chases per op (`units[frame.unit].code[frame.pc]`). (3) Unfused `LoadSlot + Force`, per-op `Fuel::charge(1)` through `&mut Fuel`. |
| `bv_decide` (`lib/std/tactic/bv/clause.hthr`, 200–4000-bit clauses) | Bypasses VM under binders; even closed, slow on `TAG_WORD_BIG` | `FastCall` for `WordOp::Zip` (`vm.rs:3913-3945`), `ToNat` (`3801-3809`), `OfNat` (`3772-3799`) **only** handle `width <= 64`! Every multi-limb `Literals(P)` op (`and_not`, `bor`, `to_nat`, `of_nat`) exits the loop into `compute_vm_word` → **5 `Vec<u64>` heap allocs per op** (`word_limbs` called twice in `6029-6030` AND `6164-6165` + `res = vec![0; want]`), even when `known_mask == 0x0f` in `gate_memo` or `and_not` produces 0! |

### Concrete Safe-Rust Optimizations (Ordered by ROI)

1. **Zero-Alloc `u64`/`u128` `Nat` & Inline `TAG_WORD_BIG` Fast Paths (Immediate 3–6× on `bitvec loop` & `bv_decide`)**:
   - **`make_nat_u64` (`vm.rs:625-640`)**: Stop hash-interning 1-limb big nats (`n >= 2^60`) in `big_nat_intern`! Just bump-push 2 words `[1, n]` onto `rt.heap` (`TAG_NAT_BIG`). Add `make_nat_u128(lo, hi)` (1-limb or 2-limb `[2, lo, hi]` bump-push, zero `Vec`, zero `HashMap`).
   - **`FastCall(Op::Mul | Add | Sub | Div | Rem | Pow)` (`vm.rs:3730-3771`)**:
     - Handle ANY `nat_as_u64` (`TAG_NAT_SMALL` OR 1-limb `TAG_NAT_BIG`) inline:
       - `Op::Mul`: `(x as u128) * (y as u128)` → `make_nat_u128(prod as u64, (prod >> 64) as u64)`.
       - `Op::Add`/`Sub`/`Div`/`Rem`: accept 1-limb `TAG_NAT_BIG` without leaving the inner loop.
       - `Op::Pow`: inline `base == 2 && exp < 64` (`1u64 << exp`) and `exp < 128` (`make_nat_u128`), and small `u128` binary exponentiation.
   - **Zero-Alloc `TAG_WORD_BIG` Slice Ops (`vm.rs:3772-3945, 6020-6180`)**:
     - Add `word_limbs_slice<'a>(&'a self, v: VmVal) -> &'a [u64]` borrowing directly from `rt.heap` (no `Vec<u64>`).
     - Handle `TAG_WORD_BIG` directly inside `FastCall`:
       - **`WordOp::Zip`**: Look up `(gate_memo)` first; if `known_mask == 0x0f`, skip the `mc` bitmask discovery pass completely! Single-pass directly into `rt.heap` (`let base = rt.heap.len();`), trimming trailing zero limbs. Specialize the 4 hot 2-bit truth tables (`0x02` = `a & !b`, `0x0e` = `a | b`, `0x08` = `a & b`, `0x06` = `a ^ b`) before falling back to generic `out_bits`.
       - **`WordOp::ToNat`**: If `len == 0`, return `VmVal::nat_small(0)` in 1 branch! If `len == 1`, `make_nat_u64(limbs[0])`; if `len >= 2`, copy slice straight to `TAG_NAT_BIG` on `rt.heap`.
       - **`WordOp::OfNat`**: Mask `nat_limbs_slice(x)` to `width` bits directly into `rt.heap` (no `Vec<u64>`).

2. **Extend `BranchRec` to Simple Recursive Inductives (`vm.rs:2580-2665`, `3950-4050`)**:
   - Currently `vm.rs:2591` rejects `BranchRec` whenever `any_rec == true`, killing `List`, `Way`, `Hints`, `Steps`, `Learned`, `BitVec`.
   - Allow `BranchRec` whenever every recursive field is `FieldDecl::Rec { tele, .. }` with `tele.is_empty()` (covers 99%+ of inductive recursion in Heather!).
   - Extend `BranchRecArm` with `rec_fields: Box<[(u16, u16)]>` (`(field_slot_idx, rec_member_idx)`) and `site.is_word_ind: bool`.
   - At runtime, **inside the inner bytecode loop** (no loop exit, no `db.kinds` HashMap lookup, no `MakeClosure` for every arm!):
     - Force target; if `TAG_WORD_SMALL`/`BIG` and `site.is_word_ind`, call `open_vm_word` inline.
     - Dispatch directly to `arm.chunk` via `ctor_tag = ctor_id - first_ctor`.
     - For each `(f_idx, member)` in `arm.rec_fields`: push `VmThunk::BranchRecIh { unit, site, saved_prefix_env, child }` (or direct chunk call when `ih` is forced immediately, eliminating `RecIh` + `rec_env` + partial `TAG_CLOSURE` completely!). Cold stuck path stays in `stuck_chunk`.
   - **Strict Accumulator `TailNatLoop` for `SwitchNat` (`mix(n, acc)` in `kernel/closed bitvec loop`)**:
     - When `SwitchNat` has `argc == 1`, exact numeral `rest.is_none()`, and `step` is `\k ih acc -> ih (body(k, acc))` (syntactic tail-call of `ih` with `base` and `body` head-strict in `acc`): run a tight `for k in 0..n` loop in-place updating `acc` directly in the slot without allocating `n` nested `VmThunk::ElimNat` + `TAG_CLOSURE` frames (charging exact identical per-step fuel).

3. **8-Byte `VmOp` + `VmRuntime` Borrow Split (`vm.rs:197-231, 470-550, 3500-3560`)**:
   - Shrink `VmOp` from 20–24 bytes to **8 bytes** (`static_assert!(size_of::<VmOp>() == 8)`) by moving inline metadata of `StructProj`, `SwitchRec`, `FastCall`, `CallDefPoly` into compact side tables on `CompiledUnit` indexed by `u16`.
   - Split `VmRuntime` into `VmUnits { units: Vec<Arc<CompiledUnit>>, def_fast: Vec<DefFastEntry> }` and `VmExec { frames, slots, conts, heap, thunks, ... }`: keep `cur_code: &[VmOp]`, `pc: usize`, `slot_base: usize`, `cur_unit_idx: u32` in local registers.
   - Add flat `DefFastEntry` (16 bytes) indexed by `def_id` so `CallDef0` skips `db.prefix[id]`, `vm_code` HashMap lookup, and `unit_memo_state` indirection.

4. **Fused Superinstructions & Eliminated Stack Churn**:
   - `LoadForce(u16)`: fuses `LoadSlot(s); Force`; when `slots[slot_base + s]` is a `TAG_THUNK` that settles to `Done(inner)`, writes `inner` back into `slots[slot_base + s]`.
   - `StructProj` cold `stuck_chunk` + fused `ProjSlot { slot: u16, site: u16, tail: bool }`: on the 99.9% constructor fast path, never evaluates/pushes/discards type `params`.
   - Inline `SwitchNat { mode: PairedStep, argc: 1 }` fast path for `TAG_NAT_SMALL` (`Nat::eq_bool`, `Nat::le_bool`, `Nat::sub`) directly inside the inner loop.
   - Note on `MakeSucc`: keep lazy `TAG_PLUS(1, x)` so `whnf(Succ(0)) == Succ(0)` matches `k1::Env::whnf`!
   - In-place `CallChunk` avoiding `scratch_args` copy when `!tail`.

5. **Exact Register-Local Batched Fuel (Zero `crates/k1` Changes, 100% Tick-Exact)**:
   - Keep `const FUEL_BATCH: u64 = 1024;` and locals `mut batch_rem: u64`, `mut batch_taken: u64` inside `vm_eval_root`:
     - Refill: `let take = self.f.remaining().min(FUEL_BATCH); batch_rem = take; batch_taken = take;`.
     - Hot charge macro `charge_fast!(cost)`:
       ```rust
       if batch_rem >= cost { batch_rem -= cost; }
       else {
           let spent = batch_taken - batch_rem + cost;
           batch_rem = 0; batch_taken = 0;
           self.f.charge(spent as usize)?; // exact OOF error at exact tick
           let take = self.f.remaining().min(FUEL_BATCH);
           batch_rem = take; batch_taken = take;
       }
       ```
     - Flush helper `flush_fuel!()` called before **every** exit, bail, or cold helper (`enter_term`, `call_def`, `MemoCall`, `count_opened`, big-int/word helpers, readback).

### Wave A4 Verification Plan
- `scripts/test` (includes `crates/k1-arena/tests/vm.rs` + `crates/k1-modules/tests/remembered.rs` with `Build::doubting()`).
- Add targeted unit tests in `crates/k1-arena/tests/vm.rs` exercising: (a) open `Src::Term` & `Src::Node` under binders with neutral `Val::Var`, (b) `bv_decide`-shaped open `Clause`/`Steps`/`TAG_WORD_BIG` terms under binders, (c) stuck `RecIh` with `indices > 0`, (d) `u64 >= 2^60` `Op::Mul`/`Add`, (e) `recheck()` (`self.vm.whole = true`) isolation, (f) exact `Fuel` parity vs `vm_enabled = false`.
- `scripts/kernel-damage --fast` and `scripts/kernel-mutants --kind chosen vm.rs`.
- Update `docs/trust-base.md` fast-kernel shortcuts table (`vm.rs` row).

---

# PART 2 — Wave B: `GlobalId` Shared Immutable `World` Slab + Sub-30ms Warm Check

## Why 81.3 s (21.8%) Cold & 408 ms Warm Happen Today

### Cold Build Cross-Module/Cache Tax (`81.3 s` / `372.5 s` total)
Every one of the 1,877 modules creates an isolated `Module` + `k1_arena::Arena` with its **own dense `0..N` slot numbering** (`ImportPlan.slots`, `k1-modules/src/lib.rs:1727-1790`), forcing **2.74M imported declarations** to be re-instantiated and torn down:
1. **`kernel:imports` (20.5 s)** — `facts.rs:833-960` (`instantiate_canon_nodes_into`) + `facts.rs:1616-1811` (`import_verified_term`/`block`): remaps every `Const(cid)` and re-interns/copies every `Node`, `Level`, `args`, `Kind`, `Fast`, `WordType`, and recompiles `vm_code` into each importer's private `Arena`.
2. **`write cache` (16.7 s) + `export` (6.8 s) = 23.5 s** — `storage.rs:1524-1603` (`capture_own_verified`), `storage.rs:1825-1960` (`materialize` / `encode_from_arena`), `lib.rs:872-957` (`export_roots` / `encode_remote_root`): re-walks every own decl 3×.
3. **`load imports` (14.8 s)** — `lazy.rs:655-834` + `elab-v2-arena/src/hydration.rs:439-574`: remaps `seg_slot → local_slot` and inserts 2.74M entries into 15+ per-module `HashMap`s (`module.rs:3-80`).
4. **`other` / drop (11.9 s)** — freeing 1,877 huge `Arena` + `Module` `HashMap`/AST copies.
5. **`plan imports` (7.2 s) + `index imports` (2.2 s) = 9.4 s** — `lib.rs:1727-1835` + `registry_cache.rs` + `lazy.rs:365-500`: rebuilds transitive `ImportPlan.slots`, `Arc<Slots>`, `RegistryView`, `visibility`, and `MentionTable` CSR per module.

### Warm Check Tax (`408 ms` total)
1. **`read files` (330 ms)** — `k1-cli/src/check.rs:56-59` → `project.rs:287-289` → `files.rs:433-460`: reads **all 1,877 `.hthr` files (29 MB)** into `String`s, calls `fs::canonicalize()` on every path + import, and runs `syntax::parse_imports(&text)` on all 1,877 files just to reconstruct the import graph.
2. **`read receipts` (130 ms)** — `k1-modules/src/lib.rs:2027-2051`: runs pure-Rust SHA-256 `digest(file.source.as_bytes())` over **all 29 MB** (`lib.rs:2040`), opens/checksums `receipts.idx`, decodes all 1,877 `Receipt` structs, and computes 1,877 `receipt::stamp` SHA-256 hashes in `schedule.rs:243`.

---

## Phased, Sound Wave B Implementation Plan

### Phase B1 — Sub-30ms Warm Check (`408 ms → ~10–20 ms`, Standalone, Zero Kernel Changes)
*100% safe Rust (`unsafe_code = "forbid"`): `receipts.idx` is only ~400 KB (`fs::read` from page cache takes ~0.2 ms); the 408 ms is reading+hashing 29 MB of `.hthr` sources and decoding 1,877 `Receipt`s.*

1. **Workspace Build Snapshot Manifest (`warm.manifest` under versioned cache dir, e.g. `crates/k1-modules/src/manifest.rs`)**:
   - Written atomically (`storage::publish`) at the end of `schedule::run` (`schedule.rs:631`) after `flush_packs` + `flush_receipts` succeed with zero failures.
   - **Header**: magic + format version + `KEY` (checker version) + `roots_fingerprint` (sorted root paths + `strict` + entry set hash) + `own_receipts_idx_sum: u64` + `lib_receipts_idx_sum: u64` + entry count + trailing `store::checksum` (`u64`).
   - **Per-module fixed/compact record** (in topological `order`): `canon_path`, `stat_stamp` (`(mtime_sec, mtime_nsec, size, ino, dev, ctime_sec, ctime_nsec)` on Unix; `(mtime, size)` fallback), `module_name`, `is_entry`, `is_library`, `text_hash`, `receipt_stamp`, `offer`, `imports: &[u32]`, `has_warnings`, `tests_checked`, `declared_len` / `warning_count` (warnings in tail block).
2. **Fast Warm Entry Point (`k1-cli/src/check.rs:56-76` + `k1-modules/src/files.rs` + `lib.rs:1993-2065`)**:
   - Before calling `work.sources()` (`files::discover_every`), `check.rs` calls `k1_modules::try_warm_check(...)` (skipped if `--recheck`, `--wire-out`, `--replay`, `--audit`, or `trace::rechecks` active):
     1. Read `warm.manifest` (~180 KB, <0.3 ms) and verify checksum, `KEY`, roots, entry list, and `receipts.idx` header checksums.
     2. **Parallel `stat` pass** (`schedule::map` over 1,877 paths calling `fs::metadata(&path)` — **~2–5 ms wall**).
     3. **100% stat match**: zero `fs::read_to_string`, zero `canonicalize`, zero `parse_imports`, zero 29 MB SHA-256, zero `Receipt` decoding → **~8–18 ms total wall time**.
     4. **Partial stat miss (1-file edit)**: ONLY read + `parse_imports` + SHA-256 the `k` changed files, reusing manifest metadata for the other 1,876 unchanged files (`408 ms → ~15 ms` front-end overhead).
3. **Zero-Decode Borrowed Receipt Index (`crates/k1-modules/src/receipt.rs`)**:
   - Keep `bytes: Box<[u8]>` in `ReceiptStore` and expose `ReceiptRef<'a>` (zero-copy view into fixed header; decode full `Receipt` only on miss or Case-B diffing).

---

### Phase B2 — `GlobalId` Shared Immutable `World` Slab in `k1-arena` (Eliminates `kernel:imports` 20.5 s + `Arena::copy` + Cross-Module `vm_code` Recompile)

Keep `ExprId(u32)`, `LevelId(u32)`, and `DeclId = u32` (`Node::Const(u32, ...)`) all **4 bytes**:
1. **`DeclId` (`Const(cid: u32)`)**:
   - Bit 31 (`LOCAL_BIT = 1 << 31`) == `1`: active module's mutable local decl (`cid & 0x7fff_ffff`).
   - Bit 31 == `0`: global immutable `World` decl: `mod_id: u15 = (cid >> 16)` (up to 32,768 modules), `local_id: u16 = cid & 0xffff` (up to 65,536 decls/module).
   - **Deterministic `ModId` Assignment**: assign upfront in `build_project_on` (`k1-modules/src/lib.rs:2013-2023`) from lexicographically sorted topological batches before parallel workers spawn (`D.mod_id < M.mod_id`, preserving `calls.rs:93,97` `cp.id >= cq.id` determinism and contiguous `Ind`/`CoInd` block IDs).
2. **`ExprId(u32)` & `LevelId(u32)` via 64-Node Virtual Alignment (`0 bytes RAM waste`)**:
   - Bit 31 == `1`: active module's local scratch (`Arena::checkpoint`/`rewind` stay O(1) `truncate` unchanged!).
   - Bit 31 == `0`: global immutable `CheckedSlab` owning `nodes`, `levels`, `args`, `decls`, `kinds`, `fast`, `words`, `content_hashes`, and **`vm_code: Box<[OnceLock<Arc<CompiledUnit>>]>`** (compiled ONCE across the entire workspace!).
   - `world.node_dir` (312 KB for 10M nodes, 64-node alignment) maps `id >> 6` → `mod_id`; `args` stays slab-local (`node_and_args` already has `slab`).
3. **O(1) Module Scoping Firewall (`check.rs:146`)**:
   - Each worker `Arena` holds `WorldSnapshot` + `visible_mods: Box<[u64]>` (~240 bytes) so a module can NEVER observe a concurrently committed sibling outside its declared transitive imports.
4. **Commit (`Arena::finish_slab`)**:
   - Compacts ONLY the active module's own ~30 declarations, rewriting `LOCAL_BIT` refs to `(mod_id, node_base, level_base)`, leaving already-global imported IDs untouched.
5. **Callsite Audit**:
   - `arena.nodes()` has only 4 callsites (`k1-modules/src/lib.rs:953`, `registry_cache.rs:506`, `k1-arena/src/tests.rs:113`, `elab-v2-arena/src/bridge.rs:150,161`); `Module::definitions` (~25 callsites) switches to `module.definition(id)`.

---

### Phase B3 — Slab-Native Disk Cache & Eliminating Double-Encoding (`write cache` 16.7 s + `export` 6.8 s → ~2–3 s)
- Serialize compacted `CheckedSlab` directly into `PackStore`'s hot/cold split (`dep_mods` table of 20–80 `(mod_name, content_hash)` entries instead of 1,500+ `Symbol` strings; `Const` encodes `(dep_mod_idx: u16, local_decl: u16)`; cold opaque theorems loaded only for `--replay`/`--audit`/`Build::doubting()`).
- Cold cache load: single linear relocation pass over only that module's ~30 own decls (zero `WireV2` decode, zero `FactTable`/`CheckedEntry` copying, zero `InternTable` probes).
- Retire `export_roots` (`lib.rs:872`) on normal check; run dense-`0..N` K1 wire export only on `--wire-out`/`--replay`/`Build::replay_reference()`.

---

### Phase B4 — Shared Immutable `ElabSlab` & `Registry` Views (`load imports` 14.8 s + `plan imports` 7.2 s + `index imports` 2.2 s + `other` 11.9 s → ~3–5 s)
- Each finished module publishes an immutable `Arc<ElabSlab>` containing its own ~30 decls' metadata (`arities`, `modes`, `families`, `recursors`, `observations`, `defaults`, `lends`, `resource_sigs`, `called`, `equations`, `constructors`, `prop_projections`, `head_keys`, `parent_keys`, `instances`, `registry_delta`, `name_table`) already keyed by Global `DeclId`.
- `Module` reads imported metadata in O(1) directly from `world_elab.slabs[cid >> 16].*[cid & 0xffff]` instead of copying 2.74M entries into 15+ per-module `HashMap`s in `hydration.rs:439-574` and dropping them in `other`.
- Replace per-module `ImportPlan.slots` / `Arc<Slots>` / `Trie` rebuilds with immutable per-module `ExportMap`s + `visible_mods`-filtered shared `InstanceIndex`.

---

## Preserving Trust-Base & Soundness Invariants
- **`content.rs`**: `CheckedSlab::content_hashes` computed by `Speller` over structural content (ID-invariant); importers pin `(dep_mod_name, dep_slab_content_root_hash)`.
- **`remembered.rs` & `Arena::doubts`**: `Build::doubting()` still checks every own decl from scratch with `vm.whole = true` and `Doubts` enabled; `Build::replay_doubting()` / `replay_reference()` still verify standalone linear checking & untouched `crates/k1` replay.
- **Case-B incremental skipping (`schedule.rs:263-282`)**: preserved verbatim (`Offer`/`OwnSurface`/`Delta` are already name+content-hash keyed).
- Update `docs/trust-base.md` alongside B1, B2, and B3.

## Expected Impact Summary (Against `372.5 s` Cold / `408 ms` Warm Baseline)
| Phase | Targets | Expected Reduction |
|---|---|---|
| **Wave A4** | `vm.rs` open/binder support (`bv_decide`), `u64`/`u128` + `TAG_WORD_BIG`, recursive `BranchRec`, 8B `VmOp` + batched fuel | `kernel:declarations` (`~52.7 s` kernel-heavy decls): **2–4× faster** (`-20 to -35 s` cold CPU); `bitvec loop` & `pass_ok`: **3–5× faster** |
| **Wave B1** | `warm.manifest` (`stat`/mtime-size-ino) + zero-decode `ReceiptRef` | Warm check: **`408 ms → 10–20 ms`** (20–40×); 1-file incremental overhead: **`408 ms → ~15 ms`** |
| **Wave B2** | `GlobalId` + immutable `CheckedSlab` `World` in `k1-arena` | `kernel:imports` (`20.5 s`) → **`<1 s`**; `Arena::copy` & cross-module `vm_code` recompile eliminated |
| **Wave B3** | Slab-native `PackStore` hot/cold format + lazy K1 wire export | `write cache` (`16.7 s`) + `export` (`6.8 s`) → **`~3–4 s`** (`-19 to -20 s`) |
| **Wave B4** | Shared `Arc<ElabSlab>` + `VisibleScope` / shared `Registry` views | `load imports` (`14.8 s`) + `other`/drop (`11.9 s`) + `plan/index imports` (`9.4 s`) → **`~4–6 s`** (`-30 s`) |
| **Total Wave B** | All cross-module & cache overhead (`81.3 s` / 21.8%) | **`81.3 s → ~8–12 s`** (`-70 s` cold CPU, **~19% total workspace speedup**) + **`<20 ms` warm check** |
