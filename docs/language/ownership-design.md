# Ownership, Borrows, and Shared Mutation — Living Specification

> **History archived:** The 6,173-line session chronicle from 2026-11-24 to 2026-11-26 is preserved at `docs/archive/ownership-design-chronicle.md` (and the superseded 16k-line patched-invariant `sound*.hthr` proof remains in git history at `origin/claude/focused-darwin-it31c1`). This document is the compact, authoritative specification going forward.

---

## 1. Core Principles & Architectural Stance

1. **Disciplines are libraries (`docs/compilation-vision.md` Principle 7).** Ownership is a decidable judgment (`lib/lang/ownership/checker.hthr`) over reflected code (`body.hthr`) plus one soundness theorem against an operational semantics (`run.hthr`) and placement into bytes (`placement.hthr`). The kernel never learns the word "ownership".
2. **Values in the meaning, addresses in the machine.** In the mathematical meaning (`body.hthr`), there are no references at all: a place lent to change means its value goes in and the updated value comes back. Ownership words control permission (who may read, write, or own), never representation.
3. **Predictable cost rule.**
   - Values that fit in registers (words; small plain records) travel in registers in every mode (read = copy in, `&mut` = copy in & out, `move` = copy).
   - Larger values (buffers, sequences, large records) travel by address.
   - **No implicit clones** of non-word data (`copy` is explicit); **no implicit moves** (`move` is written on both parameter and argument).
4. **One text, three levels.**
   - **Level 1 (Meaning, `body.hthr`):** Pure value semantics over `Env` of `Dyn`.
   - **Level 2 (Run, `run.hthr`):** Heap of blocks (`Heap`) + cells (`Plain` or `Refer`) + activation write scope (`Act`).
   - **Level 3 (Bytes, `placement.hthr` → `lib/native/bytes_level/`):** Concrete byte-addressed memory and x86-64 contracts (`x86_64_memory_contract.hthr`).

---

## 2. The Surface (Agreed 2026-11-26)

Write `&` or `&mut` only where the difference is visible across a boundary, and `move` where ownership changes hands:

| Position | Syntax | Meaning |
|---|---|---|
| Parameter / argument | *(none)* | Shared read loan (or copy for register-sized data; unobservable to callee) |
| Parameter / argument | `&mut` | Exclusive loan to mutate; updated value comes back |
| Parameter / argument | `move` | Ownership transfers in; caller's variable is statically gone |
| Result | plain `T` | Owned value |
| Result | `&{…} T`, `&mut{…} T` | View living inside the named place(s) |

Example signatures:
```heather
fn copy_span(src: List<u8>, dst: &mut List<u8>, same: src.len() = dst.len())
fn push(v: &mut Vec<A>, move x: A)
fn field(line: List<u8>, k: u64) → (lo: u64, hi: u64, f: &{line[lo .. hi]} List<u8>)
```

- **No dereference syntax:** inside `copy_span`, `dst` is used directly as a value (`dst[i] := …`).
- **Regions are places, not lifetime variables:** `&{m} V` ("somewhere inside `m`"), `&{line[lo .. hi]} List<u8>` (exact place, leaving the rest writable), `&{a, b} T` (union), or elided `&T`.
- **Types declare their places (accessors):** a place is a path of lawful lens steps (`get`/`put` + validity precondition + apartness decider). Built-in: fields, elements, windows; custom lawful accessors (e.g., even vs. odd indices) plug into the same generic soundness theorem.
- **Obligations are solver-default arguments:** accessor preconditions and apartness residuals use Heather's existing `:= infer` / solver-default mechanism (`hx: x > 0 := infer`), with linear arithmetic over hypotheses in scope.
- **Pure meaning of `&mut` functions (provisional):** returns the result followed by changed parameters (a 1-tuple collapses to the value: `sort(xs)` returns the sorted list, `pop(xs)` returns a pair).
- **Explicitly deferred to later rounds:** borrows stored inside data (`&mut{o} T` fields / objects with holes), moving out of the middle of a structure, returned `&mut` views, and user declaration syntax for custom accessors.

---

## 3. The Local Soundness Invariant (Refined §26)

The original 16k-line proof (`sound*.hthr`) choked because it defined agreement against a *globally patched meaning* (`s.patched(e, m)` folded over all levels) with 28 coupled clauses dragged through 14 builders.

The replacement invariant is **strictly local** (mentions a variable and its direct write-children only—no global environment patching, no level folds):

Write `cell(l)` for level `l`'s runtime `Cell`, `val(l)` for what `cell(l)` reads through `m.heap`, and `d(l)` for level `l`'s value in the pure meaning `Env`.

1. **Agreement (split cleanly by `Plain` vs `Refer`):**
   - **If `cell(l) = Plain(v)`:** **`v = d(l)` (exact equality, zero holes).** Every `run.hthr` operation on a `Plain` cell mirrors the pure meaning identically, and `uni` guarantees a `Plain` parent never has a `Refer` write-child. No `cfit`, no copy-chain `Sync`, no copy-chain patching.
   - **If `cell(l) = Refer(r)`:**
     - If `l` is a **read-view**: **`val(l) = d(l)` (exact equality).** Read-views cannot be mutated, and the licence blocks writes overlapping any entry in `s.ents(l)`.
     - If `l` is a **write-view**: **`val(l) = puts(direct_write_children(l), val(l), d(l))`** — `val(l)` and `d(l)` agree everywhere outside the places of `l`'s direct live write-children.
     - If `l` is a **holder (`KHold(o, _)`)**: **`val(l) = puts(unsynced_write_views(o), val(l), d(l))`** — matches `CSt::meets` even when `o1 = o2` is yielded across a `Join` while a live view of `o` survives (`branch`/`swapped`/`poke`).
   - *Helper library:* `puts` over pairwise-apart selection lists gets one small standalone lemma kit (`puts_perm`, `puts_remove`, `puts_get_apart`, `puts_put_member`) proved once.
2. **Sync (write-views only):**
   - A referring write-view `w` with `e.back = True` satisfies `get(e.at, d(e.par)) = d(w)`.
   - At `Back(p, w)`, `s.read_var(w)` already guarantees `w` has **no live write-children**, so `Agreement(w)` gives `val(w) = d(w)` directly without induction over levels.
3. **Cell location (`CellLives`):**
   - Holder of object `o`: `cell(l)` is `root(o)` (with `own = True` iff `AcOwn` and referring).
   - Write-view (`s.ents(l) = [e]`): `cell(l)` is `narrow(cell(e.par), e.at)` (or `Plain` iff `cell(e.par)` is `Plain`).
   - Read-view (possibly multi-entry after `Join`): **`∃ e ∈ s.ents(l)`** such that `cell(l)` is `narrow(root(e.obj), e.reg)` (or `Plain` if `e.par` was `Plain`). Using `∃` handles `Join`-merged read views whose non-taken arm entries are static over-approximations.
4. **Footprints apart (stated once):**
   - For any two live levels neither of which is an ancestor of the other and not a `(KHold(o, _), KView(obj=o))` pair (matching `CSt::meets`), if either may write (holder with `AcWrite`/`AcOwn`, or write-view), their realized runtime footprints are apart (`Ref::Apart`; a `Plain` cell's footprint is disjoint from every heap reference).
5. **Shape stability (stated once):**
   - A value's *shape* is its `Shape` code plus the length of every sequence in it. Every live block keeps its initial shape, and `d(l)` has the same shape as `val(l)`. Fit depends only on shape and index words, discharged by `RFits`.
6. **Heap & checker state well-formedness:**
   - `CSt::Wf` (purely syntactic, no machine), `Act` / `LentFrame` (lens equation against `h0`), heap growth/no-holes (`Bare`).

### Run stuck on meaning fallbacks (old §26.5)
Wherever the total meaning takes a junk fallback (`Dyn::words`, `Dyn::back`/`over_in`, `Dyn::at_in`, `Dyn::ix`, `REnv::get`/`ixs`, `Cell::pass_all`/`args`/`results`, `Kind::len`), the run is stuck. `check_sound`'s "not stuck" then discharges code agreement cleanly without `place` needing interim runtime code checks.

### 3.1 The proof (`check_sound`, M1.1 — done)

`theorem check_sound(tys): CheckSound(tys, checker::check(tys))` (`sound.hthr`) is proved with zero axioms
(`heather axioms check_sound --deny-axioms`). Its layers:

1. **The local invariant** `InvAt` (`sound_inv`) over a real-entry selector `real` (one dynamically
   active entry per view level, so a join's untaken-arm entries are static over-approximations), and
   per-statement steps `StmtStep` (`sound_stmt` … `sound_call`): `stmt_sound`. A step records which old
   levels keep their cells (`StepOk.keep`).
2. **Leaves:** `ret_sound`, `test_sound` (`sound_ret`), `jump_sound` (`sound_jump`).
3. **Static invariants of the verdict alone**, for both arms of a join, taken or not (`sound_static*`):
   `StaticOk` (wf, read entries written back, `ParamOwn`, `ParamTakeOwn`) and `ArmRel(s0, s)` (what a
   checked path leaves of the levels it started with, including write-back closure: a written view's
   parent is written by the next yield, `wrote_new_to_par`/`unbacked_to_par`; a view with a child is
   never killed unwritten, `par_kept_old/new`). `stmt_static`, `meet_static`, `body_static`.
4. **Meaning codes:** `CodedAll` (every level's meaning has its recorded code, live or not) through
   statements (`stmt_coded`) and joins (`coded_join`), so an arm's meaning yields its verdict's codes
   (`body_mean_coded`) and `Body::joined` is the taken arm's outputs (`joined_true`/`joined_false`).
5. **The join** (`sound_join*`): the invariant after the join is the taken arm's, read through the
   meet: old levels unwritten by the arm keep the cells and meaning from before the join; outputs are
   the taken arm's yielded levels; a kept entry is real where an alike taken-arm entry is; a read
   output's real entry is opened on the taken arm's nearest real ancestor the join keeps
   (`chosen_par`); minted ids map to the taken arm's objects (`obj_ref_join`). `join_cls` classifies
   the meet; `sound_join_objs`/`views`/`apart` prove the fields; `views_apart` walks real ancestor
   chains, which survive the meet because writes climb chains (write-back closure) and yielded or
   killed views are childless.
6. **The body** (`sound.hthr`): `body_sound` by induction on the body, carrying `InvAt`, `StaticOk`,
   `CodedAll`, argument stability with the writes before the enclosing joins (`ArgStable`, `AtomsFree`;
   an atom written forces the body to yield it written, `body_atom_leaf`), the meaning equation and
   the owed residuals, with a callback for the yield; then `check_sound`.

**Changes the proof forced (spec, checker, invariant):**
- `Value::ViewIs` (returned views are this call's, not an argument's); `Prog::Coded` covers every callee.
- `obj_live_role` counts only real view entries.
- Checker bugs #6–#13 (regressions in `oracle_tests.hthr`): #11 the same `Writing` view yielded twice;
  #12 a function body that yields (no results; `SafeAt` fails); #13 a view yielded with live children
  against a gone output (its child kept with its ancestry cut).
- `arg_stable` moved out of `InvAt` (false at an arm's start, `CSt::arm` resets `wrote`).
- `StepOk.keep`; `ParamTakeOwn` in `StaticOk`; `ArmRel`'s write-back and parent fields.

---

## 4. Process Guardrails (Anti-Spiral Rules)

Lessons enforced after the 12-session `sound.hthr` bloat:

1. **Oracle before proof (hard gate):** Do not prove `check_sound` over an invariant or checker until an executable oracle (`lib/lang/ownership/oracle.hthr` + enumerator) evaluates **both `SafeAt` and every clause of the local invariant at every step** across enumerated small programs (including `Call`, `Join`, `Jump`, `Back`, `Len`, `Death`, `Take`) and catches all historical defect mutants.
2. **Hard complexity budget:** If the restated `check_sound` proof exceeds ~3–4k lines before covering `Call`, `Join`, and `Jump`, **stop and re-examine the invariant** rather than accreting clauses.
3. **Test the surface early (`compilation-vision.md` Principle 4):** Wire Milestone B (the §27 surface + reflector) onto 2–3 real programs as soon as the oracle is clean, rather than polishing 20k lines of proofs over an IR no user program has touched.
4. **Keep branches & docs bounded:** Retire superseded experiments immediately; update this spec in place rather than appending multi-thousand-line session transcripts.

---

## 5. Active Modules & Milestones

### Current ownership modules (`lib/lang/ownership/`)
- Core interfaces & semantics: `atom.hthr`, `steps.hthr`, `shape.hthr`, `sequences.hthr`, `body.hthr`, `level2.hthr`, `run.hthr`, `checker.hthr`, `verdict.hthr`
- Placement to bytes level: `placement.hthr`, `placement_inject.hthr`, `placement_laid.hthr`, `placement_seam.hthr`, `placement_stages.hthr`
- Soundness proof (§3.1): `sound_lens`, `sound_inv`, `sound_stmt`, `sound_take`, `sound_view`, `sound_write`, `sound_back`, `sound_call_prep`, `sound_call_spec`, `sound_call_post`, `sound_call` (statements); `sound_defs`, `sound_vd`, `sound_ret`, `sound_jump`, `sound_meet`, `sound_mean`, `sound_coded`, `sound_coded_body`, `sound_mean_body`; `sound_static`, `sound_static_stmt`, `sound_static_rel`, `sound_static_meet`, `sound_static_body`; `sound_join_defs`, `sound_join_cls`, `sound_join_objs`, `sound_join_views`, `sound_join_apart`, `sound_join`; `sound` (`body_sound`, `check_sound`)
- Verification oracle: `oracle.hthr` (deciders for `SafeAt`, `Owes::Due`, and step-by-step refined §3 local invariant)
- Surface reflector: `owned.hthr` (`owned fn` prefix generator: reflects §27 Heather functions with dynamically synthesized `TypeDesc` schemas into `body::Func`, checks with `checker.hthr`, and publishes `<name>::schema`, `<name>::ir`, `<name>::checked`, and `<name>::placed`)

### Milestones
- **M0 — Executable Oracle & Checker Hardening (done):** Built `oracle.hthr` + fast enumerator, calibrated 10/10 on historical §23 mutants, found and fixed 5 `Join` soundness bugs in `checker.hthr`, and verified 0 `SafeAt` / 0 local-invariant failures across 1.26M due-passing runs.
- **M1 — End-to-end First Fragment (words, flat records, sequences of words; no allocation, no holes):**
  1. **Done (M1.1):** `check_sound` over the §3 local invariant, zero axioms (§3.1).
  2. Complete `PlacementSound` stages and `PlaceComplete`.
  3. Merge out-of-room stop and bytes-level loop exits (`issues/bytes-level-loop-exits.md`).
- **M2 — Usable Surface (§2) (in progress):**
  - **Done:** §27 parameter modes (`x: T` read, `move x: T`, `x: &mut T`, `mut x: T`), call-site `move` / `copy`, compositional slicing (`xs[lo..hi]`, `xs[lo..][..len]`), single returned views (`→ &{…} T`, `→ &T`) + `tactic::return_view`, and `owned fn` prefix generator ([owned.hthr](file:///home/minus/Kairos/Code/heather-ownership/lib/lang/ownership/owned.hthr)) with dynamic per-function `TypeDesc` schema synthesis (arbitrary `List<T>` and user `record`s), cross-function `Stmt::Call` + `&mut` write-backs, `Origin::OView`, and `decreases` tail-recursive loops (`Body::Jump`) + non-tail recursion (`Stmt::Call(0, ...)`). Three real §27 looping/recursive functions (`count_newlines_loop`, `copy_span` over `&mut List<u8>`, and `sum_down`) run end-to-end by `refl` through `owned fn` → `checker.hthr` → `placement.hthr` → live `bytes_level::run` execution → `Program::lower` to `x86_64_asm::Prog` ([surface_tests.hthr](file:///home/minus/Kairos/Code/heather-ownership/lib/_tests/lang/ownership/surface_tests.hthr)).
  - **IR/placement friction observed on real programs:** `placement.hthr` does not yet lower `PMul` (`*`) or provide an automatic bytes-level register planner; `List::nth`/`update` take `Nat` so byte-buffer loops unwrap `BitVec::toNat` to preserve `WBits(64)` indices.
  - **Next:** reflect imperative `for`/`while` loops, named dependent return tuples (`issues/named-dependent-return-tuples.md`), solver-default obligations, readable refusal messages, and unifying `TypeDesc`/`Struct` with `Layout`/`Part`.
- **M3 — Full Shift:** Objects with holes (stored borrows / nested containers), `Fresh` + allocator + reclamation bounds, optimizer on bytes level, port customers (`arena`, `word_map`, lexer, SHA-256) and retire old pipelines.
