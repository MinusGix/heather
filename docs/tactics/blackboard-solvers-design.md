# Blackboard and Pluggable Micro-Solvers

Status: **built (rounds 1–2, 2026-12-03)**. Extends
`docs/tactics/grind-design.md` and `lib/std/tactic/grind.hthr` without changing
the kernel or expanding the trusted base.

## 1. Motivation

Computer-science verification proofs (`lib/lang/ownership/sound*.hthr`,
`placement_*.hthr`, `bytes_level_*.hthr`) are mostly combinations of a few
routine micro-theories:

1. reflecting `Bool` comparisons (`Nat::leb`, `Nat::same`, `&&`, `||`, `!`) into
   propositional/arithmetic facts for `omega` and `grind`,
2. inverting `Option` / `Result` / `Bool` / enum equations in hypotheses and
   rewriting blocking `match` scrutinees in goals,
3. left-inverse / injectivity cancellation (`g(f(x)) = x`, `f(a) = f(b) → a = b`),
4. select-after-store and length/map/append reasoning over lists, maps and
   record updates,
5. byte-span containment and disjointness over endpoints,
6. `BitVec` width/resize/`toNat` bounds,
7. pushing a multi-field invariant record (`InvAt`, `StageRel`, `Framed`)
   across a transition step, and
8. structural induction over `Nat` and `List<A>` with automatic accumulator /
   state generalization.

Because Heather's kernel checks every proof term produced by a `Tac<Expr>`,
domain-specific solvers are completely untrusted and cheap to add. Rather than
growing one monolithic tactic, we separate **coordination** (the blackboard)
from **isolated, pluggable theory solvers** that communicate through the goal's
hypotheses, derived lemma facts, and structural actions.

## 2. Architecture

### 2.1 The Blackboard (`lib/std/tactic/blackboard.hthr`)

`Blackboard` bundles the current proof state shared across solvers:

- `names: List<String>` — lemma names queued for `grind`'s E-matching;
- `hints: List<Expr>` — derived proof terms (`a = b`, `P`, `a < b`, …)
  contributed by solvers;
- `notes: List<Note>` — structured provenance/diagnostic notes;
- `splits_left: Nat` — remaining case-split depth;
- `tried_splits: List<Expr>` — scrutinees already split, preventing redundant
  splits;
- `tried_substs: List<Expr>` — scrutinees already rewritten via `SSubstExpr`;
- `unpacked: List<Nat>` / `injected: List<Nat>` — local IDs already destructured
  or injected;
- `present: Option<List<Nat>>` — per-goal cached set of resolved `GlobalRef.id`s
  appearing in the goal and locals, invalidated only on structural changes.

Each pluggable micro-solver is a value of:

```heather
record Solver {
    name: String,
    step: Blackboard → Tac<SolverStep>,
}
```

returning one of:

- `SClosed(proof: Expr)` — the solver closed the current goal directly;
- `SAdded(bb: Blackboard)` — the solver contributed new lemma names, derived
  hints, or facts to the blackboard (triggering another round);
- `SSubst(var: LocalRef, rhs: Expr, eq_proof: Expr, var_on_left: Bool, why: String)` —
  substitutes a local variable equal to a constructor value, another local
  (`x = y`), or an acyclic expression (`x = rhs`, `!occurs(x, rhs)`) into the
  goal via `abstract_over` + `j`;
- `SSubstExpr(from: Expr, to: Expr, eq_proof: Expr, from_on_left: Bool, why: String)` —
  rewrites a compound blocking scrutinee (e.g. `p.lower(placement) = Some(prog)`
  or `(l + 1).leb(s.na) = False`) in the goal using targeted one-sided
  `unfold_to_match`, avoiding unnecessary case splits or unfolding opaque
  hypotheses;
- `SSplit(scrut: Expr, revert_hyps: List<LocalRef>, why: String)` — the solver
  identified a blocking scrutinee (e.g. a `match` stuck inside a hypothesis
  `h: step(s) = Some(s')`, reverting `h` so `cases` reduces it in every branch,
  or a key-equality test `k.same(i)` in select-after-store);
- `SUnpack(hyp: LocalInfo, why: String)` — the solver identified a hypothesis
  to destructure in place (`And`, `Or`, `Exists`, `Pair`, or dependent records);
- `SUnchanged` — nothing new in this theory for the current state.

Solvers trigger by cached resolved `GlobalRef.id` (`bb_present` + `has_global`)
rather than string matching, so they are unambiguous across modules and skip
theories not present in the goal.

### 2.2 The Coordinator (`solve_with`)

Given an ordered list of `Solver`s and a `Blackboard`, `solve_with` loops:

1. **Fast close pass:** try `assumption()`, `try_hints(bb.hints)`,
   `reflexivity()`, and `omega` (`arith_with(bb.hints)`).
2. **Solver propagation pass:** run each registered `Solver` in order:
   - `SClosed(p)` returns immediately.
   - `SAdded(bb')` merges new hints/names and loops back to step 1.
   - Structural actions are prioritized: `SSubst` > `SSubstExpr` > `SUnpack` >
     `SSplit`, while cheaper pure propagators finish first.
3. **Full close pass:** before spending a case split (`ASplit`) or when
   propagation saturates, try `try_apply_locals`, `ring`, and
   `grind_using(bb.names, bb.hints)` against the accumulated blackboard (skipping
   it before cheap `SSubst` / `SSubstExpr` / `SUnpack` steps).
4. **Structural step:** apply the highest-priority pending action.
5. **Structured failure:** if no action closes the goal, fail with the
   per-branch / per-solver trace (the stuck state is the interface). When
   that failure is the declaration's error, the host appends a concrete
   `counterexample:` line — values under which every hypothesis holds and
   the goal is false — found after the fact by
   `crates/elab/src/counterexample.rs`, so solvers need not produce one
   themselves (`issues/tactics-differential-counterexample-diagnostics.md`).

*(Host fix landed alongside round 1: `crates/elab/src/host.rs` weakens
`RExpr::Lam` and `RExpr::Pi` from any enclosing scope `parent` into `at` via
`shift_local`, matching `RExpr::Hd`/`Local`, so motives built by `grind`'s
`dep_motive` from a global's `Pi` type reify cleanly inside `cases` branches.)*

## 3. Built-in CS Micro-Solvers & Drivers

| Module | Entry | Responsibility |
|---|---|---|
| `solver_bool.hthr` | `bool_reflect` | Unpacks `!b`, `a && b = True`, `a || b = False`; reflects `Nat::leb` into `<=`/`¬<=` and `Nat::same` into `=`/`≠`; splits undecided `Nat::leb`/`Nat::same` comparisons syntactically without unfolding `Nat::leb`/`Nat::same` into recursive `Nat` matches. |
| `solver_adt.hthr` | `adt_invert` | Scans hypotheses for `Ctor1 = Ctor2` contradictions (`absurd_at`), `Ctor(a…) = Ctor(b…)` equalities (`inj_field`), general local equalities (`x = Ctor(...)`, `x = y`, `x = rhs`), goal-side blocking-scrutinee rewrites (`SSubstExpr` checked *before* unfolding hypothesis equations), `e = Ctor(…)` hypothesis inversion (`SSplit`), nested-match/combinator peeling (`Bool::then`, `Option::map`, `Option::and_then`, nested `HMatch`), and forward modus ponens. |
| `solver_inj.hthr` | `inj_cancel` | Detects 1-binder left-inverse / cancellation laws `(x: A) → g(f(x)) = x` (or reversed) in locals, 1-level record fields (e.g. `Renaming::back_there`), and hints; whenever `h : f(a) = f(b)` appears in locals or hints, directly derives `a = b` via `trans(sym(law(a)), trans(cong_fn(g, h), law(b)))` without inserting `g(f(a))` into `grind`'s E-graph (preventing `back_there`/`there_back` E-matching cycles). |
| `solver_seq.hthr` | `seq_frame` | Handles `List` (`nth`, `update`, `len`, `append`, `map`, `take`, `drop`, `replicate`), `Option` (`map`, `and_then`, `unwrap_or`), concrete `Cons.nth` reduction with hole-free proofs, and extensible user `FrameRule` records, queuing relevant select-after-store/length lemmas and requesting `k1.same(k2)` splits when key equality is undecided. |
| `solver_mem.hthr` | `mem_frame` | Handles `Span` and `SpanSet` (`has`, `Within`, `Disjoint`, `within`, `apart`, `adjacent_disjoint`, `left_within`, `right_within`, `disjoint_within`, `disjoint_symm`, `within_trans`, `packed_*`), discharging endpoint obligations directly via `omega` and extensible with custom memory-frame rules. |
| `solver_bv.hthr` | `bv_mod` | Bridges `BitVec(w)` terms (`toNat`, `ofNat`, `resize`, `add`/`sub`/`mul`/`band`/`bor`/`bxor`/`shift_right`/`shift_left`, `eq_bit`, `unsigned_lt_bit`) with `omega` and `grind` by contributing `toNat < 2^w` bounds and `bitvec_resize` / `bitvec_nat` lemmas into the blackboard. |
| `solver_push_inv.hthr` | `push_inv`, `cs_grind` | Top-level invariant-record driver: introduces leading `∀`/`→` binders (including beta-reducing motive redexes), runs pre-inversion (`pre_invert_and_push`) with fast `assumption`/`refl` short-circuiting, recursively unpacks non-data record/conjunction hypotheses, synthesizes `Exists` witnesses, splits `∧`/record goals field by field via `constructor`, and reports *only* failing fields by name/index. |
| `solver_induct.hthr` | `induct_on`, `induct_grind` | Axiom-free structural induction over `Nat` and `List<A>`: prioritizes variables blocking a `match` in the goal, reverts later/dependent locals (with fallback generalization of earlier state parameters like `s: CSt`), seeds 1-step definitional equations via `next_spelling` without exposing `elimWf`, directly instantiates 1-binder generalized IHs on compound step arguments, and closes base/step subgoals via `cs_grind_with`. |

## 4. Extending with Domain Rules

A library (such as `lib/lang/ownership/` or `lib/native/bytes_level/`) does not
need to modify `lib/std/tactic/`. It can:

- pass domain lemma names/hints via `cs_grind_with(names, hints)` or
  `induct_grind_with(names, hints)`,
- register custom select-after-store `FrameRule`s for its own map/store types
  via `seq_frame_with(rules)`, or
- plug a completely custom `Solver` into `push_inv_with(solvers, bb)`.

## 5. Production Library Usage & Dogfooding Coverage

`cs_grind()` and `induct_grind()` are used directly in production library proofs
(importing only `solver_push_inv` / `solver_induct` to keep module closures
minimal):

- `lib/native/bytes_level/bytes_level_staged.hthr` — 15 staging lemmas
  (`emit_routines_cons_of`, `emit_routines_guarded_cons_of`,
  `routines_valid_cons_of`, `Body::emit_framed_seq_of`, `Option::get_some`,
  `Routine::emit_of`, `Routine::emit_by_of`, `Body::emit_whole_of`,
  `Body::emit_by_seq_of`, `Body::emit_by_branch_of`, `Body::emit_by_loop_of`,
  `Program::lower_plain_emitted`, `Program::lower_of_plain`,
  `Program::lower_of_guarded`, `Program::lower_started_of_lower`).
- `lib/native/bytes_level/bytes_memory.hthr` — 12 memory & renaming lemmas
  (`Heap::load_some`, `related_then`, `related_map_then`, `related_same_then`,
  `related_eq_map`, `related_map_eq`, `Renaming::there_same`,
  `HeapRenamed::block`, `BlocksRenamed::writes`, `HeapRenamed::undefined_there`,
  `HeapRenamed::flags_at`, `rename_shadow_append`).
- `lib/lang/ownership/sound_vd.hthr` — 8 verdict-inversion lemmas
  (`vd_then_ok`, `vd_ok_inj`, `vd_own_ok`, `vd_if_true`, `vd_if_false`,
  `vd_if_some`, `vd_if_nil`, `body_verdict_yield`).
- `lib/lang/ownership/sound_meet.hthr` — 5 checker-state lemmas
  (`list_map_len_ms`, `msp_var_push_new`, `msp_var_push_old`, `cvar_eta`,
  `msp_ne_of_ge`).
- `lib/lang/ownership/sound_write.hthr` — 4 write-soundness lemmas
  (`list_map_map`, `env_set_lens`, `renv_set_lens`, `var_of_inj`).

Test suites:

- `lib/_tests/std/tactic/blackboard_solvers_tests.hthr` — unit and integration
  suite covering all 7 solvers + `induct_grind` + custom plugins + failing-field
  refusal control.
- `lib/_tests/std/tactic/blackboard_dogfood_tests.hthr` — 29 real-world lemmas
  lifted verbatim from `sound_vd`, `bytes_memory`, `sound_meet`, `sound_write`,
  `checker`, and `bytes_level_frame`.
- `lib/_tests/std/tactic/blackboard_staged_dogfood_tests.hthr` — 4 real-world
  staged lowering lemmas lifted verbatim from `bytes_level_staged`.
