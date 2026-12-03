# Blackboard and Pluggable Micro-Solvers

Status: **built (first round, 2026-12-03)**. Extends
`docs/tactics/grind-design.md` and `lib/std/tactic/grind.hthr` without changing
the kernel or expanding the trusted base.

## 1. Motivation

Computer-science verification proofs (`lib/lang/ownership/sound*.hthr`,
`placement_*.hthr`, `bytes_level_*.hthr`) are mostly combinations of a few
routine micro-theories:

1. inverting `Option` / `Result` / `Bool` / enum equations in hypotheses,
2. select-after-store and length/map/append reasoning over lists, maps and
   record updates,
3. byte-span containment and disjointness over endpoints,
4. `BitVec` width/resize/`toNat` bounds, and
5. pushing a multi-field invariant record (`InvAt`, `StageRel`, `Framed`)
   across a transition step.

Because Heather's kernel checks every proof term produced by a `Tac<Expr>`,
domain-specific solvers are completely untrusted and cheap to add. Rather than
growing one monolithic tactic, we separate **coordination** (the blackboard)
from **isolated, pluggable theory solvers** that communicate through the goal's
hypotheses, derived lemma facts, and case-split suggestions.

## 2. Architecture

### 2.1 The Blackboard (`lib/std/tactic/blackboard.hthr`)

`Blackboard` bundles the current proof state shared across solvers:

- `names: List<String>` — lemma names queued for `grind`'s E-matching;
- `hints: List<Expr>` — derived proof terms (`a = b`, `P`, `a < b`, …)
  contributed by solvers;
- `notes: List<Note>` — structured provenance/diagnostic notes;
- `splits_left: Nat` — remaining case-split depth;
- `tried_splits: List<String>` — rendered keys of scrutinees already split,
  preventing redundant splits.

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
  substitutes a local variable equal to a constructor value (e.g. `m2 = Machine(...)`
  from inverting `step(m) = Some(m2)`) into the goal via `abstract_over` + `j`, so
  record projections (`m2.buf`, `m2.live`) reduce immediately before splitting fields;
- `SSplit(scrut: Expr, revert_hyps: List<LocalRef>, why: String)` — the solver
  identified a blocking scrutinee (e.g. a `match` stuck inside a *hypothesis*
  `h: step(s) = Some(s')`, reverting `h` so `cases` reduces it in every branch, or a
  key-equality test `k.same(i)` in select-after-store);
- `SUnpack(hyp: LocalInfo, why: String)` — the solver identified a hypothesis
  to destructure in place (`And`, `Or`, `Exists`, `Pair`);
- `SUnchanged` — nothing new in this theory for the current state.

Solvers trigger by resolved `GlobalRef.id` (`context_global_ids` + `has_global`)
rather than string matching, so they are unambiguous across modules and skip
theories not present in the goal.

### 2.2 The Coordinator (`solve_with`)

Given an ordered list of `Solver`s and a `Blackboard`, `solve_with` loops:

1. **Fast close pass:** try `assumption()`, `try_hints(bb.hints)`,
   `reflexivity()`, and `omega` (`arith_with(bb.hints)`).
2. **Solver propagation pass:** run each registered `Solver` in order:
   - `SClosed(p)` returns immediately.
   - `SAdded(bb')` merges new hints/names and loops back to step 1.
   - `SSubst` / `SUnpack` / `SSplit` are recorded as pending structural actions
     (priority: `SSubst` > `SUnpack` > `SSplit`) while cheaper pure propagators
     finish first.
3. **Full close pass:** before taking a structural split/unpack, try `ring` and
   `grind_using(bb.names, bb.hints)` against the accumulated blackboard.
4. **Structural step:** if propagation saturated without closing, apply the
   highest-priority pending action:
   - **`SSubst`**: transports the goal along `eq_proof` via `abstract_over` +
     `bb_subst_l`/`bb_subst_r`.
   - **`SUnpack`**: splits `And` / `Or` / `Exists` / `Pair` hypotheses via `cases`.
   - **`SSplit`**: reverts `revert_hyps`, splits via `cases`, re-opens reverted
     hypotheses in every branch, and reassembles with `close`.
5. **Structured failure:** if no action closes the goal, fail with the
   per-branch / per-solver trace (the stuck state is the interface; see
   `issues/tactics-differential-counterexample-diagnostics.md` for future
   counterexample extraction).

*(Host fix landed alongside this round: `crates/elab/src/host.rs` now weakens
`RExpr::Lam` and `RExpr::Pi` from any enclosing scope `parent` into `at` via
`shift_local`, matching `RExpr::Hd`/`Local`, so motives built by `grind`'s
`dep_motive` from a global's `Pi` type reify cleanly inside `cases` branches.)*

## 3. The Five Built-in CS Micro-Solvers

| Module | Entry | Responsibility |
|---|---|---|
| `solver_adt.hthr` | `adt_invert` | Scans hypotheses for `Ctor1 = Ctor2` contradictions (`absurd_at`), `Ctor(a…) = Ctor(b…)` equalities (`inj_field`), `e = Ctor(…)` where `e` is stuck on a `match` (`SSplit` on the *hypothesis* scrutinee!), and record/conjunction hypotheses (`fields`). |
| `solver_seq.hthr` | `seq_frame` | Recognizes `List` (`nth`, `update`, `len`, `append`, `map`, `take`, `drop`, `replicate`), `Option` (`map`, `and_then`, `unwrap_or`), and extensible user `FrameRule` records (e.g. `frame_at`/`frame_set`, `Locals::get`/`set`, `Env::get`/`set`), queuing relevant select-after-store/length lemmas and requesting `k1.same(k2)` splits when key equality is undecided. |
| `solver_mem.hthr` | `mem_frame` | Handles `Span` and `SpanSet` (`has`, `Within`, `Disjoint`, `within`, `apart`, `adjacent_disjoint`, `left_within`, `right_within`, `disjoint_within`, `disjoint_symm`, `within_trans`, `packed_*`), discharging endpoint obligations directly via `omega` and extensible with custom memory-frame rules. |
| `solver_bv.hthr` | `bv_mod` | Bridges `BitVec(w)` terms (`toNat`, `ofNat`, `resize`, `add`/`sub`/`mul`/`band`/`bor`/`bxor`/`shift_right`/`shift_left`, `eq_bit`, `unsigned_lt_bit`) with `omega` and `grind` by contributing `toNat < 2^w` bounds and `bitvec_resize` / `bitvec_nat` lemmas into the blackboard. |
| `solver_push_inv.hthr` | `push_inv`, `cs_grind` | Top-level invariant-record driver: introduces all `∀`/`→` binders, recursively unpacks `∧` / record hypotheses, splits `∧` / record goals field by field via `constructor`, runs the full blackboard on each field, and reports *only* failing fields by field name/index. |

## 4. Extending with Domain Rules

A library (such as `lib/lang/ownership/` or `lib/native/bytes_level/`) does not
need to modify `lib/std/tactic/`. It can:

- pass domain lemma names/hints via `cs_grind_with(names, hints)`,
- register custom select-after-store `FrameRule`s for its own map/store types
  via `seq_frame_with(rules)`, or
- plug a completely custom `Solver` into `push_inv_with(solvers, bb)`.
