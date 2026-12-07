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
8. structural induction over `Nat`, `List<A>` and any recursive non-indexed
   inductive (an AST such as `Body` or `Stmt`), with automatic accumulator /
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
| `solver_seq.hthr` | `seq_frame` | Handles `List` (`nth`, `at`, `update`, `len`, `append`, `map`, `take`, `drop`, `replicate`, `sum_map`), `Option` (`map`, `and_then`, `unwrap_or`), concrete `Cons.nth` reduction with hole-free proofs, and extensible user `FrameRule` records, queuing relevant select-after-store/length lemmas. A rule's `reads` name its `(read, write)` pairs (`List::put` / `List::put_at` with `nth` / `at`, registered beside them; a structure's `slot_at` over `List::put`): a key decided by a local or `omega` is a hint, and an undecided `Nat` key is split on `k.same(i)` by `seq_frame` itself, each case closed by the blackboard's closers (else the split is requested). A rule's `sums` give a write's delta to `xs.sum_map(f)` as a hint. |
| `solver_mem.hthr` | `mem_frame` | Handles `Span` and `SpanSet` (`has`, `Within`, `Disjoint`, `within`, `apart`, `adjacent_disjoint`, `left_within`, `right_within`, `disjoint_within`, `disjoint_symm`, `within_trans`, `packed_*`), discharging endpoint obligations directly via `omega` and extensible with custom memory-frame rules. |
| `solver_bv.hthr` | `bv_mod` | Bridges `BitVec(w)` terms (`toNat`, `ofNat`, `resize`, `add`/`sub`/`mul`/`band`/`bor`/`bxor`/`shift_right`/`shift_left`, `eq_bit`, `unsigned_lt_bit`) with `omega` and `grind` by contributing `toNat < 2^w` bounds and `bitvec_resize` / `bitvec_nat` lemmas into the blackboard. |
| `solver_coll.hthr` | `coll_quant` | Collection/quantifier reflection: `xs.all_bit(p) = True` / `xs.any_bit(p) = False` become member facts `p(a) = True` / `False` for every `Mem(a, …)` it knows (and an `any_bit(p) = True` / `all_bit(p) = False` a witness split); `Mem` propagates through `++`, `map`, `filter`, `take`, `drop`, `update`, `Cons`/`Nil` (forwards, with `Mem(a, [])` closing the goal, and backwards on a `Mem` goal); an `all_bit`/`any_bit` goal is proved by introducing a member. Gated on `Mem`, `all_bit` or `any_bit` appearing. |
| `solver_lens.hthr` | `lens_frame`, `lens_frame_with` | Disjointness / non-interference: closes `≠` and every active `LensRule` relation under its symmetry lemmas (as hints), proves a relation goal backwards through symmetry and monotonicity lemmas, and uses the rules' frame equations as `Rewrite` rules whose relation premises are proved the same way. Generic: `Span::Disjoint` is built in by name; domains register their own relations. |
| `solver_rules.hthr` | `rule_fire` | The engine behind registered `GrindRule`s (below): queues `EMatch` lemmas for `grind`; instantiates `Forward` lemmas on locals, `∧` components and case-split payloads (splitting `∨`/`∃` conclusions); rewrites the goal by `Rewrite` lemmas at their shallowest site, read through definitions and under `match`es `grind` does not see through (`SSubstExpr`); applies `Backward` lemmas; and closes on a `b = True` / `b = False` clash. Premises are proved by assumption, a hint, reflexivity or `omega`/`grind`; a premise whose type still has holes only by assumption. |
| `solver_push_inv.hthr` | `push_inv`, `cs_grind` | Top-level invariant-record driver: introduces leading `∀`/`→` binders (including beta-reducing motive redexes), runs pre-inversion (`pre_invert_and_push`) with fast `assumption`/`refl` short-circuiting, recursively unpacks non-data record/conjunction hypotheses, synthesizes `Exists` and dependent-record witnesses as holes (§3.3), splits `∧`/record goals field by field via `constructor`, and reports *only* failing fields by name/index. |
| `solver_induct.hthr` | `induct_on`, `induct_grind` | Axiom-free structural induction over `Nat`, `List<A>`, and any recursive non-indexed inductive (by the host's plain `match` on the local, one hypothesis per recursive field, §3.1): prioritizes variables blocking a `match` in the goal, reverts later/dependent locals (with fallback generalization of earlier state parameters like `s: CSt`), seeds 1-step definitional equations via `next_spelling` without exposing `elimWf`, directly instantiates 1-binder generalized IHs on compound step arguments, and closes base/step subgoals via `cs_grind_with`. Also tries functional induction along a recursive or `decreases` call in the goal whose varying arguments are locals (§3.1a). |

### 3.1 Splitting recursive inductives

`Cases` (and `Branches`, the plain `match`) split any inductive that is not
codata, has no function-typed recursive field and no index: `List`, `Nat`'s
encodings, and recursive ASTs (`Body`, `Stmt`, `Sel`, `Step`, `Prog`) alike.
A plain `match` on a local hands each branch one induction hypothesis per
recursive field, beside the fields; `induct_on` builds its `IKData` case on
that. Branch goals and the locals a split shows have their `fst/snd(pair)`
projection redexes contracted.

A step whose goal nests recursive calls (`Neg(e).mirror().mirror()`) is
read innermost first: `Spell` refolds a call at a constructor (its
recursive calls come back as calls of the definition, `Neg(e.mirror())`),
but the outer call's argument is a constructor only once the inner one has
reduced. So `induct_grind` spells the inner call, rebuilds the outer one
around its reduct (`Abstract` of the inner call, applied to the reduct:
`Neg(e.mirror()).mirror()`), seeds that equation, and spells the rebuilt
call, whose reduct `Neg(e.mirror().mirror())` meets the hypothesis. Only a
call nested in a call of its own definition is read this way: seeding mixed
nestings (`sh(r, xs) ++ sh(r, [])`) slows every candidate variable that
cannot close enough to spend the request budget before the one that can.

### 3.1a Functional induction along a call

`induct_grind` also collects the calls `f(x̄)` in the goal of a function
with a functional induction principle (`f::induct`, a lifted loop's
`f::run::induct` included) whose varying arguments are distinct locals,
and tries `induct f(x̄)` at each: first when some candidate varies an
argument structural induction cannot split (a `u64` fuel), otherwise after
the structural candidates. It reverts the locals after the first varying
one into the motive (as surface `induct` does), reads each case's type at
the motive off a hole, opens the case's binders under distinct names
(`case1`, `case2`, …), and carries the goal along the case equation
(`induct_along`, J on `f(x̄) = leaf`), so the arm's goal is the leaf, never
the call the blackboard would unfold through the well-founded eliminator.
The arm's induction hypotheses leave the context; each premise a reverted
invariant put on one (`p'.len() = n.toNat() → …`) is proved by the leaf
from the arm's facts, and the hypotheses go to the leaf as lemmas.

The premise is stated at the hypothesis's own scope, which the reverted
invariants come after; the native `Congruence` core restates a goal at
the deepest scope among the facts it is handed when the goal's scope
encloses it, since its graph reads only the locals and facts of the goal's
scope.

### 3.2 Payloads read through their fields

A split hands a constructor's payload over as one Σ-typed binder, so its
value is `inr(x)` while its fields are read `fst(snd(x))`. Two places meet
the two spellings:

- the unifier η-expands a local (or a projection chain out of one) against
  a pair pattern, so `Some(?w)` meets `Some(v)` with `?w := fst(snd(x))`;
- `Abstract` of a field read of a local η-expands the payload where the term
  holds it whole, so rewriting by `v = []` (a later split on the field)
  reaches the `Some(v)` an earlier equation left in the goal
  (`adt_invert`'s payload-field substitution).
  Where the term mentions the payload's local but no occurrence of the field
  is found, `Abstract` refuses rather than answering the constant function,
  which would state a motive that silently does not bind the field.

The kernel's Σ-η makes both readings convertible; nothing here is trusted.

### 3.3 Witnesses as holes

A goal that asks for data before the proofs about it — `Exists<A>(P)`, or a
record whose proof fields mention its data fields (`JoinVd(cy, cn, s1, c0,
tok, …)`, `MeetParts(ly, ln, os, …)`) — gets a hole per witness (`hole`,
`holes` over the constructor function `ctors` returns). Which fields are
witnesses is read off the constructor's telescope `(f_0: T_0) → (f_1: T_1)
→ …`, one `Open` at a time: `f_i` is a witness when a later `T_j` mentions
it (the binder is `dependent`) and `T_i` is not itself a proposition the
solver proves (an equation, a connective). Every other field — a domain
invariant record like `InvAt(h, w)` among them, whatever its head — is an
obligation, proved once the witnesses are solved. Each equation the
proof fields reach through `∧` is matched against the equations in context
(and first against its own two sides), so `hy: yes.verdict(…) = VOk(cy')`
solves `?cy := cy'`. Only when every witness is hole-free (`hole_free`) is
each proof field handed to the solver as an ordinary goal; otherwise the
driver falls back to trying locals of the witness's type.

The host supports this on partial terms: `whnf` of a type mentioning a hole
reduces by β and ι alone in the current world (δ would read a hole's index
as a module definition), and `view` reads `El` of an applied type code
(`And(A, ?B)`) as its declaration. A hole is solved by `Defeq` against a
committed side, in the scope where it was made.

### 3.4 Transparent predicate aliases

A goal or hypothesis spelled through a definition that unfolds to a
connective (`fn HasKeyAt(…) → Type { g < n ∧ … }`, `fn SwissHas(…) → Type {
∃ g, … }`) is read at its unfolding: `intro_all` and the field driver restate
an alias goal as the `∧`/`∃`/`Π`/equation it unfolds to
(`unfold_alias_goal`), and an alias hypothesis is restated the same way
before it is unpacked (`retype_alias_hyp`). Primitive carriers, the
connectives themselves and definitions that unfold to anything else
(`Nat::lt` to a `match`, a record to itself) are left alone, so nothing is
unfolded without end. An `∧`/`∃`/record hypothesis is read into the hints by
its projections (`h.witness`, `h.proof.left`, …) rather than split by
`cases`, which would only restate it; only `∨` is split.

### 3.5 First-order steps

What the core (§6) leaves of a goal that is not an equation is tried
first-order, with the locals and the hints (record fields, projections) as
candidates (`fo_close`, `solver_push_inv.hthr`):

- **Backward chaining.** A candidate `∀ x̄, P₁ → … → Q` whose `Q` matches
  the goal (`Match`) is applied (`v.no_dup` at `g1 = g2 ∧ l1 = l2`), each
  premise closed by assumption, a hint, `omega`, the core, or a hypothesis
  that states it up to equal subterms (`chain_premise`).
- **Refutation.** A `False` goal (a `¬P` goal once its `P` is introduced) by
  a candidate ending in `¬Q` whose parameters the conclusion does not fix:
  they are read off the context by laying each premise over the locals'
  statements, exact matches first (`strict_match`, so `g < ctrl.len()`
  binds `?g` before `s < step` could), then loosely (`anti_match`, a
  position whose heads differ skipped), and the instance applied
  (`chain_loose`; `probe_closed` across a rewritten slot list).
- **Transport.** A goal some hypothesis states up to subterms the core
  proves equal (`GroupHasEmpty(ctrl, …slots…)` from
  `GroupHasEmpty(ctrl, …slots2…)`, the hypothesis read at its unfolding
  where the goal was unfolded) is rewritten along those equations
  (`transport_hyp`, `logic::eq_subst_l`).
- **Witnesses.** An `∃` goal's witnesses (nested, through aliases and `∧`)
  are matched against the context's equations with the binders as unknowns
  (`binder_leaves`, `match_binder_leaves`); where none matches outright,
  laid over them loosely, the closest candidate first (`anti_score`: a
  rewritten subterm, `slots.put(…)` over `slots`, is closer than two
  different atoms, `k2` over `key`). The witness is packed with `Exists`'s
  own constructor, so the proof cites only `logic`.
- **`↔`** is a record goal and splits into its two directions; a `¬P` goal
  introduces `P`; `a ≠ b` is `¬(a = b)`.

Local `∀`-equations (`key_same: (i: Nat) → ent_at(ys, i).key = ent_at(xs,
i).key`) and an invariant's implications are handed to the core as lemmas
it instantiates by E-matching (`local_forall_hint`), triggered on a field
read's name where the left side is one (`.key`).

Before pre-inversion splits a hypothesis, the goal is tried once from the
intact hypotheses (`try_core_first`, §6), and a hypothesis that only names a
value (an equation one side of which is a local or a record of locals,
`slot_at(slots2, i) = SwissEntry(key, val)`) is not split
(`naming_equation_split`). `v with { …, .. := by cs_grind() }` runs this
driver once per moved field. Shapes: `lib/_tests/std/tactic/first_order_grind_tests.hthr`;
dogfood: `swiss_table::swiss_update_valid`'s `tag_sound`/`no_dup`.
Known gap: a split of a `match` arm's hidden `__match_eq` can produce a term
only the kernel refuses ([[tactic-match-eq-split-kernel-rejects]]).

## 4. Extending with Domain Rules

A library (such as `lib/lang/ownership/` or `lib/native/bytes_level/`) does not
need to modify `lib/std/tactic/`. The usual way is to **register rules beside
the lemmas** (`lib/std/tactic/solver_laws.hthr` holds only the entry types, so
importing it costs nothing):

```heather
import solver_laws;

register def heap_renamed_take: GrindRule =
    GrindRule(name_of(HeapRenamed), Rewrite, [name_of(Heap::take_renames)]);
```

`cs_grind()`, `induct_grind()`, `push_inv()` and `default_solvers()` take
`frames := registered(FrameRule)`, `rules := registered(GrindRule)` and
`lenses := registered(LensRule)` as parameter defaults, so a `by cs_grind()`
sees every entry registered in its own world — imported modules and earlier
in its own module (docs/metaprogramming/registered-values-design.md). Names are
written with `name_of`, so a misspelled or not-yet-declared lemma is an error
where the rule is written. A rule fires only when its `trigger` global appears
in the goal or a local, so domains do not pay for each other's rules.

- `FrameRule(trigger, lemmas, reads := […], sums := […])`: lemmas for
  `grind`'s E-matching (select-after-store and length laws; read by
  `seq_frame`). `reads := [FrameRead(name_of(read))]` names the reads the
  laws are about, so an undecided key is split (`read_write_frame(read,
  write, lemmas)` builds the one-pair rule); `sums` names delta lemmas
  `f → <write's arguments> → [bound] → write(…).sum_map(f) + f(old) =
  xs.sum_map(f) + f(new)` instantiated at each `sum_map` of the write
  (lib/_tests/std/tactic/seq_frame_put_tests.hthr).
- `GrindRule(trigger, use, lemmas)` with `use` one of `EMatch`, `Rewrite`,
  `Forward`, `Backward` (read by `rule_fire`, see §3).
- `LensRule(rel, symm, monos, frames)`: a disjointness relation for
  `lens_frame`.

Internal calls that build solvers themselves must pass the entries explicitly
(`default_solvers(frames := frames, …)`): a `registered(T)` default is
evaluated where the call is written.

Lower-level hooks remain: pass lemma names/hints via
`cs_grind_with(names, hints)` / `induct_grind_with(names, hints)`, call
`seq_frame_with(rules)` / `lens_frame_with(rules)` / `rule_fire(rules)`
directly, or plug a completely custom `Solver` into `push_inv_with(solvers, bb)`.

The triggered `FrameRule` lemmas and `EMatch` / `Rewrite` `GrindRule`
lemmas are also handed to the native core (§6, `core_rule_names`), so a
leaf instantiates them modulo its classes; `rl_premise` falls back to the
core for a premise the fast closers miss.

Known limits (`issues/rule-fire-inner-scrutinee-split.md`):
`Heap::load_ref_renames` and `copy_renames` still keep their term proofs (the
core's search after splitting `m.fits` thrashes through `referent`'s
well-founded encoding), and the `env_lvl_set_*` / `renv_lvl_set_*` lemmas need
a premise proved from an `∧`-shaped lemma (`renv_set_lens`) and a `match x`
premise that only a split on `x` decides.

## 5. Production Library Usage & Dogfooding Coverage

`cs_grind()` and `induct_grind()` are used directly in production library proofs
(importing only `solver_push_inv` / `solver_induct` to keep module closures
minimal):

- `lib/native/bytes_level/bytes_level_staged.hthr` — 15 staging lemmas
  (`emit_routines_cons_of`, `emit_routines_guarded_cons_of`,
  `routines_valid_cons_of`, `Body::emit_framed_seq_of`, `Option::get_some`,
  `Routine::emit_of`, `Routine::emit_by_of`, `Body::emit_whole_of`,
  `Body::emit_by_seq_of`, `Body::emit_by_branch_of`, `Body::emit_by_loop_of`,
  `Program::lower_plain_emitted`, `Program::lower_guarded_emitted`,
  `Program::lower_of_plain`,
  `Program::lower_of_guarded`, `Program::lower_started_of_lower`).
- `lib/native/bytes_level/bytes_memory.hthr` — 15 memory & renaming lemmas
  (`Heap::load_some`, `related_then`, `related_map_then`, `related_same_then`,
  `related_eq_map`, `related_map_eq`, `Renaming::there_same`,
  `HeapRenamed::block`, `BlocksRenamed::writes`, `HeapRenamed::undefined_there`,
  `HeapRenamed::flags_at`, `rename_shadow_append`, and — through its registered
  `HeapRenamed` rules — `HeapRenamed::fits`, `Heap::read_bytes_renames`,
  `Heap::load_renames`).
- `lib/lang/ownership/sound_vd.hthr` — all 12 verdict-inversion lemmas
  (`vd_then_ok`, `vd_ok_inj`, `vd_own_ok`, `vd_if_true`, `vd_if_false`,
  `vd_if_some`, `vd_if_nil`, and every body kind: `body_verdict_ret`,
  `body_verdict_yield`, `body_verdict_jump`, `body_verdict_do`,
  `body_verdict_join` — the last two synthesize nested `Exists` witnesses and
  the four-witness `JoinVd` record by §3.3).
- `lib/lang/ownership/sound_meet.hthr` — 6 checker-state lemmas
  (`list_map_len_ms`, `msp_var_push_new`, `msp_var_push_old`, `cvar_eta`,
  `msp_ne_of_ge`, and `meet_parts`, the three-witness `MeetParts` record).
- `lib/lang/ownership/sound_write.hthr` — 7 write-soundness lemmas
  (`list_map_map`, `env_set_lens`, `renv_set_lens`, `var_of_inj`,
  `env_get_set_other`, `renv_get_set_other`, and `cst_in_regions_false_mem`
  through `coll_quant` and its registered `CSt::in_regions` `Forward` rule).

Test suites:

- `lib/_tests/std/tactic/blackboard_solvers_tests.hthr` — unit and integration
  suite covering all 10 solvers + `induct_grind` (over `Nat`, `List` and a
  recursive expression AST) + witness synthesis for `Exists` and dependent
  multi-witness records + custom plugins + registered
  `FrameRule`/`GrindRule`/`LensRule` entries + refusal controls.
- `lib/_tests/std/tactic/blackboard_dogfood_tests.hthr` — 29 real-world lemmas
  lifted verbatim from `sound_vd`, `bytes_memory`, `sound_meet`, `sound_write`,
  `checker`, and `bytes_level_frame`.
- `lib/_tests/std/tactic/blackboard_core_tests.hthr` — the native core (§6):
  splits with reverted hypotheses, frame lemmas matched modulo classes,
  constructor congruence and clashes, scrutinee rewriting, a refusal control.
- `lib/_tests/std/tactic/blackboard_staged_dogfood_tests.hthr` — 4 real-world
  staged lowering lemmas lifted verbatim from `bytes_level_staged`.

## 6. The native core (`Congruence`, `crates/elab/src/blackboard.rs`)

Every `push_inv` / `cs_grind` leaf first asks the host one question,
`congruence_at(goal, facts)` (`tactic.hthr`'s `Congruence` request, tag 48),
handing it the caller's names and hints and the sequence frame laws
(`solver_push_inv.hthr`'s `core_frame_lemmas`); only where that refuses does
the micro-solver loop of §2.2 run. Before `pre_invert_and_push` makes its
first hypothesis split, it tries the goal once as well (`try_core_first`):
an equation by the core, anything else by the first-order steps of §3.5
(`fo_close`), both with the locals' record fields and `∀`-equations loaded.
Goals that already close from intact hypotheses (such as
`Program::lower_guarded_emitted`'s `laid_out() = True`, or `v.no_dup` used
backwards across a `slots.put(…)`) then do not split them into a deep case
tree first. The loop asked the host one fact at a time
(`View`, `Whnf`, `Defeq`, …), each a round trip through the tactic's
evaluator, and rebuilt `grind`'s E-graph at every branch; the core answers
the closing question inside the host in one request. `try_full_close` asks it
too (with the blackboard's names), so goals the loop reaches by its own splits
and substitutions get it at saturation.

It reads a hypothesis whose type is a transparent alias of an equation
(`SlotEmpty(ctrl, g, l)`) as the equation, as it reads such a goal, and a
field read a record's declaration left inline (`slot_at(xs, i).key`) as a
node over its record's node: a lemma about the record (`slot_at(xs.put(…),
j) = …`) meets it, and reads of one field of records in one class are one
class (`Just::FieldCong`, proved by `cong` at the read abstracted over its
record).

What one request does, in order, at each goal it visits:

1. **Load** the goal scope's locals and the handed facts: an equation unions
   its sides; `False` is a contradiction; `¬(a = b)` (read through `Not`)
   is a disequality; a record hypothesis is read field by field.
2. **Close** the graph: union-find with a proof forest (each edge says why:
   a hypothesis, congruence, a definitional step, an injectivity field);
   congruence over application spines, a dependent argument compared as
   itself; constructor values congruent by their fields (a constructor is no
   application in the kernel's encoding, so the proof is `cong`/`congr` over
   the constructor as a function of its fields, from `Ctors`, since `Abstract`
   cannot reach a field through the encoding:
   `issues/abstract-field-of-encoded-ctor-constant-motive.md`); two values of
   one constructor make their fields one class (`inj`), two different ones
   or a class meeting a disequality are a contradiction (`absurd`, or the
   disequality applied to the explanation). Calls and field reads join their
   one-step spellings when those are calls, values, locals or method calls
   (`r.there(b)`) (`logic::eq_defn`),
   so `routine_rooms(rs)` meets the hypothesis about the `rooms_rounds(…)` it
   stands for and `set(e, Arg(i), f).args` meets `update(e.args, i, f)`.
3. **Instantiate** the handed lemmas (`∀ x̄, P̄ → l = r`) at each node whose
   call has `l`'s head (read off the lemma's type; cached per request),
   matching modulo the classes (the call is also tried with its arguments
   replaced by other members of their classes, a bounded product), proving
   each premise left unsolved: `¬(a = b)` by opening it and finding a
   contradiction in a graph of its own, an equation by the graph, anything
   else by `omega`; a premise whose type still mentions an earlier hole
   is solved by assumption (holes are filled last to first).
   **Reflect** a connective or comparison whose class has a `Bool`
   constructor (formerly `bool_reflect`): `!b`, `a && b = True`,
   `a || b = False`, `a.same(b)` (a union or a disequality), `a.leb(b)` (an
   order for `omega`), each a `solver_bool::br_*` / `Nat` law applied to the
   class's explanation. **Cancel** by a hypothesis `∀ x, g(f(x)) = x`
   (formerly `inj_cancel`, e.g. a `Renaming`'s `back_there`): an `f` call
   whose class holds another `f` call, or meets a `g` spelling, gets
   `g(f(x)) = x` instantiated, so `f` acts injectively.
4. **Close the goal**: a contradiction proves anything (`logic::false_elim`);
   an equation whose sides are one class is the explanation (`trans`, `sym`
   over the forest); definitionally equal sides are `rfl`; an order or a
   `Nat`/`Int` equation goes to `omega` with the classes' equations beside.
5. **Unblock** an equation in two phases. The sites are each side's
   outermost stuck `match` (outermost first), then the scrutinee each side's
   reduction is stuck on, deepest first as `split_all` finds it
   (`goal_combinators::blocking_scrutinee`); each site is a chain of
   scrutinees inwards (a field read looked into for its record, a call for
   what it is stuck on), the side unfolded at its head until it spells it.
   *Phase 1 rewrites*: the first chain element whose class has a constructor
   value is rewritten to it (`logic::eq_subst_l` at the goal abstracted
   over it), the goal's sides reduced by ι where that exposes a redex, and the
   goal solved again. *Phase 2 splits*, only if no rewrite applied, preferring
   a scrutinee both sides share (syntactically after a one-step unfolding,
   then by class, then one side's class mentioning the other's term), then an
   undecided `Nat::leb` / `Nat::same`, then the chain-ending locals. A local
   is split (`Cases`), the hypotheses that mention it reverted into the goal
   first so each branch reads them at its constructor; any other term is split
   with an equation. So `all_five(a, b, c, d, e) = True` with each argument
   `True` closes in five rewrites and no split.

Every step is an ordinary `Expr` over handles and the laws named in the
module's doc, reified and checked like any tactic's result; nothing in the
core is trusted. Its search is bounded per request (`SOLVE_BUDGET` goals,
`SPLIT_DEPTH` nested splits, `REWRITE_DEPTH` rewrites, `NODE_BUDGET` nodes,
`INSTANCE_BUDGET` lemma instances), and it runs with the goal arena's
restart switched off (`GoalArena::without_restarts`): a tactic run that
reserves goal slots mid-run (`omega`'s and `ring`'s atom lists) no longer
restarts the whole declaration's elaboration, which before was most of a
`cs_grind` proof's cost.

`HEATHER_CC_TRACE=1` prints which route each visited goal took, or why none
closed it. `HEATHER_SAY_TRACE=1` echoes each tactic `say` as it is made (a
run that exhausts its request budget still shows its trail), and
`HEATHER_TACTIC_PROFILE=1` counts and times each tactic's requests by kind.

What stays in the Heather solvers: `bool_reflect` and `inj_cancel` (still
there for goals the core refuses; `bool_hyp_step` reflects only locals and
hints it has not read before, tracked by the blackboard's `reflected`),
`mem_frame`, `bv_mod`, the invariant-record
driver, and every custom `Solver` handed to `push_inv_with` — they run as
before wherever the core refuses.
