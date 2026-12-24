# Area 2: Tactics and Automation

- **Before:** `legacy-final-2026-12` (`c2f4c5bd9c2843968b07a53b431d6c911b559959`)
- **After:** `origin/master` (`39bdada8724676dc062f6c8f508e2fd1701de959`)
- **Ledger coverage:** 30 / 30 files (`47,492` lines, 0 unread)
- **Opponent pass:** 20 Class A/C findings challenged (`T-01, T-02, T-04..T-21`); **0 removed**, **13 reclassified** (2 substantive: `T-20` A → D, `T-15` A → C; 11 compound-tag tightenings + major `bv_omega` factual correction on `T-09`), **7 confirmed** as-is (`T-03` and `T-22` verified Class D).

---

## Findings

### T-01 — Named goal holes (`?name`) with deferred `on ?name := expr;` discharge and multi-goal arena removed
- **Class:** C (single-goal `?name` inspection works on master, deferred `on` discharge and multi-goal arena are gone; `origin/claude/design-goals:docs/language/working-on-goals-design.md:19` proposes NOT bringing back `on ?name := e;`)
- **Area:** 2 (Tactics and automation)
- **What you could do before:** `crates/elab/src/goals.rs:1-1127` (`GoalArena`) allowed multiple `?name`/`?` holes in one block, deferred discharge at block end via `on ?name := expr;`, per-case disambiguation (`?step.1`), origin tracking, and proof/atom slot lifting.
- **What happens today:** `crates/elab-v2-arena/src/lib.rs:1420` and `tactics.rs:176-179` immediately error on the first `?name` hole (printing that single goal and context); `syntax-v2` parses `on ?name := ...`, but `elab-v2-arena` has no `on` discharge or `GoalArena` (`apply` does report multiple subgoals of one call at `tactics.rs:365-377`). Tracked open in `docs/library/surface-plan.md:72`.
  - Searches: (1) `/\bon\s+\?/` → 3 hits (all `syntax-v2`, 0 in `elab-v2-arena`); (2) `/GoalArena|solve_named/` → 0 hits; (3) `/Stmt::On|OnTarget/` → 0 hits.
- **Who used it:** `33` legacy `lib/` files (`141` occurrences of `on ?hole :=`).
- **Why it matters:** Authors cannot leave named subgoals in a proof body and discharge them cleanly at the end of a block.
- **How to get it back:** Decide with Minus on `origin/claude/design-goals`'s alternative (`apply f(...);` + named args) vs rebuilding `on ?name :=` (size: medium).
- **How sure:** Certain.

### T-02 — `split_all; all_goals { body }` goal-tree combinator and stuck-match splitting missing
- **Class:** A (lost by accident; `docs/library/surface-plan.md:72` marks *"tactics over every goal | open, lost in the move to K1"*; `origin/claude/design-goals:docs/language/working-on-goals-design.md:20` proposes `match x { _ => t }` instead, undecided)
- **Area:** 2 (Tactics and automation)
- **What you could do before:** `crates/elab/src/goal_combinators.rs:1-1912` ran `split_all` over finite locals and stuck `if`/`match` scrutinees in both goal and hypotheses, abstracted co-occurrences, injected word Nat facts, closed contradictory arms via `absurd`/`refl`, and ran an arbitrary user tactic block over all remaining leaves via `all_goals { ... }`.
- **What happens today:** `Surface::AllGoals` exists only in `crates/syntax-v2/src/{lib.rs:138,parser.rs:1613,fmt.rs:68,628}` (0 hits in `elab-v2-arena`). Note that K1's new `by ground(...)` (`tactics/ground.rs`, 2,013 uses in `lib/`) covers many automatic split cases, and `match x { _ => t }` covers explicit single-scrutinee splits, but there is no user-supplied leaf tactic over auto-discovered stuck scrutinees.
  - Searches: (1) `/split_all|SPLIT_STUCK/` → 0 hits; (2) `/all_goals|AllGoals/` → `syntax-v2` only; (3) `/finite_inductive|split_stuck|case_path/` → 0 hits.
- **Who used it:** `16` files (`35` occ) `split_all`; `22` files (`53` occ) `all_goals`.
- **Why it matters:** Case-splitting proofs over several booleans/enums with a custom closing tactic (`by omega` / `by rw`) now require nested manual `match`es.
- **How to get it back:** Land wildcard `match x { _ => t }` from `design-goals` or add `all_goals` in `elab-v2-arena` (size: small–medium).
- **How sure:** Certain.

### T-03 — `cases h;` and `invert h;` hypothesis-inversion statements dropped
- **Class:** D (dropped as standalone statement syntax: `docs/kernel/k1-language-cut-list.md:88`: *"`induct` / `invert` / `cases` / `suffices` / `require` stmts ... DROP (or move into `by { ... }`)"*; not yet moved into `by`)
- **Area:** 2 (Tactics and automation)
- **What you could do before:** `crates/elab/src/hypothesis_cases.rs` (201 lines) inverted stuck call equations `f(x) = Some(y)` along `f`'s branches; `hypothesis_invert.rs` (517 lines) decomposed `&&`/`||`/`!`/`Option`/`Result`/`List::all_bit`/reflection guards into hypotheses.
- **What happens today:** Absent both as statements and inside `by`.
  - Searches: (1) `/CASES_HYPOTHESIS|INVERT_HYPOTHESIS/` → 0 hits; (2) `/hypothesis_cases|hypothesis_invert|and_true_split/` → 0 code hits; (3) `/reflects_true_split/` → 0 hits.
- **Who used it:** `15` files (`72` occ) `cases h;`; `8` files (`33` occ) `invert h;`.
- **Why it matters:** Dropping standalone statement syntax was intentional, though having an `invert` tactic inside `by` would still help parser/program proofs.
- **How to get it back:** Leave dropped as statements; optionally add `by invert(h)` later (size: medium).
- **How sure:** Certain.

### T-04 — Auto-generated functional induction principles (`f::induct`) and branch equations (`f::True`/`f::False`) missing
- **Class:** A (no drop decision for `f::induct` or branch equations in `k1-decreases-acc-design.md` or `k1-language-cut-list.md`; standalone `induct` statement syntax is separately Class D at `k1-language-cut-list.md:88,96`)
- **Area:** 2 (Tactics and automation)
- **What you could do before:** `crates/elab/src/function_induction.rs:1-1192` automatically generated `f::induct` for structural and `decreases` functions (separating fixed vs varying parameters, supplying branch equations and IHs per leaf) and paired it with `induct f(args)`.
- **What happens today:** `crates/elab-v2-arena/src/decreases.rs:308,343,470-473` registers only `f#step`, `f#agrees`, `f_eq`, and `f`; `loops.rs:5-6,49-50,108-109` registers only `f::loop` and `f::loop_eq` (`docs/proof-guide.md:142-145` confirms manual `Condition::taken`/`Condition::skipped` after `f_eq`).
  - Searches: (1) `/function_induction|INDUCT_LEAF/` → 0 hits; (2) `/::induct|#induct|induct_step/` → 0 hits; (3) `/induction principle|case_False/` → 0 code hits.
- **Who used it:** `26` files (`80` occ) `induct f(...)`; `4` files (`9` occ) `::induct`.
- **Why it matters:** Proving properties of non-trivial recursive functions requires re-proving the function's own case-split structure by hand.
- **How to get it back:** Generate `f::induct` in `decreases.rs` / `nominal.rs` alongside `f_eq` (size: medium–large).
- **How sure:** Certain.

### T-05 — Multi-step `by { ... }` tactic blocks and tactic combinators redesigned out
- **Class:** B (settled redesign: `docs/kernel/k1-language-cut-list.md:83,93` `REDESIGN (expr-position)` and `docs/kernel/k1-expr-tactics-design.md:9-59`: *"Inside an ordinary `{ ... }` block, `let h: P = rw(e, rest);` and `let h: Q = omega();` are just ordinary `let` bindings — no separate tactic-statement grammar needed"*)
- **Area:** 2 (Tactics and automation)
- **What you could do before:** `crates/elab/src/host.rs:3229-3297` ran arbitrary `Tac<Expr>` combinator scripts (`seq`, `orelse`/`first`, `try_tac`, `repeat`, `complete`, `assumption`, `intro`, `cases`) from `lib/std/tactic/tactic.hthr` (2,232 lines), including inference-position `by`.
- **What happens today:** `crates/elab-v2-arena/src/tactics.rs:133-144` restricts `by { ... }` to a single tactic call (`"expected one tactic call in by block"`) or `by calc { ... }`; `by_alone` (`tactics.rs:162-168`) allows only `by ground(...)` in inference mode. Expression-position tactics work directly in checking mode (`lib.rs:1417-1418,1533-1546`).
  - Searches: (1) `/expected one tactic call in by block/` → `tactics.rs:140,144`; (2) `/<;>|first_tactic|repeat_tactic|try_tactic/` → 0 hits; (3) `/X::By/` → single-call dispatch only.
- **Who used it:** `40+` solver modules importing `lib/std/tactic/tactic.hthr`.
- **Why it matters:** Intentional architecture simplification, though authors lose in-block combinators like `try`/`first`/`repeat`.
- **How to get it back:** Keep expr-position design; expose combinators via Heather `Tac` functions if `TacHost` is expanded (T-17).
- **How sure:** Certain.

### T-06 — Rewriting (`rw` / `rewrite`) missing `in := hyp`, multi-occurrence `at := [...]`, setoid `≈` rewriting, statement form, and squash-motive repair
- **Class:** C (partly there, weaker; `origin/claude/design-goals` commit `09eed1379` prototypes `rw(h); p`, `rw(h) in p;`, and `register rw` along `≈` in a 441-line `tactics/step.rs`, but still omits `at := [...]` and `SquashRepairer`)
- **Area:** 2 (Tactics and automation)
- **What you could do before:** `crates/elab/src/rewrite.rs` (1,245L), `rewrite/relation.rs` (2,433L), `rewrite/squash.rs` (1,197L), and `relational_context/` supported `rewrite(h1, ..., hn, e)` on any goal, `at := [k1, k2]`, `in := hyp`, `rewrite h1, h2;` block statements, setoid `≈`/`R(a, b)` rewriting (including under `λ` via `Pointwise` and `rel_cong`/`rel_derive`), and dependent `∥P(a)∥` motive transport (`SquashRepairer`).
- **What happens today:** `crates/elab-v2-arena/src/tactics.rs:518-520,607-615` rejects all named args (`in :=`, `at :=`), allows only a single 0-indexed `(rule, n)` occurrence, and `k1-tactics/src/rw.rs:208` requires `Id(carrier, x, y)` (no `≈`, no `rewrite h1, h2;` statement form, no `SquashRepairer`). (`by ground(h, at = hyp)` at `tactics/ground.rs:194-197` provides a partial `Id`-only hypothesis rewrite workaround.) Tracked open in `docs/library/surface-plan.md:100`.
  - Searches: (1) `/rewrite_in|elab_rewrite_in/` → 0 hits; (2) `/SquashRepairer|RewriteMotive/` → 0 hits; (3) `/RelationRewrite|PreservesRelation|Respects2/` → 0 hits.
- **Who used it:** `399` files (`3,286` occ) `rewrite(...)`; `177` files (`889` occ) `in :=`; `116` files (`495` occ) `rewrite` statement; `31` files (`69` occ) `at :=`; `21` files (`181` occ) `rel_cong`.
- **Why it matters:** Rewriting hypotheses, rewriting non-equation goals, and rewriting along `≈` are core daily proof moves across algebra and analysis.
- **How to get it back:** Land `origin/claude/design-goals` (`step.rs` restores statement `rw`, `rw in`, and `≈` rewriting) and add multi-occurrence `at` + `SquashRepairer` (size: medium).
- **How sure:** Certain.

### T-07 — `by simp` drastically reduced (Class C) and `register simp` silently accepted as a no-op (Class E)
- **Class:** C (`by simp` drastically weaker) + E (`register simp` parsed and stored in `.k1r` sidecars without typecheck, then never read anywhere — silent no-op affecting 7 live `lib/` declarations)
- **Area:** 2 (Tactics and automation)
- **What you could do before:** `crates/elab/src/rewrite/simp.rs` (1,226L) and `rewrite/statement.rs` (689L) provided `simp_only` with `discharge :=`, `then :=`, `using :=`, `simp_show`, `simp_check`, `fn` unfolding with auto-fetched branch equations, cycle diagnostics, `=`/`≈`/`↔` rewriting (under `∧`/`∨`/`↔`/`¬`/`→`/`∀`/`∃` via `iff_*_congr`), and `by simp()` over registered simp tables.
- **What happens today:**
  - `by simp(r1, ...)` (`tactics.rs:518-520,786-790`, `k1-tactics/src/lib.rs:361-364`) accepts ONLY explicit `Id` (`=`) rules with no side conditions, no named options, no `↔`/`≈`, no `fn` unfolding (requires separate `by expose`), and no registered simp set (used once across all of `lib/`).
  - **Silent no-op verified line by line:** `crates/elab-v2-arena/src/linked.rs:60-71` calls `register_typed("simp", ...)`, which returns `Ok(false)` at `registrations.rs:84`, and `linked.rs:67-70` silently appends `RegistryRow { table: "simp", ... }` without type checking. `registrations.rs:43-44` (`import_registrations`) reads ONLY `"tactic"`, `"GrindRule"`, `"grind"`, `"native"`, and `"omega"` — `"simp"` is read **0 times** anywhere in `crates/`, even though 7 live `lib/` lines (`lib/std/sys/machine/part.hthr:180`, `stored.hthr:430,432,434`, `lib/std/tactic/core/support.hthr:190,252`, `lib/c0/k0_batch.hthr:395`) write `register simp ...;`.
  - Searches: (1) `/simp_only|simp_show|simp_check/` → 0 code hits; (2) `/iff_and_congr|StatementStep/` → 0 hits in `elab-v2-arena`/`k1-tactics`; (3) `grep -rn '"simp"' crates/elab-v2-arena/src/ crates/k1-modules/src/` → 0 reads.
- **Who used it:** `18` files (`215` occ) `simp_only`; `6` files (`16` occ) `simp_check`; `7` live `register simp` lines on master today.
- **Why it matters:** Contributors writing `register simp` on master believe they are registering simplifier rules when nothing reads them, and `by simp` cannot simplify propositions (`↔`) or setoids (`≈`).
- **How to get it back:** Either wire `"simp"` in `registrations.rs` + `tactics.rs::simp` or refuse unknown `register` tables loudly (small), and add `↔`/`≈` + `then`/`using` support to `simp` (medium–large).
- **How sure:** Certain.

### T-08 — Automatic congruence by anti-unification (`cong(p)` / `lgg`) missing
- **Class:** A (no drop decision in cut-list or design docs)
- **Area:** 2 (Tactics and automation)
- **What you could do before:** `crates/elab/src/lgg.rs:1-1712` provided `cong(p)` in checking position: given expected `X = Y` and `p : s = t`, it anti-unified `X`/`Y` against `s`/`t` (syntactically and up to conversion) to synthesize the congruence context automatically without writing a lambda.
- **What happens today:** `crates/elab-v2-arena/src/tactics.rs:695-713` offers only `by congr_args(head, proofs...)`, which requires naming the exact outer head constant and passing one proof for every differing top-level argument.
  - Searches: (1) `/\blgg\b|lgg_body|first_difference/` → 0 hits; (2) `/\bcong_fn\b|"cong"/` → 0 hits in `elab-v2-arena`; (3) `/congr_args|anti-unif/` → only `congr_args`.
- **Who used it:** `159` legacy `lib/` files (`1,101` occ) `cong(`; `484` files (`10,630` occ) `cong_fn(`.
- **Why it matters:** `cong(p)` is one of the highest-leverage one-line proof closers when two sides differ inside a nested subexpression.
- **How to get it back:** Port syntactic + conversion anti-unification `cong(p)` into `elab-v2-arena/src/tactics.rs` (size: medium).
- **How sure:** Certain.

### T-09 — `omega` degraded on explicit args (`omega(h...)`), general `Int` arithmetic, `Nat` div/mod reflection, and Bool guards (note: BitVec `omega` IS supported via `register omega`)
- **Class:** C (partly there: Nat linear `omega` + `register omega` facts + 15 `Word::*` BitVec facts in `lib/std/data/bitvec/facts.hthr:106-134` work well, but several legacy `omega` capabilities are absent)
- **Area:** 2 (Tactics and automation)
- **What you could do before:** `crates/elab/src/omega.rs` (1,300L) + `omega_cert.rs` (9,391L) handled full `Int` linear arithmetic (`<`, `<=`, `=`, `≠`, `+`, `-`, `*`, negation, `div`/`mod`), `omega(h1, ...)` explicit fact arguments and `omega_only(...)`, general `Nat` `div`/`mod` reflection, `∨`/`∧`/`↔` goals and `&&`/`||`/`!`/`leb` Bool guard splitting, plus `bv_omega` packed-field/mask/word-guard goals.
- **What happens today:**
  - `crates/elab-v2-arena/src/tactics.rs:590` rejects all arguments (`"{name} takes no arguments"` — no `omega(h...)` or `omega_only(...)`).
  - `crates/elab-v2-arena/src/tactics/carrier.rs:36-47,60-126` and `crates/k1-omega/src/int_cases.rs:14-42,85-86` support `Int` ONLY for `OfNat`/`NegSucc` constructor stripping on `Id(Int, ...)` or `iLe` over `0..=6` leading `Int` binders (no `Int::add`/`sub`/`mul`, no `iLt`, no general `Int` `=`/`≠`/`div`/`mod`).
  - `Nat` `div`/`mod` relies on 4 registered facts in `lib/std/num/facts.hthr:39-45`; `omega_in` (`tactics.rs:1061-1108`) splits `Or`/`And` hypotheses (up to 8 binders) but not arbitrary Bool guards or `∨`/`↔` goals.
  - **Correction verified by opponent pass:** BitVec arithmetic IS handled by `by omega` via `tactics/facts.rs` + 15 `register omega Word::*` theorems (`lib/std/data/bitvec/facts.hthr:106-134`), though explicit `bv_omega(args)` and signed/arbitrary-width extensions remain missing.
  - Searches: (1) `/omega_only|takes no arguments/` → `tactics.rs:590`; (2) `/split_bool_guards|normalize_nat_mod/` → 0 hits; (3) `/prove_i_le|int_omega|iLt/` → `carrier.rs:72,113`, `int_cases.rs:21` (0 hits for `iLt`).
- **Who used it:** `617` files (`11,771` occ) `omega`; **`301` files (`5,921` occ) `omega(args)`**; `79` files (`589` occ) `bv_omega`.
- **Why it matters:** `omega(h1, h2)` was used 5,921 times across 301 files to feed lemmas directly into `omega` without `have` boilerplate, and general `Int` arithmetic is currently mostly broken in `omega`.
- **How to get it back:** Accept extra fact args in `omega(...)` (small); extend `k1-omega` to full `Int` linear arithmetic and `iLt` (medium–large).
- **How sure:** Certain.

### T-10 — `cutsat` reduced to a manual cut-replay wrapper (not an automatic CutSat LIA solver)
- **Class:** C (same tactic name, far weaker capability)
- **Area:** 2 (Tactics and automation)
- **What you could do before:** `crates/elab/src/cutsat.rs` (1,511L) + `cutsat_cert.rs` (483L) ran a full model-based LIA CutSat decision procedure over `Int` and `Nat` with divisibility constraints (`d | p`), automatic Cooper splits, disequality splits, and `have`-DAG certificates.
- **What happens today:** `crates/elab-v2-arena/src/tactics/carrier.rs:20-27` only passes user-supplied `Cut::Derive` terms to `k1-omega/src/cutsat.rs:32` (max 32 cuts, `Nat` only; `Cut::DivMod` at `cutsat.rs:12-17` is never constructed outside unit tests). `lib/std/tactic/arith/cutsat/{cert,diag,solver}.hthr` sit unwired (0 `register tactic` entries).
  - Searches: (1) `/CooperCase|DvdDrop|SolveDiv|DiseqSplit/` → 0 hits; (2) `/Cut::Derive|Cut::DivMod/` → `carrier.rs:22` (`Derive` only); (3) `/cut_dvd|cooper_period/` → 0 hits.
- **Who used it:** Automatic backend for `omega` (617 files) and `counterexample` on integer gaps/divisibility.
- **Why it matters:** Goals requiring divisibility or Cooper splits fail unless the author writes manual intermediate cuts.
- **How to get it back:** Wire `lib/std/tactic/arith/cutsat/` once `TacHost` supports it, or extend `k1-omega` with divisibility/Cooper splits (size: large).
- **How sure:** Certain.

### T-11 — `nlinarith`, `positivity`, denominator clearing in `linarith`, `¬(a < b)` goals, and integral monomials missing
- **Class:** C (`OrderedRing` `linarith` works well, missing these features; `positivity` → `sign` and denominator clearing in `linarith` are actively prototyped on `origin/claude/design-division` `3ab0e1a79`, and plain `Order` chains on `origin/claude/design-goals` `09eed1379`)
- **Area:** 2 (Tactics and automation)
- **What you could do before:** `crates/elab/src/linarith.rs:1-2202` included `nlinarith` (multiplying pairs of facts + `sq_nonneg`), `positivity`, automatic positive-denominator clearing, `¬(a < b)` goals, and `linarith_integral` monomials.
- **What happens today:** `crates/elab-v2-arena/src/tactics/ordered.rs:109-130` proves `<`, `<=`, `≈`, `Empty`, `And`, and unfolded names (`Bound`) in `OrderedRing`, but lacks `nlinarith`, `positivity`, denominator clearing, `¬(a < b)` goals (`S::Pi(less, never)` is handled in hypotheses at `ordered.rs:180-189`, not goals), and integral monomials.
  - Searches: (1) `/\bnlinarith\b|prove_nonlinear/` → 0 hits; (2) `/\bpositivity\b/` → 0 hits; (3) `/add_denominators|linarith_integral/` → 0 hits.
- **Who used it:** `50` files (`1,045` occ) `linarith`; `6` files (`63` occ) `nlinarith`; `1` file (`2` occ) `positivity`.
- **Why it matters:** Nonlinear inequalities and field-fraction inequalities in analysis/calculus still require manual algebraic steps until `design-division` and `nlinarith` land.
- **How to get it back:** Land `origin/claude/design-division` (`sign` + `x/2` in `linarith`) and `origin/claude/design-goals` (`Order`), then add `¬(a < b)` goals (small) and `nlinarith` (medium).
- **How sure:** Certain.

### T-12 — `ring` degraded on `=` goals (`Nat`/`Int`/`BitVec`), non-`Var` `Nat` atoms, denominator clearing, powers, and ring homomorphisms
- **Class:** C (`CommRing` `≈` `ring(h...)` works well on master; denominator clearing is prototyped on `origin/claude/design-division` and `pow` on `origin/claude/design-notation`)
- **Area:** 2 (Tactics and automation)
- **What you could do before:** `crates/elab/src/ring.rs:1-3224` supported `ring(h1, ...)` on `Nat`, `Int`, `BitVec`, and `≈`, arbitrary compound atoms `f(n)` on all carriers, denominator clearing (`inv`/`div`), literal integer powers (`pow`), and ring homomorphisms (`Dyadic::rat`, `CReal::ofRat`, `Rat::ofInt`, `OrderedRingHom`).
- **What happens today:** `crates/elab-v2-arena/src/tactics.rs:587-588` rejects hypothesis args on `Nat`/`Int`/`BitVec` `=` goals (`"`ring` can use equations for a type with a `CommRing` instance, and there is none here"`). `crates/k1-tactics/src/ring.rs:116-127,251-271` requires every `Nat` polynomial atom to be a bare `Var(i)` (rejecting `f(n)`). `tactics/relation.rs:274-308` lacks denominator clearing, general `pow`, and ring homomorphisms on master.
  - Searches: (1) `/clear_denominators|OrderedRingHom/` → 0 hits; (2) `/CommRingOfInt|literal_power/` → 0 hits; (3) direct read of `tactics.rs:587-588` and `k1-tactics/src/ring.rs:116-127`.
- **Who used it:** `71` files (`707` occ) `ring`; `35` files (`258` occ) `ring(args)`.
- **Why it matters:** Even `examples/first-steps/sums.hthr` had to replace a 1-line `ring(k.triangle_closed())` with a helper theorem and 3-step `calc` because `Nat` `ring` rejects hypothesis equations and non-variable atoms.
- **How to get it back:** Generalize `k1-tactics/src/ring.rs` to abstract compound subterms + accept `=` hypothesis equations (medium); land `design-division` and `design-notation` for `inv`/`pow`.
- **How sure:** Certain.

### T-13 — `by grind` drastically reduced; `cs_grind`, `cdcl_cc`, `hgrind`, and 18 `solver_*` tactics missing or unwired
- **Class:** C (`by grind` exists on master but is far weaker; `cs_grind`/`grind` redesign is separately Class B at `docs/kernel/k1-language-cut-list.md:87`, and ported `lib/std/tactic/cc/hgrind_core.hthr` etc. are unwired)
- **Area:** 2 (Tactics and automation)
- **What you could do before:** `lib/std/tactic/hgrind*.hthr` (14,156L), `cdcl_grind.hthr`, and 18 `solver_*.hthr` modules (~11,000L) provided congruence closure + E-matching + Nelson–Oppen combination with `omega`/`ring`, constructor injectivity/disjointness, `cs_grind`, `cdcl_cc`, and compositional invariant/frame/loop tactics (`push_inv`, `frame_from`, `verify_loop`, etc.).
- **What happens today:** `crates/elab-v2-arena/src/tactics/grind.rs` (167L) + `crates/k1-tactics/src/grind.rs` (148L) only runs `apply_fact`, `simp_eq(64)`, `expose(64)`, 32-state BFS `local_paths`, single-step `rw`, and `decide` — 0 uses in `lib/`. `lib/std/tactic/cc/{hgrind_core,dag_grind,egraph_conflict,forest_cc,incremental_grind}.hthr` have 0 `register tactic` entries (unwired). Note that K1's new `by ground(...)` (`tactics/ground.rs`, 2,013 uses in `lib/`) covers many quantifier-free program goals, but not quantifiers, registered rule tables, or congruence closure with disequalities.
  - Searches: (1) `/cs_grind|hgrind|grind_split|grind_by/` → 0 in `elab-v2-arena`/`k1-tactics`; (2) `/cdcl_cc|push_inv|frame_from|verify_loop/` → 0 hits; (3) `grep -rn "by grind" lib/` → 0 hits.
- **Who used it:** `53` files (`429` occ) `cs_grind`; `40` files (`447` occ) `solver_*`; `15` files (`92` occ) `cdcl_cc`; `13` files (`129` occ) `by grind`.
- **Why it matters:** Verified systems/data-structure proofs relied heavily on `cs_grind` and `solver_*` to automate frame/invariant preservation.
- **How to get it back:** Expand `TacHost` (T-17) so Heather-compiled `hgrind_core` / `cs_grind` run as external/K1 proof producers per `k1-language-cut-list.md:87` (size: large).
- **How sure:** Certain.

### T-14 — Domain tactics missing or unwired (`norm_num`, `intervals`, `mono`, `sets`, `wlog`, `reflect`, `cast`)
- **Class:** A (no cutover decision drops these tactics; 5 sit as unwired `.hthr` files in `lib/std/tactic/` with 0 `register tactic` lines, 2 have no file at all)
- **Area:** 2 (Tactics and automation)
- **What you could do before:** `lib/std/tactic/{norm_num,norm_num_real,interval_tactic,mono,set_tactic,wlog,reflect,cast}.hthr` exposed `by norm_num()`, `by intervals(...)`, `by mono()`, `by sets()`, `by wlog(...)`, `by reflect(h)`, and `by cast()`.
- **What happens today:** None appears in `tactics.rs:42-44`, and `grep -rn "register tactic" lib/` returns **0** hits across all of `lib/`. Five files (`arith/norm_num.hthr`, `core/{mono,mono_laws,wlog,reflect_kit}.hthr`, `cc/set_tactic.hthr`) exist only as unhooked data modules; `intervals`/`norm_num_real`/`cast` are absent.
  - Searches: (1) `/norm_num|interval_tactic|intervals\(/` → 0 hits in `crates/`; (2) `/\bmono_with\b|\bset_tactic\b|\bwlog\b/` → 0 hits in `crates/`; (3) `grep -rn "register tactic" lib/` → 0 hits.
- **Who used it:** `17` files (`116` occ) `by sets`; `7` files (`66` occ) `intervals`; `5` files (`92` occ) `norm_num`; `4` files (`96` occ) `by mono`; `3` files (`16` occ) `wlog`; `3` files (`14` occ) `reflect`.
- **Why it matters:** Set algebra (`by sets`), numeric evaluation (`by norm_num`), and interval arithmetic (`by intervals`) are not callable in proofs today.
- **How to get it back:** Wire the 5 already-ported tactic modules once `TacHost` supports them, or add Rust fast-paths for `sets`/`norm_num` (size: medium).
- **How sure:** Certain.

### T-15 — General counterexample synthesizer (`counterexample.rs`) narrowed to solver-specific models
- **Class:** C (opponent pass reclassified A → C: `omega`, `bv_decide`, and `finite_cases` DO emit counterexamples on master, while general post-failure synthesis for arbitrary tactics/ADTs/overflow is gone)
- **Area:** 2 (Tactics and automation)
- **What you could do before:** `crates/elab/src/counterexample.rs:1-1532` ran automatically on ANY failed `omega`/`bv_omega`/`by` tactic using CutSat + Nitpick-style bounded enumeration over `Bool`, `Nat`, `Int`, `BitVec(w)` boundaries, `Option`, `List`, flat inductives, and records — printing evaluation-confirmed `hypothesis holds:`, `the goal is false there:`, and `overflow:` wrap diagnostics.
- **What happens today:** Only `omega` (`tactics.rs:1198,1216`, `facts.rs:732`), `bv_decide` (`bv.rs:443-470`), and `finite_cases` (`tactics.rs:995-1002`) print solver-specific countermodels. No general ADT/list/record counterexample enumerator, no evaluation confirmation breakdown, and no `overflow:` wrap diagnostic exist.
  - Searches: (1) `/HEATHER_COUNTEREXAMPLE_TRACE|Counterexamples|possible counterexample/` → 0 hits; (2) `/overflow:|hypothesis holds:/` → 0 hits; (3) `/MAX_ASSIGNMENTS|render_word/` → 0 hits.
- **Who used it:** Every failed proof across the codebase (`crates/elab/tests/counterexample.rs`).
- **Why it matters:** When a non-arithmetic proof fails on a false statement over `List`/`Option`/enums, users get no concrete counterexample showing why the claim is false.
- **How to get it back:** Port bounded enumeration counterexample enricher over `k1-arena` evaluation (size: medium).
- **How sure:** Certain.

### T-16 — `known`, `subst`, `absurd`, and `When` tested calls (`f?(args)`) missing; `by decide` ignores `Decide<G>` typeclasses
- **Class:** C (`by decide` exists on master and `Decide<P>` is used by `if`/`while` in `condition.rs:44-45`, while `by decide` ignores `Decide<G>`, and `known`/`subst`/`absurd`/`f?(args)` are absent — Class A sub-items)
- **Area:** 2 (Tactics and automation)
- **What you could do before:** `crates/elab/src/tested.rs:1-858` provided `known` (discharging locals, `∥P∥` release/recover, constructor clashes, conjunctions, Bool guards, `omega` fallback) and `When<T, P>` tested calls (`xs.at?(i)`). `subst(h, e)` eliminated variables across context + goal; `absurd(h)` refuted constructor clashes; `decide` consulted `Decide<G>` typeclass instances.
- **What happens today:** `known`, `subst`, `absurd`, and `f?(args)` do not exist (`lib/std/core/when.hthr` keeps the `When` type, `scope.rs` handles omitted proof-from-scope args, and `ground` does internal clash/subst). `by decide` (`crates/k1-tactics/src/decide.rs:146-281`) performs only bounded finite-enum search (depth 24, Nat < 48) and never queries `Decide<G>`.
  - Searches: (1) `/KNOWN_GENERATED|known_plain|When::of/` → 0 hits; (2) `/subst_local|LocalSubsts/` → 0 hits; (3) direct read of `crates/k1-tactics/src/decide.rs:146-281` and `tactics.rs:550-555`.
- **Who used it:** **`449` files (`6,364` occ) `absurd(`**; **`140` files (`2,772` occ) `known`**; `20` files (`115` occ) `subst(`.
- **Why it matters:** `absurd` and `known` were among the top 5 most-used proof moves in legacy Heather, and `by decide` ignoring `Decide<G>` breaks the connection between decidability instances and proof discharge.
- **How to get it back:** Wire `Decide<G>` instance lookup into `by decide` (small, ~40 LOC); add `absurd` and `subst` (small–medium).
- **How sure:** Certain.

### T-17 — Tactic host protocol (`TacHost` / `TacRunner`) reduced from 53 requests (10,000 budget) to 19 requests (64 budget), with no `Sat` hook
- **Class:** C (partly there, much narrower)
- **Area:** 2 (Tactics and automation)
- **What you could do before:** `crates/elab/src/host.rs:590-700` exposed **53** `Request` variants (including `Cases`, `Arith`, `BvArith`, `RingEq`, `Simp`, `Sat` invoking CaDiCaL LRAT in `host/sat.rs`, `CutSatSolve`, `CCSolve`, `Synth`, `Body`, `Arms`, `Fields`, `Inj`, `Absurd`, `Abstract`, `Revert`, `Publish`) with `REQUEST_BUDGET = 10_000` (100,000 for generators).
- **What happens today:** `crates/k1-tactics/src/live/requests.hthr:27-47` has **19** `Req` variants (`protocol.rs:163-348`), `crates/elab-v2-arena/src/hooks.rs:45` caps `remaining: Some(64)`, and `Sat`/`Arith`/`RingEq`/`Simp`/`Cases`/`Publish` are absent (`bv_decide` calls CaDiCaL directly from Rust `tactics/bv.rs`).
  - Searches: (1) `/SatView|reaches_refutes/` → 0 hits; (2) `/REQUEST_BUDGET|HEATHER_TACTIC_PROFILE/` → 0 hits; (3) direct read of `requests.hthr:27-47` and `hooks.rs:45`.
- **Who used it:** All 117 legacy `lib/std/tactic/*.hthr` files (71,755 lines).
- **Why it matters:** Blocks moving `hgrind`/`cs_grind`/`cutsat`/`norm_num`/`sets` back into Heather as promised by `k1-language-cut-list.md:87`.
- **How to get it back:** Raise request budget and incrementally add `Cases`/`Arith`/`RingEq`/`Sat` ops to `requests.hthr` + `hooks.rs` (size: medium–large).
- **How sure:** Certain.

### T-18 — Checked value registries (`register def`, `registered(T)`, `name_of(p)`) missing; tactic quotation dropped
- **Class:** C (`register` kept as immutable `.k1r` snapshots per `k1-language-cut-list.md:36,92` and `k1-registry-snapshot-design.md:47,78`, which anticipated `registered(T)` tactic queries that were never wired; `quote_pat`/`quote_term` `$` splices are Class D at `k1-language-cut-list.md:53,96`)
- **Area:** 2 (Tactics and automation)
- **What you could do before:** `crates/elab/src/registered.rs` (234L) supported arbitrary typed `register def x: T = e;`, `registered(T)` -> `List<T>`, `registered_names(T)`, and `name_of(p)`.
- **What happens today:** `linked.rs:60-71` supports only `register <table> <path>;` for hardcoded Rust-consumed tables (`tactic`, `GrindRule`, `grind`, `omega`, `native`), with no `register def`, no `registered(T)` reflection into Heather tactics, and no `name_of(p)`.
  - Searches: (1) `/name_of\(|registered\(|registered_names\(/` → 0 hits; (2) `/quote_pat|quote_term/` → `syntax-v2` parser tests only; (3) direct read of `linked.rs:60-71`.
- **Who used it:** `92` files (`1,888` occ) `name_of(`; `80` files (`288` occ) `register def`; `37` files (`221` occ) `registered(`.
- **Why it matters:** Heather-written tactics cannot read user-registered lemma/rule tables without `registered(T)`.
- **How to get it back:** Expose `view.lookup` / `registered(T)` through `TacHost` per `k1-registry-snapshot-design.md:47,78` (size: medium).
- **How sure:** Certain.

### T-19 — `generate` / `derive` restricted to 2 hardcoded unparameterized forms (`decidable_eq`, `ext`)
- **Class:** C (redesigned as typed builders in `docs/kernel/k1-language-cut-list.md:40,95,119`, which listed `decidable`, `decidable_eq`, `ext`, etc., but only 2 of 6+ derivers exist)
- **Area:** 2 (Tactics and automation)
- **What you could do before:** `lib/std/tactic/derive.hthr` (1,078L) + `host.rs:7186-7450` provided `generate` for `congruences`, `injections`, `disjointness`, `ext` (incl. `R::cong_f`), `decidable(F)` (with `Decide<F>` instance), `decidable_eq(T)` (with `DecEq`/`Decide` instances & parameterized formers), plus custom Heather generators.
- **What happens today:** `crates/elab-v2-arena/src/derive_wire.rs:20-27` hardcodes ONLY `"decidable_eq"` and `"ext"` on a bare `X::Path` (`"unknown generator"` otherwise), and `crates/k1-derive/src/lib.rs:9-19,307-335` rejects `Mutual`, `Indexed`, `Parameters`, `FunctionField`, and `DependentField`, emitting no `Decide`/`DecEq` instances.
  - Searches: (1) `/derive_wire/` → `derive_wire.rs:20-27` (`decidable_eq`/`ext` only); (2) `/congruences\(|injections\(|disjointness\(/` → 0 hits; (3) `grep -rn "derive_decidable\b" crates/` → 0 hits.
- **Who used it:** `61` legacy `lib/` files (`309` occ).
- **Why it matters:** `generate decidable(P)` and `Decide`/`DecEq` instance synthesis save boilerplate on every new inductive or predicate.
- **How to get it back:** Add `derive_decidable_arena`, `congruences`/`injections`/`disjointness`, and `Decide` instance emission to `crates/k1-derive` (size: medium).
- **How sure:** Certain.

### T-20 — `meta fn` slot metaprograms dropped on purpose with DeLaM
- **Class:** D (opponent pass reclassified A → D: `docs/kernel/minimal-core-redesign.md:22,29,57-59` explicitly cites `meta fn` — *"Only two non-test `meta fn` files exist... DeLaM + anonymous lowering is pure cost... What is OUT (Deleted Permanently): All of DeLaM"* — and `k1-language-cut-list.md:53,96` drops `$` splices)
- **Area:** 2 (Tactics and automation)
- **What you could do before:** `crates/elab/src/metaprograms.rs` registered layer-`m` `meta fn ... for <slot>` code-quotation functions (`3` files, `9` occ).
- **What happens today:** Absent in `elab-v2-arena`.
- **Why it matters:** Intentionally retired with DeLaM.
- **How to get it back:** Leave dropped per design.
- **How sure:** Certain.

### T-21 — Scoped proof worlds (`within Dne`, `within Eventually`, `within Squash`) missing
- **Class:** A (lost by accident; zero mention in `k1-language-cut-list.md`, `k1-cutover-plan.md`, `minimal-core-redesign.md`, or `surface-plan.md`, while `docs/language/proof-worlds-design.md` and 5 `issues/proof-worlds*.md` files remain orphaned)
- **Area:** 2 (Tactics and automation)
- **What you could do before:** `crates/syntax/src/within.rs` (723L) supported `within Dne { ... }`, `within Eventually for n { ... }`, and `within Squash { ... }` (`docs/proof-guide.md:629-637`).
- **What happens today:** Parsed into dead `Surface::Within*` in `syntax-v2`; 0 handling in `elab-v2-arena`.
  - Searches: (1) `/within Dne|within Eventually|within Squash/` → `syntax-v2` tests only; (2) `/Surface::Within/` → 0 hits in `elab-v2-arena`; (3) `/__within/` → 0 hits.
- **Who used it:** `27` files (`254` occ) across analysis and squash-heavy proofs (51 files including tests).
- **Why it matters:** `within Squash` and `within Eventually` eliminate deeply nested CPS lambdas in squash and limit proofs.
- **How to get it back:** Port monadic `within` desugaring into `syntax-v2` / `elab-v2-arena` (size: small–medium).
- **How sure:** Certain.

### T-22 — `evidence` ambient proof registry and `import ... for tactics` / `hiding` dropped on purpose
- **Class:** D (`docs/kernel/k1-language-cut-list.md:43`: `evidence | ... | DROP`; `:49`: `import M for tactics; / hiding | ... | SIMPLIFY`)
- **Area:** 2 (Tactics and automation)
- **What you could do before:** `evidence theorem`/`fn` ambient registry (`31` files, `167` occ) and `import M for tactics;` (`53` files, `68` occ).
- **What happens today:** Retired (only parsed in `syntax-v2` compat tests).
- **Why it matters:** Intentionally dropped to eliminate nonlocal cache invalidation.
- **How to get it back:** Leave dropped per decision.
- **How sure:** Certain.

---

## Verified Present / Improved on `origin/master`

- **`calc { ... }` over any `Trans`/`Symmetric` relation** (`tactics/calc.rs`, `k1-tactics/src/calc.rs`): works in expression position or `by calc`, mixes `=`, `≈`, `<=`, `<`, `>=`, `>`, and user relations.
- **`by bv_decide`** (`tactics/bv.rs` + `crates/sat/src/circuit.rs` + `lib/std/tactic/bv/`): fast CaDiCaL LRAT refutations + counterexamples + scope hypotheses (189 uses in `lib/`).
- **`by ground(...)`** (NEW in K1, `tactics/ground.rs`, 4,342L): evaluates, rewrites with listed facts/functions, splits stuck matches, calls `omega`, works in inference position (2,013 uses in `lib/`).
- **`by read`** (NEW in K1, `tactics/read.rs`, 3,366L): proves `Native(f)` using `register native` theorems (70 uses in `lib/`).
- **`by omega` on `Nat` + `register omega` extensible facts** (`k1-omega`, `tactics/facts.rs`, 15 `Word::*` BitVec facts, 4 `Nat` div/mod/min/max facts; 812 uses in `lib/`).
- **`by linarith` on any `OrderedRing`** (`tactics/ordered.rs`, 222 uses in `lib/`) and **`by ring` on `CommRing` `≈` + `by abel`** (`tactics/relation.rs`, 100 uses in `lib/`).
- **`bool_taut`** auto-registered live tactic (`registrations.rs:59-72`, `k1-tactics/src/live/boolean.rs`).
- **Immutable `.k1r` registry sidecars** (`registry.rs`, `registry_cache.rs`) with per-table SHA-256 invalidation.
- **Proofs-from-scope** (`scope.rs`) and **`oracle.rs`/`solution_check.rs`** cleanly replaced by `solve.rs` + `k1-arena`.
