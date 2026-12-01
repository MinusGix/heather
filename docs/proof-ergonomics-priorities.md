# Proof ergonomics & automation: curated priority tracker

A **small, curated** metatracking sheet for the language features, tactics, and
performance fixes that most directly cut proof size and friction in large
Heather developments (ownership, native compiler, IR, stdlib math).

This intentionally tracks only the ~15 highest-leverage items—not the whole
backlog. Each row owns only its rating and sequencing rationale; detailed design
and logs live in the linked issue (`issues/README.md`, rule 1).

## Rating axes

- **Freq (1–5):** How often real proof rounds hit this friction (`5` = every file).
- **Payoff (1–5):** How much proof size, boilerplate, or iteration time it cuts
  when it lands (`5` = deletes an entire class of manual proofs).
- **Effort (`S` / `M` / `L`):** Rough implementation size & risk (`S` = local
  elab/parser/stdlib pass; `M` = new tactic or multi-file elab feature; `L` =
  deep theory combination or architectural change).

---

## Tier 1 — Highest ROI (do first)

| Issue | Kind | Freq | Payoff | Effort | Why it leads |
|---|---|---:|---:|:-:|---|
| [[omega-listed-facts-only]] | Perf | 5 | 5 | S | `omega(h)` still scans all ambient hypotheses, forcing manual hoisting out of every large proof. |
| [[invert-monadic-bool-pipelines]] | Tactic | 5 | 5 | M | One `invert hv;` replaces 30–40% of checker/compiler soundness proofs (`and_then`, `Bool::then`, `&&`, `all_bit`). |
| [[bool-prop-reflection-kit]] | Language | 5 | 4 | S–M | `Reflect(P, b)` + `generate decidable_eq(T)` kills hand-written `same_self`/`same_sound`/`all_bit` boilerplate and feeds `invert`. |
| [[rewrite-conveniences]] | Syntax | 5 | 4 | S | Block-level `rewrite h1, h2;` and auto-`refl` turn nested `rewrite(h1, rewrite(h2, …))` towers into linear scripts. |
| [[elaborated-let-sharing-lost]] | Perf | 4 | 5 | M | Preserving `Rc` sharing on `let` stops exponential term blowup without manual `have`/`shared` workarounds. |

---

## Tier 2 — Force multipliers ("one fell swoop" tactics & architecture)

| Issue | Kind | Freq | Payoff | Effort | Why it matters |
|---|---|---:|---:|:-:|---|
| [[grind-splits-and-theories]] | Tactic | 5 | 5 | L | Nelson-Oppen `grind` + `omega`/`ring` + case splits eliminates the human glue between silos. |
| [[record-invariant-frame-tactic]] | Tactic | 4 | 5 | M | `by frame(old_inv, [bridges…])` closes ~80% of unchanged fields in 20-field indexed invariant preservation lemmas. |
| [[list-index-array-theory]] | Tactic | 4 | 5 | M | Select-store/append/map/filter/len + `omega` theory kills the #1 recurring boilerplate sink in compiler/state proofs. |
| [[tactic-auto-param-discharge]] | Language | 4 | 4 | M | Tactic-backed parameter defaults (`lt: i < n := omega`) remove routine bound/membership plumbing from dependent APIs. |
| [[grind-premise-tactic]] | Tactic | 4 | 4 | S–M | `grind_by` lets `grind` discharge lemma premises instead of stalling on side conditions. |
| [[theorem-witness-unfolding]] | Language | 3 | 4 | M–L | Use-site `unfolding`/`reveal` removes the forced `theorem` (opaque forever) vs `fn` (leaks everywhere) dilemma. |

---

## Tier 3 — High-value polish & quick wins

| Issue | Kind | Freq | Payoff | Effort | Why it's worth picking up |
|---|---|---:|---:|:-:|---|
| [[derive-record-injectivity-congruence]] | Language | 4 | 3 | S | Completes `derive.hthr` alongside `generate congruences` and `generate decidable_eq`. |
| [[derive-decide-instances]] | Language | 3 | 3 | S | Auto-derives `Decide` for predicates built from decidable parts (feeds `if P` and `bool-from-decidable-prop`). |
| [[record-composition-and-partial-patterns]] | Syntax | 4 | 3 | M | `VEnt { mode := Writing, .. }` punning/wildcard patterns + `extends` for layered invariants. |
| [[list-literal-left-of-append]] | Syntax | 4 | 2 | S | Removes the `[x] ++ ys` carrier-missing papercut. |
| [[all-numeral-relations-default-to-nat]] | Syntax | 3 | 2 | S | Stops `0 < 1` from silently elaborating at `Nat` when `Rat`/`CReal` is expected. |
| [[nested-exists-match-cost]] | Perf | 3 | 3 | M | Fixes superlinear elaboration/kernel cost when matching nested `Exists` results. |

---

## Dependency chain (natural build order)

1. **Quick wins that pay back immediately:** [[omega-listed-facts-only]], [[rewrite-conveniences]], [[bool-prop-reflection-kit]], [[list-literal-left-of-append]], [[all-numeral-relations-default-to-nat]].
2. **Inversion & framing leap:** [[invert-monadic-bool-pipelines]] (leverages [[bool-prop-reflection-kit]] + [[cases-on-hypothesis-tactic]]), followed by [[record-invariant-frame-tactic]].
3. **Unified SMT-lite core:** [[grind-premise-tactic]] → [[grind-splits-and-theories]] → [[list-index-array-theory]] (and [[tactic-auto-param-discharge]] once [[omega-listed-facts-only]] makes bounded discharge cheap).

## Updating this sheet

When a tracked issue closes, drop its row (or move a one-line note to a brief
archived log if a follow-on replaced it). Keep the table under ~20 rows—if
something new belongs here, it should be a genuine recurring multiplier.
