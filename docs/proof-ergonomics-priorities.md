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
| [[invert-monadic-bool-pipelines]] | Tactic | 5 | 5 | M | One `invert hv;` replaces 30–40% of checker/compiler soundness proofs (`and_then`, `Bool::then`, `&&`, `all_bit`). |
| [[reflects-tactic-registration]] | Tactic | 4 | 4 | M | The `Reflects` kit and `generate decidable_eq` exist; no tactic uses them yet. Registering them is what lets `invert`/`simp_only` cross `Bool`↔`Prop` unasked. |

---

## Tier 2 — Force multipliers ("one fell swoop" tactics & architecture)

| Issue | Kind | Freq | Payoff | Effort | Why it matters |
|---|---|---:|---:|:-:|---|
| [[grind-splits-and-theories]] | Tactic | 5 | 5 | L | Nelson-Oppen `grind` + `omega`/`ring` + case splits eliminates the human glue between silos. |
| [[record-update-closes-moved-fields]] | Tactic | 3 | 3 | M | `with` now frames unchanged invariant fields; what's left is closing the *moved* ones from bridges (`.. := t` / `frame`). |
| [[list-index-array-theory]] | Tactic | 4 | 5 | M | Select-store/append/map/filter/len + `omega` theory kills the #1 recurring boilerplate sink in compiler/state proofs. |
| [[theorem-witness-unfolding]] | Language | 3 | 4 | M–L | Use-site `unfolding`/`reveal` removes the forced `theorem` (opaque forever) vs `fn` (leaks everywhere) dilemma. |

---

## Tier 3 — High-value polish & quick wins

| Issue | Kind | Freq | Payoff | Effort | Why it's worth picking up |
|---|---|---:|---:|:-:|---|
| [[derive-record-injectivity-congruence]] | Language | 4 | 3 | S | Completes `derive.hthr` alongside `generate congruences` and `generate decidable_eq`. |
| [[derive-decide-instances]] | Language | 3 | 3 | S | Auto-derives `Decide` for predicates built from decidable parts (feeds `if P` and `bool-from-decidable-prop`). |
| [[record-composition-and-partial-patterns]] | Syntax | 4 | 3 | M | `VEnt { mode := Writing, .. }` punning/wildcard patterns + `extends` for layered invariants. |
| [[nested-exists-match-cost]] | Perf | 3 | 3 | M | Fixes superlinear elaboration/kernel cost when matching nested `Exists` results. |

---

## Dependency chain (natural build order)

1. **Inversion & framing leap:** [[reflects-tactic-registration]] → [[invert-monadic-bool-pipelines]] (leverages [[cases-on-hypothesis-tactic]]), followed by [[record-update-closes-moved-fields]].
2. **Unified SMT-lite core:** [[grind-splits-and-theories]] (premises now take a caller's tactic, `grind_by`) → [[list-index-array-theory]].
3. **Polish as it comes up:** Tier 3, plus [[decidable-eq-parameterized-and-text-fields]] when a parameterised type wants `generate decidable_eq`.

## Landed

- 2026-12-01: [[omega-listed-facts-only]] (`omega_only(h…)`), [[elaborated-let-sharing-lost]] (`subst::reshare`; evaluation per occurrence is [[let-sharing-workarounds-remeasure]]), [[rewrite-conveniences]] (block `rewrite h₁, …;`, auto-`refl`), [[bool-prop-reflection-kit]] (`Reflects` kit, `generate decidable_eq`, `AsSource` members), [[list-literal-left-of-append]] (operand diagnostics; the all-literal refusal kept as the negative control), [[all-numeral-relations-default-to-nat]] (`numeral-default-carrier` warning, calc numeral endpoints wait for a carrier).

- 2026-12-01: [[tactic-auto-param-discharge]] was already implemented (`lt: i < n := omega`, named-arguments §9); its failure now reads in the caller's names.
- 2026-12-01: [[grind-premise-tactic]] (`grind_by(names, hints, t)`, the `Closed` hole test, `complete(t)`).

- 2026-12-01: [[record-invariant-frame-tactic]]: framing needed no tactic — `st with { changed… }` at the next instance of an indexed invariant keeps the rest, and a kept field that no longer fits is named.

## Updating this sheet

When a tracked issue closes, drop its row (or move a one-line note to a brief
archived log if a follow-on replaced it). Keep the table under ~20 rows—if
something new belongs here, it should be a genuine recurring multiplier.
