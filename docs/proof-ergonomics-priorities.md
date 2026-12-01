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
| [[grind-splits-and-theories]] | Tactic | 5 | 5 | M | Case splits landed (`grind_split`, decision-tree failure). Left: theory exchange — `omega`-proved equalities as graph edges, `omega` reading the graph (lifts the `let` workaround of `arith()`). |

---

## Tier 2 — Force multipliers ("one fell swoop" tactics & architecture)

| Issue | Kind | Freq | Payoff | Effort | Why it matters |
|---|---|---:|---:|:-:|---|
| [[invert-reads-reflection-registry]] | Tactic | 4 | 3 | M | `invert` finds a guard's bridge by the name `f_reflects`; reading the `Reflection` registry `by reflect` uses (plus `Result` chains, guards under binders) makes one registration serve both. |
| [[record-update-closes-moved-fields]] | Tactic | 3 | 3 | M | `with` now frames unchanged invariant fields; what's left is closing the *moved* ones from bridges (`.. := t` / `frame`). |
| [[theorem-witness-unfolding]] | Language | 3 | 4 | M–L | Use-site `unfolding`/`reveal` removes the forced `theorem` (opaque forever) vs `fn` (leaks everywhere) dilemma. |

---

## Tier 3 — High-value polish & quick wins

| Issue | Kind | Freq | Payoff | Effort | Why it's worth picking up |
|---|---|---:|---:|:-:|---|
| [[record-composition-and-partial-patterns]] | Syntax | 4 | 3 | M | `VEnt { mode := Writing, .. }` punning/wildcard patterns + `extends` for layered invariants. |
| [[nested-exists-match-cost]] | Perf | 3 | 3 | M | Fixes superlinear elaboration/kernel cost when matching nested `Exists` results. |
| [[derive-for-core-types]] | Language | 3 | 2 | S–M | `Char`/`String`/`List` keep hand-written injectivity/`Decide` because `derive` imports them; break the cycle and they generate too. |
| [[decidable-eq-parameterized-and-text-fields]] | Language | 3 | 2 | M | `generate decidable_eq` refuses parameterised types (`Option<A>`, `Tree<A>`) and `String`/`Char` fields. |

---

## Dependency chain (natural build order)

1. **Unified SMT-lite core:** [[grind-splits-and-theories]]. Premises take a caller's tactic (`grind_by`), `arith()` is `omega` as that tactic, and `grind_split` splits; what is left is the theory exchange between the graph and `omega`.
2. **Inversion & framing, second round:** [[invert-reads-reflection-registry]], then [[record-update-closes-moved-fields]] (which can use `invert`, `grind_by` and `complete` as its per-field closers).
3. **Polish as it comes up:** Tier 3.

## Landed

- 2026-12-01: [[omega-listed-facts-only]] (`omega_only(h…)`), [[elaborated-let-sharing-lost]] (`subst::reshare`; evaluation per occurrence is [[let-sharing-workarounds-remeasure]]), [[rewrite-conveniences]] (block `rewrite h₁, …;`, auto-`refl`), [[bool-prop-reflection-kit]] (`Reflects` kit, `generate decidable_eq`, `AsSource` members), [[list-literal-left-of-append]] (operand diagnostics; the all-literal refusal kept as the negative control), [[all-numeral-relations-default-to-nat]] (`numeral-default-carrier` warning, calc numeral endpoints wait for a carrier).
- 2026-12-01: [[tactic-auto-param-discharge]] was already implemented (`lt: i < n := omega`, named-arguments §9); its failure now reads in the caller's names.
- 2026-12-01: [[grind-premise-tactic]] (`grind_by(names, hints, t)`, the `Closed` hole test, `complete(t)`).
- 2026-12-01: [[record-invariant-frame-tactic]]: framing needed no tactic — `st with { changed… }` at the next instance of an indexed invariant keeps the rest, and a kept field that no longer fits is named.
- 2026-12-01: [[reflects-tactic-registration]] (`Reflection` registry, `by reflect(h)`), [[invert-monadic-bool-pipelines]] (`invert h;`, adopted on seven `function_ir_replay` soundness proofs), [[derive-record-injectivity-congruence]] (`generate injections`/`disjointness`/`ext`), [[derive-decide-instances]] (`generate decidable(F)`; `Rat::Lt` gained a `Decide`).
- 2026-12-01: [[list-index-array-theory]] (`grind_by(index laws, [], arith())`, `Arith` request; `filter`/`take`/`drop` and `Mem` laws not yet).
- 2026-12-01: [[grind-splits-and-theories]], first part: `grind_split(names, hints)` (split on the blocking `match`, leaf `grind_using` then `arith()`, the decision tree as the failure).

## Updating this sheet

When a tracked issue closes, drop its row (or move a one-line note to a brief
archived log if a follow-on replaced it). Keep the table under ~20 rows—if
something new belongs here, it should be a genuine recurring multiplier.
