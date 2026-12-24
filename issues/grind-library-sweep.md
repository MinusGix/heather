---
title: Sweep the library's hand trans/cong chains with grind, and record what blocks it
status: closed
labels: [tactics]
area: tactics
milestone: [tac-general]
created: 2026-11-02
updated: 2026-12-24
---

Try grind_report on the library's hand equational chains; record per proof whether it closes, what blocks it (premises, constructors, case splits, arithmetic, cost), and replace the proofs it closes cleanly. Feeds [[grind-lemma-premises]], [[grind-constructor-facts]], [[grind-splits-and-theories]] ([[grind-port]]).

## Log

- 2026-11-02: First pass done (docs/tactics/grind-design.md §10): eight proofs sampled across memory, int, float, native, parser and bitvec. Blockers in order: premises ([[grind-lemma-premises]]), definitional equalities ([[grind-definitional-equalities]]), conjunction locals ([[grind-read-conjunctions]]) and constructor facts ([[grind-constructor-facts]]), case splits ([[grind-splits-and-theories]]). Fixed in grind: a round outgrew the host's per-evaluation fuel (each lemma's matching now its own evaluation), and the report's class listing was cubic. No proof was replaced: what closes today needs its instances written out. Rerun the sweep after premises land.
- 2026-11-02: Premises landed ([[grind-lemma-premises]], docs/tactics/grind-design.md §11.4). The two proofs the first pass found blocked on premises now close. `commit_chain`'s three branches are replaced, each a `grind_using` of the three `commit_*` lemmas with the one derived order fact as a hint (parser_diagnostics.hthr imports grind). `Memory::set_set_comm`'s three non-absurd branches close as `by grind_using(["Memory::get_set_hit", "Memory::get_set_other"], [])` (probe `set_set_hit_other`; premises are the branch locals, up to `Defeq` over another memory with the same space) but are not replaced: importing grind into the byte memory model would put the tactic library into every native module's and test's closure for one theorem. The rest of the sample stays blocked as before (definitional equalities, conjunctions, constructor facts, case splits).
- 2026-11-02: Definitional equalities landed ([[grind-definitional-equalities]], docs/tactics/grind-design.md §13). `Int::neg_add`'s `Succ` step closes by `grind_using` with the four lemmas its `calc` cites (probe `neg_add_succ`), from near matches resolved by `Defeq` and both sides of a lemma as patterns. Not replaced: `int.hthr` sits below most of the library, and importing grind there would put the tactic library in every client's closure. Still blocked: constructor facts and case splits.
- 2026-11-08: 2026-11-08: Second look from the tactics survey, on one native chain (rt_loop's Fun::post_left). The read-over-write core closes by name. The whole step fails for two reasons. First, the steps the hand chain gets from conversion: the goal head's δ unfolding, and word_value(s0)(64) ≡ s0 ([[grind-unfold-defined-heads]]). Second, matching three lemmas over the region terms runs out of fuel ([[grind-matching-fuel-on-native-terms]]). With every instance and both unfoldings written as locals, it closes. A directed simplifier ([[simp-tactic]]) is the other route for these chains.
- 2026-12-12: The SwissTable validity [study](../docs/tactics/algorithm-proofs.md#elementary-proof-operations) tested arithmetic and construction after splitting the Boolean that determines the tag. The small Nat reproduction in [[grind-inside-cases-scope]] isolates a blocker when composing `cases_on` with `grind()`.
- 2026-12-12: The insertion and removal trials exposed a resource limit on larger groups of inferred premises. See [[consumer-proof-resources]] for the variants and the successful proof shapes.
- 2026-12-24: Closed: this can't come up any more. The sweep was for the old library and tactic; ground is used about 2,000 times in today's lib. docs/tactics/ground-design.md; lib/std
