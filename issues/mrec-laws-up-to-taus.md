---
title: "Laws of recursive interaction trees up to silent steps: rec_cong, mrec_iter and rewriting along ≈"
status: open
labels: [coinduction, itree, stdlib, lost-in-cutover]
area: interaction-trees
created: 2026-12-24
updated: 2026-12-24
---

Laws about `CoTree::mrec` and `Eutt` that the old library proved and `lib/std/codata/coitree` doesn't have:

| Missing | What it says |
| --- | --- |
| `Eutt::mrec_cong` | Two bodies that agree up to silent steps give runs that agree, when the pending trees agree. |
| `Eutt::rec_cong` | The same for `CoTree::rec` at one call. |
| `Eutt::mrec_respects` | Rewriting along `≈` under `CoTree::mrec`. |
| `Bisim::mrec_iter` | A loop whose body makes calls, run by `mrec`, is a loop of the runs. |
| `Eutt::bind_up` | Agreement up to a prefix under `bind`, for coinductive proofs. |
| `Eutt::bind_respects_k`, `bind_respects_t`, `map_respects`, `iter_respects`, `tau_respects`, `vis_respects` | Rewriting along `≈` under each operation. |

Today `rec.hthr` has `Bisim::mrec_cong` for one body, `Bisim::mrec_bind`, `Bisim::mrec_map` and `Eutt::mrec_bind`, and `eutt.hthr` has the congruences `bind_cong`, `tau_cong`, `vis_cong` and `iter_cong`. So one can't replace a recursive body by a simpler one that differs in silent steps, and one can't take a loop out of a recursion.

The statements carry over, the proofs don't. `Eutt` was a coinductive relation, and now it is agreement of traces in both directions. `Bisim::mrec_cong` here is proved through call stacks (`StackSync`), and the version for `Eutt` probably needs the same with counts of silent steps. The `_respects` theorems were lemmas for the old `rewrite`, which could go under `bind` and into a loop's body along `≈`.

`Bisim::mrec_iter` was used by the proof that native calls run as their meaning says.

Three old files used `rec_cong`, `mrec_cong` or `mrec_iter`.

Old proofs: `git show legacy-final-2026-12:lib/std/itree/coitree_rec.hthr`, from `Eutt::mrec_cong` on, and `coitree_eutt.hthr` beside it.

## Done when

The first four are theorems in `lib/std/codata/coitree`, and the last two rows are theorems that rewriting uses, or a note says which tactic replaces them.
