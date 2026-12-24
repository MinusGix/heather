---
title: A failed proof shows where the search stopped
status: open
labels: [tooling,design,meta,diagnostics]
area: tactics
milestone: [tac-general]
created: 2026-08-05
updated: 2026-12-24
---

When a proof fails, the message should show where the search stopped, so that the next step is clear. Agents write most of the
Heather there is, and Heather is in no training data: the message is what they learn from. Today (2026-12-24), for false or unprovable claims about lists:

| Message | What is missing |
|---|---|
| ``ground: can't prove `append(?23, Nil) == ?23` `` for `append(xs, ys) = append(ys, xs)` | names of the user instead of `?23`, which case this is (`xs` has five entries, `ys` is empty), and that the case is true but wasn't found |
| `tactic kernel: Expected("constant pattern binding every parameter")` from `grind` | which fact it couldn't use and why |
| `tactic needs a fully resolved goal and rules` from `simp(append_nil)` | which rule, and that its type has to be written |
| `live tactic: Mismatch` from a tactic in Heather | everything ([[host-elaboration-interface]]) |
| `omega: unsupported goal or hypothesis (expected linear Nat arithmetic)` for a goal about lists | the part that isn't arithmetic, and a tactic that fits |

`by decide` says "false or unsupported goal" without telling which: [[decide-uses-decide-instances]].

## What a failure says

1. The goal in the user's names, and the case, if there are several: "in the case `ys = []`".
2. What was used and what was in scope but couldn't be used, with the reason.
3. The nearest thing that would close it: the missing premise, the equation, the theorem that needs one more fact.
4. An example, if the claim is false ([[heather-disprove]]).

It shows candidates that it didn't choose and never says "false" for "not found". Nothing a message proposes is trusted: the kernel checks what is written.

Errors as data are [[json-diagnostics]], finding theorems is [[lemma-search]], and an introduction for agents is [[agent-skills-pack]].
The messages of the checker in general are in [[messages-that-dont-say-what-is-wrong]].

The text before the move to K1: `git show legacy-final-2026-12:issues/ai-facing-tooling.md`.
