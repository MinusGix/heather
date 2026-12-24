---
title: Give language, kernel and infrastructure directions and milestones of their own
status: open
labels: [meta, roadmap, decision, ask-minus]
area: infrastructure
created: 2026-11-02
updated: 2026-12-24
---

**A decision for Minus.** The areas `kernel` and `infrastructure` have no milestones, and `language` has two. So most of their
issues belong to no goal, and nothing says when the area is in good shape. [The agent policy](../docs/agent-policy.md) asks for
foundations before they are missing, and a milestone is how the tracker shows that one is wanted.

## Proposal

| Area | Milestone | Done when |
| --- | --- | --- |
| `language` | the two that exist, and `lang-messages` | Every bad declaration of a file is reported, and the message names the missing case, the unknown name or the open goal ([[check-reports-every-error]]) |
| `kernel` | `kern-review` | Both kernels are read line by line, and the places where they differ from the rules in `docs/kernel/k1-spec.md` are fixed or written down |
| `kernel` | `kern-cost` | For each construct in `crates/k1-bench`, twice the size costs about twice the time |
| `infrastructure` | `infra-loop` | After a change to one proof, the answer comes in about a second, and an editor shows it |

I recommend starting with `lang-messages` and `infra-loop`: everyone who writes Heather feels both on every change, people and
models alike.

## Work after the decision

- Put the milestones in [the roadmap](../docs/roadmap.md), with a line in its log.
- Give them the open issues that they need. An issue that serves none gets `milestone: [none]`, or stays as it is.

The first version: `git show legacy-final-2026-12:issues/enabling-area-directions.md`.
