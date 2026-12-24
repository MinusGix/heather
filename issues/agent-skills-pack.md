---
title: Skills for coding agents that write Heather
status: open
labels: [tooling,ai,docs]
area: infrastructure
created: 2026-10-23
updated: 2026-12-24
milestone: [none]
---

Heather is in no model's training data, and agents write most of it. What they need to know is spread over `CLAUDE.md`,
`docs/proof-guide.md`, `docs/proof-patterns.md`, the READMEs of the crates and the issues. Someone who uses
Heather in a project of their own has none of these files. Arend ships such a collection
([survey](../docs/surveys/arend-survey.md), §6).

Example: an agent in a new project is asked to prove that reversing a list twice gives the list back. It should
know, without reading the repository, where `reverse` is, how to print the goal with `?goal`, that
`induction` exists, and what to do when a proof step is refused.

## Wanted

A few files, each with a line that says when to load it. `heather new` can put them into a project.

1. **From a statement to a file that checks**: how to find what the library has, how to state it, how to leave `?goal` holes and
   fill them one by one.
2. **Proving**: the tactics, when each applies, how each fails, what to try next. Take it from the new guide
   ([[proof-guide-rewrite]]), don't write a second one.
3. **Surprises**: where Heather differs from Lean and Rocq, each with a small example.
4. **Reading errors**: which messages point to a mistake elsewhere, and what a slow check means.

Each example in them is checked by a test, like the code in the [first chapter](../book/src/getting-started.md).
Write them after the notation settles. Test them by giving a model a task with and without them
([[proof-benchmark]]). See also [[ai-facing-tooling]].

The text before the move to K1: `git show legacy-final-2026-12:issues/agent-skills-pack.md`.
