---
title: After an edit, check only what it changes in the file
status: open
labels: [tooling, performance, caching, elaboration, design, lost-in-cutover]
area: infrastructure
created: 2026-09-17
updated: 2026-12-24
milestone: [none]
---

A changed file is checked again from its first line. If it has thirty theorems and you edit the last, the other twenty-nine
are elaborated and checked again, and if one of them is slow you wait for it each time:

```heather
theorem slow_one(…): … { … }        // unchanged, checked again
theorem mine(n: Nat): n + 0 = n { Refl() }        // the one you edit
```

The old checker took the unchanged declarations from the last run. With its resident process
(`heather daemon`) the second edit of a proof in a module of the induction solver took 6 to 8 ms, and a wrong proof was refused in 4 ms.
Both are gone.

## Wanted

- A segment keeps, for each declaration, the hash of its text and of what it used. After an edit the unchanged ones before the
  edit are taken as they are. After it, those that can't depend on the edit are too.
- An edit of a proof changes nothing for later declarations, except where a tactic looks at whether something is proved
  (`grind`, own tactics), as in `crates/k1-modules/src/together.rs`.
- Results are the same as without a cache, also the error messages.

An editor needs the same with states in memory
(`docs/infrastructure/editor-design.md` on the branch `claude/editor`, [[lsp-from-the-meta-layer]]). One
way of deciding what is unchanged should serve both.
Checking one named declaration is [[check-one-declaration]].

Learned before:
- The key of a declaration has to include what encloses it: the header of its section, its
  namespace, open names. Without the header, a member kept the signature from before an edit of the header, and a correct file
  was refused until its text changed.
- A generator's output depends on the siblings it reads, not only on its own text.
- An attempt that starts, finds something missing and starts again costs more than the replay. Load what the last run
  used first ([[declarations-restart-for-imports]]).
- What was slow at the end was not checking but reading, hashing and moving thousands of records.

Designs of the old one: `docs/infrastructure/declaration-slice-replay-design.md` and
`git show legacy-final-2026-12:crates/cli/src/daemon.rs`.

## Done when

Editing the last proof of `lib/std/num/nat.hthr` costs about that proof.

The text before the move to K1: `git show legacy-final-2026-12:issues/declaration-slice-replay.md`.

## From merged issues

- [[slice-replay-ignores-section-header]]: Test for it: change section<A: PartialOrderRel(≈, <=)> to one with an explicit binder (le as <=: A → A → Type), and leave a member's own lines as they are. The member has to get the new signature.
- [[demand-replay-retries]]: Measured on two proof edits of the induction solver: 1,463 attempts were started and dropped, four fifths of the run. Remembering which declaration supplied a missing one brought that down to 43, and reusing the order of the last successful run to none.
- [[resident-accepted-semantic-worlds]]: A resident process, an editor or a test run should load unchanged imports once and give each question its own copy of the state. Its memory needs a bound, and the key has to include everything that the modules rest on.
