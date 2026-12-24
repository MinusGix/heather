---
title: Turn a forward simulation into a backward one, for whole runs
status: open
labels: [relation,semantics]
area: mathematics
milestone: [nc-optimizer]
created: 2026-11-10
updated: 2026-12-23
---

A compiler is usually proved step by step in the easy direction: each step of
the source is matched by steps of the target. What a user wants is the other
direction: everything the compiled program does, the source allows. CompCert
gets the second from the first once and for all, when the target has only one
way to go on and the source accepts any answer of the outside world.

`lib/std/core/relation/labelled.hthr` has the parts: runs with a trace
(`StarT`), `Determinate`, `Receptive`, `TraceStarDiagram`, and the lemmas for
one step (`TraceStarDiagram::backward_silent`, `backward_event`). The theorem
about whole runs is not written.

## What is needed

- The backward relation, as in CompCert's `Smallstep`: a target state is
  matched to the source states from which the forward diagram reaches it,
  with the number of silent steps that remain.
- The result for runs that end (with a predicate for final states) and for
  runs that go on forever (`Forever` in `transition.hthr`).
- Events here are single labels (`Option<E>`), so CompCert's side condition
  `single_events` holds by construction.

## Done when

A theorem turns a `TraceStarDiagram` with a receptive source, a determinate
target and a well-founded order into: every finished or endless trace of the
target from a matched state is a trace of the source. A likely first user is
the step from compiled code to the x86 model (`docs/native/compiler-design.md`,
part D and the calls it lists as "not built").

The text before the move to K1: `git show legacy-final-2026-12:issues/labelled-forward-to-backward.md`.
