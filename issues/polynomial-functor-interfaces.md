---
title: Polynomial functors as the vocabulary for interfaces, events and wiring
status: open
labels: [semantics,effects,design,research]
area: interaction-trees
created: 2026-09-24
updated: 2026-12-24
milestone: [none]
---

Investigate **polynomial functors** as the shared vocabulary for program
interfaces: event signatures, syscall boundaries, and how components are
wired together.

## Why

- An interaction tree's events are a container already: `Events` in
  `lib/std/codata/itree/core.hthr` has a type of commands `Cmd` and a type of
  answers `Resp` for each (`docs/itrees/interaction-trees-fit.md` §2). Polynomial functors are the algebra of containers:
  composition, parallel product ⊗, and **dependent lenses** (morphisms of
  interfaces, forward on commands and backward on responses). Those are the
  subevent inclusion `E -< F`, handler composition, and plausibly a syscall
  or calling-convention boundary.
- Aberlé (2026) builds exactly the verification side: polynomial functors as
  interfaces, free-monad Kleisli maps as implementations, dependent
  polynomials as pre/postconditions, composed by wiring diagrams, with Mealy
  machines as coalgebraic operational semantics, all in dependent type
  theory.

## Reading

- Niu, Spivak, *Polynomial Functors: A Mathematical Theory of Interaction*
  (monograph) — `docs/papers/2312.00990.pdf`.
- Aberlé, *Compositional Program Verification with Polynomial Functors in
  Dependent Type Theory* (2026) — `docs/papers/2604.01303.pdf`.

## Acceptance (an investigation)

A note answering: (1) which constructions are writable over today's
`Sort`, structs and functions at one level (a lens should be); (2) whether
[[linux-syscall-trace-model]]'s events and [[named-abi-contracts]]'
conventions are naturally polynomials and lenses, and also the classes `Read` and
`Write` of `docs/language/outside-world-design.md`; (3) whether Aberlé's
dependent-polynomial specifications could state the
pre- and postconditions of compiled code more compositionally than the relations
in `lib/native`.

The text before the move to K1: `git show legacy-final-2026-12:issues/polynomial-functor-interfaces.md`.
