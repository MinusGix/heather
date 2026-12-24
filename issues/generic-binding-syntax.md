---
title: Syntax with variables as a library
status: open
labels: [stdlib,mathematics,metatheory,design,syntax]
area: mathematics
milestone: [math-binding-syntax]
created: 2026-11-10
updated: 2026-12-24
---

Every language defined in Heather has variables. Each defines its own
"rename", "shift" and "substitute", and proves the same dozen laws about them.
That is where mistakes hide.

Today this is done at least three times: `lib/c0` (`k0_lift`, `k0_subst_at`,
`k0_traverse`, with laws in `k0_substitution.hthr` and `k0_weaken.hthr`), `lib/k1`
(the kernel written in Heather), and `lib/native` (places in a scope,
`scope.hthr` and `move.hthr`). The old model of the kernel in `lib/kernel_model`
was a fourth and is gone.

Minus: "I'd be good with generic binding syntax though I'm unsure if there's
any problems." So the first step is a note that looks for the problems.

## The idea

A signature says, as data, which constructors a language has and how many
variables each argument binds. From it come the terms, renaming and
substitution, and their laws, once. Models to look at: the universe of
syntaxes by Allais and others, and the calculus behind Autosubst.

## Questions that could sink it

1. Does a generic term cost much more to evaluate than one written by hand? A
   program that is checked by running it can't pay that.
2. Can an existing language become a case of it without stating its theorems
   again? Try `K0Expr` in `lib/c0`, which already has one traversal
   (`k0_traverse`) for lifting and substitution.
3. Terms whose type records the scope: does matching on them stay usable? See
   [[uip-from-decidable-equality]].
4. Languages with two kinds of variables, for example terms and universe
   levels.

## Done when

A design note answers these with small files that check, and either names the
first client or says why each language keeps its own.

[[datatype-container-algebras]] is the same idea without variables.

The text before the move to K1: `git show legacy-final-2026-12:issues/generic-binding-syntax.md`.
