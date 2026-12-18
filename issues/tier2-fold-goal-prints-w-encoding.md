---
title: A goal that folds over a tier-2 inductive prints as its W encoding, and its refl failure shows neither side
status: open
labels: [diagnostics,display,inductives]
area: language
created: 2026-12-18
updated: 2026-12-18
---

A statement made by a recursive function over a tier-2 inductive (a tree
with a function-typed field, lowered on `W`) is where proofs about request
trees live: a weakest precondition over a free monad, a simulation over an
`ITree`. When such a proof is wrong, the report does not say what was left
to prove.

Seen 2026-12-18 while checking that the central type of Rattle's x86 model
(`docs/surveys/rattle-x86-model-survey.md` §10.2) can be written as it
stands.

```
import logic;
import nat;

inductive Req { Load(addr: Nat), Flag(name: Nat) }
fn Ans(q: Req) → Type { match q { Load(_) => Nat, Flag(_) => Bool } }
inductive Prog<A> { Done(a: A), Exit(code: Nat), Ask(q: Req, k: Ans(q) → Prog<A>) }

fn Prog::bind<A, B>(self p: Prog<A>, f: A → Prog<B>) → Prog<B> {
    match p { Done(a) => f(a), Exit(x) => Exit(x), Ask(q, k) => Ask(q, λ a => k(a).bind(f)) }
}

fn Prog::wp<A>(p: Prog<A>, admits: (q: Req) → Ans(q) → Type, post: A → Type) → Type {
    match p {
        Done(a) => post(a),
        Exit(_) => False,
        Ask(q, k) => (a: Ans(q)) → admits(q, a) → Prog::wp(k(a), admits, post),
    }
}

fn load(addr: Nat) → Prog<Nat> { Ask(Load(addr), λ x => Done(x)) }
fn flag(name: Nat) → Prog<Bool> { Ask(Flag(name), λ b => Done(b)) }
fn sample(addr: Nat) → Prog<Nat ∧ Bool> { load(addr).bind(λ x => flag(7).bind(λ b => Done(And(x + 1, b)))) }
fn Mem41(q: Req, a: Ans(q)) → Type { match q { Load(_) => a = 41, Flag(_) => True } }

// True with 42, where `{ rewrite hx; }` closes it. With 43:
theorem sample_wp(addr: Nat): Prog::wp(sample(addr), Mem41, λ r => r.left = 43) {
    λ x hx b hb => { rewrite hx; }
}
```

What is printed:

```
error[elab/unsolved-goals]: unsolved goals in `sample_wp`:

  ?g1 : app@(elimW[0,0,1]((Σ[0,0](sEq[0](Nat; 2778701614; 2778701614)). Σ[0,0](El[0](app@(app@(u@33^{·};…
      addr : Nat
      x : Nat
      hx : x = 41
      b : Bool
      hb : True
```

With `{ rewrite hx; refl }` or a bare `refl` as the body, the report is
`error[conv/mismatch]: … `refl` needs both sides to be definitionally
equal, and these are not`, with neither side shown.

Wanted: the goal as `41 + 1 = 43` (the fold has no more tree to consume,
so it evaluates to its leaf), or failing that as `Prog::wp(…)` in surface
spelling; and the two sides of the failed `refl`.

Not determined: whether the goal the elaborator holds is the unevaluated
fold and only the printer lacks a spelling for it, or `rewrite` leaves a
form the display cannot fold back. The context lines print well.

## What it assumes from elsewhere

- **[[elaborator-glued-evaluation]]** owns folded forms kept beside values
  for the display. Assumed here: nothing; this is a case for it.
- **[[tier2-constructor-value-cost]]** owns the price of the same encoding
  at constructor values.
