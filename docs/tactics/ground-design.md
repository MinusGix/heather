# `ground`: goals without quantifiers

`by ground(…)` proves what follows from the facts at hand by evaluation, rewriting,
case splits and linear arithmetic. It was made for the proofs translated from Rattle
([the x86 port](../native/rattle-x86-port.md)), where most steps are of this kind.

```
import std::tactic::ground;

theorem pick(f: Nat → Nat, b: Bool, h: f(0) == 3): (if b { f(0) } else { 3 }) == 3 { by ground() }
```

If it fails, it shows what is left in the first case that it can't prove:

```
ground: can't prove `m + 2 <= n`
  m < n
```

`lib/std/tactic/ground/tests.hthr` has a theorem for each thing that it does.

## Arguments

| Argument | Meaning |
| --- | --- |
| `f(x)`, `h` | A fact. Hypotheses and `let`s in scope are used without being listed. |
| `h` with variables, `(x: A) → p(x) == q(x)` | A rule. It rewrites wherever its left side fits. Only listed ones are used. |
| `-h` | Use the equation from right to left. |
| `f` | A function to unfold. Others stay closed, unless they only tell a few cases apart. |
| `then = p` | Rewrite the goal first, then take `p` as its proof. |
| `at = p` | Rewrite what `p` proves, and give that. |

`ground` doesn't guess which functions matter. "can't prove" about a call that you know
the value of usually means that its name isn't listed.

## How it works

1. **Close the terms.** Local variables become constants that nothing solves. A term
   then means the same in every branch, so equal terms have equal IDs and what was
   computed for one is kept.
2. **Evaluate** (`evaluate.rs`). A call stays as written until its function is listed or
   can take a step on its argument. Every step is a conversion, so it needs no proof.
3. **Learn** (`learn.rs`). Each fact is evaluated, rewritten and taken apart. An
   equation between constructors gives one for each field, or a contradiction. `(a && b)
   == true` gives both halves. A test `beq(a, b) == true` gives `a == b` if its type
   has a `LawfulEq`. An implication is used once its condition is known. The condition can be made of `∧`, `∨`
   and `¬`: `¬(p ∧ q)` is known if `¬p` or `¬q` is.
4. **Rewrite** (`rules.rs`). Equations replace their left side everywhere. Listed rules
   are matched up to evaluation.
5. **Arithmetic** (`numbers.rs`). Claims about numbers go to `omega`, the ones closest
   to the goal first. A few small numbers are tried before, since most claims that don't
   follow fail for one of those. If the claims don't suffice, `model.rs` looks for numbers that show it,
   and tries those again in the next branch.
6. **Split.** What remains waits for a value: the `b` in `if b { … }`. `ground` picks
   the one closest to the goal, with the fewest cases, that most depends on, and
   proves each case. What one branch showed is kept with the assumptions that it used
   (`lemmas.rs`), so the others don't have to find it again.

Before all that, it looks at the claims as they are written (`unopened`). If the goal is among them, or
`omega` can prove it from those about numbers with every call as an unknown, nothing has to be opened. So
`f(x) < 5` and `5 <= f(x)` contradict each other without a look at `f`.

Then it looks whether the listed facts contradict each other, without the context. That can be large and have nothing to
do with them. Until then not even its types are opened.

It then tries with the goal and the listed facts only, then with the whole context.
Many contexts hold a lot that has nothing to do with the goal. For a goal without
variables, such as `0 < 8`, it doesn't even look at the context at first.

**What isn't known yet.** A listed fact can have holes of its own, as in `ground(both(_, h))`. They stand for
anything. A hole from around the call is different: something else will fill it, so a fact about one is an error, and
the call is tried again later.

**Where an equation can't be used.** In `f(p.fst, p.snd)` the second part can be a claim
about the first one. Replacing `p.fst` alone would give a term without a type. So a part
stays in a call while another argument, that isn't replaced with it, mentions it in its
type. `is_fixed` in `ground.rs` decides that.

## What you trust

Only the kernel. `ground` builds an ordinary proof out of `J`, recursors and the
theorems in `lib/std/tactic/ground.hthr`, and the kernel has no rule for it. A bug makes
a proof fail. It can't make a false claim pass.

## Limits

- It does no induction and doesn't guess what a quantified variable should be. Use a
  recursive theorem, and list the call for the smaller value.
- 3000 splits, and as much evaluation as one declaration may use, for each `by ground`.
  A list or a number is taken apart at most three times on the way to one case.
- Products of variables are atoms to it.
- **Large goals:** do the first split yourself with `match`, or prove the step with
  variables in place of the big terms as a small theorem. `ground` looks at every part of
  a goal, also those that don't matter.
- **To choose one branch of a big `if`** with `h: b == true`, a plain term is much
  cheaper: carry the proof of that branch along `h` with the motive
  `|c| (if c { p } else { q }) == r`. The x86 proofs do this with `Path::carry` from
  `lib/x86/Proofs/Laws.hthr`.
