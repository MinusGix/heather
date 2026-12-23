# Leaving out proofs that are in scope

Status: proposed 2026-12-23, nothing is built. The rules were tried in a throwaway
prototype, and the numbers below come from it. Issue:
[proofs-from-the-context](../../issues/proofs-from-the-context.md).

Most hypotheses that a proof passes along could be found by looking. This says when
they can be left out, what is found, and what happens when several fit.

## What it looks like

Each of these is a real line of the library, and each checked in the prototype.

| Now | With this |
|---|---|
| `K.half_pos(hx)` | `K.half_pos` |
| `K.half_pos(K.half_pos(h))` | `K.half_pos(K.half_pos)` |
| `K.half_pos(K.sub_pos(gap))` | `K.half_pos(K.sub_pos)` |
| `K.mul_pos(he, K.inv_pos(pos))` | `K.mul_pos(_, K.inv_pos)` |
| `have pos: 0 < c + 1 := K.add_one_pos(hc);` | `have pos: 0 < c + 1 := K.add_one_pos;` |
| `add(hf, neg(hg))`, about derivatives | `add(_, neg(_))` or `add(hf, neg)` |
| `let ⟨v, pv, hv⟩ := K.small_factor(hm, hu);` | `let ⟨v, pv, hv⟩ := K.small_factor(_, _);` |

And one that stays as it is, because `0 < K.inv(c + 1, …)` is not in scope. It takes
a lemma, `inv_pos`, and somebody has to name it:

```
have pv: 0 < v := K.mul_pos;      // refused: nothing in scope proves 0 < K.inv(c + 1, …)
```

## The rules

**1. What can be left out.** `_` leaves out one argument, as today. Where a proof is
expected, the name of a theorem or a law also stands for a call of it: all arguments
that aren't written are left out, so `K.mul_pos(hx)` leaves out the second. This is for
theorems and laws only. `len` never means `len(_)`.

A name is first tried as it is, since `K.lt_trans` can also be what a `∀` asks for.
That matters for names such as `Deriv(d, f, p)`, which stand for a `∀`.

**2. The goal comes first.** Matching with the goal fills what it can, as today. Only
proofs that are still missing after that are searched for. Data never is: an `x: K` is
found because a statement mentions it, and not because there is a `K` in scope.

**3. Where it looks.** Hypotheses, and names from `have` and `let`, the nearest first.
What a name stands for doesn't matter once the missing statement is fully known.
Before that, only facts about the same relation are tried. If a later proof doesn't
work out, the search goes back and tries the next hypothesis. In

```
theorem t({ x, y, z, w: K }, a: x < w, h: x < y, g: y < z, b: x < z): x < z { K.lt_trans }
```

nothing says what stands in the middle. `a` starts at `x` too, but nothing goes on
from `w`, so it ends with `h` and `g`.

It doesn't use lemmas, run tactics or compute. So what was found is always one name,
and one can say which.

**4. If several fit.** Once the statement is settled, any proof of it will do, and the
nearest is taken. But a choice can also show in what comes after:

```
theorem t({ m, u: K }, hm: 0 <= m, hu: 0 < u, hw: 0 < m): … {
    let ⟨v, pv, hv⟩ := K.small_factor(_, _);      // hv: m * v <= u, or m * v <= m ?
```

Then there must be only one. Here it is an error that names `hu` and `hw`. Taking the
nearest would mean that a new hypothesis changes what the rest of the proof is about.

The same holds in a function. In `K.inv(x, _)` the proof that `x` is apart from zero is
part of the value, so two different proofs of it in scope are an error too.

**5. When it looks.** At the end of the proof, or earlier where a tactic needs the
finished statement. At that earlier point rule 4 applies to everything that the goal
hasn't settled.

## When a theorem says how

Some arguments are never a hypothesis, but one tactic always proves them. The theorem
can say so, with the spelling that defaults already have:

```
theorem mod_lt(n, d: Nat, pos: 0 < d := by omega): mod(n, d) < d
```

If a call leaves `pos` out, it is searched for as above, and then `by omega` runs **at
the call**, with the caller's hypotheses. A caller can still write a proof. Today this
parses, and `by omega` runs once at the declaration, where it fails. A default that
isn't a tactic, such as `b: Nat := 7`, stays as it is.

This is what `x⁻¹` and `a / b` need, `h: Apart(x) := by apart`. What such a tactic
knows, for example that a product of positive numbers is positive, is added to the
tactic, as `register omega name;` does. That is its own design, for
[the notation](../../issues/k1-math-notation.md).

There is no new kind of parameter. `{ h: 0 < x }` would say "never written" where a
plain `h` can be left out anyway.

## When nothing is found

The message says which argument of which theorem is missing, and what came close:

```
error: `K.mul_pos` needs `hy: 0 < y`, and nothing in scope proves it
    theorem t({ x, y: K }, hx: 0 < x, hy: 0 <= y): 0 < x * y { K.mul_pos }
                                                               ^^^^^^^^^
  about `y` in scope: hy: 0 <= y
```

Someone who forgets an argument sees this too, in place of today's `type mismatch`.

## What was measured

The prototype is under 200 lines in the elaborator. It looks where a hole that nothing
filled is reported as an error today.

- **How much it finds.** `lib/std` passes about 1,900 hypotheses to theorems by name,
  counting only the forms that a script can recognize. I replaced 420 of them with `_`,
  one at a time. 40 are found by matching already, and the search finds 357 more. That
  makes 397 of 420.
- **What it doesn't find.** 23, of which 18 stand in the arguments of a tactic, as
  in `by linarith(K.mul_le(h, hz))`. No goal says there what is meant, so those stay.
- **How far it looks.** One hypothesis in the middle case, and 15 at most.
- **What it costs others.** Nothing: all 409 files of `lib/std` give the same output
  byte for byte, and take the same number of instructions within 1%. Code that checks
  today has no such holes.

Not tried: tactics that run at the call, the error message, and any whole file written
in the new way. The cost there is unknown.

## What the previous toolchain had

| Then | Now |
|---|---|
| `h: P := infer` looked in scope, then computed, then searched all `evidence theorem`s | Looking in scope needs no mark. The rest is a tactic that the theorem names |
| `h: P := omega` | `h: P := by omega` |
| 167 `evidence theorem`s, a search over lemmas behind every `infer` | Not brought back in this form. Which lemma was used was hard to see, and rules had to be shaped so that the search ends |

## Style

Leave a proof out when the statement says all there is to say, as in `K.half_pos`. Write
it when it carries the argument, as in `K.lt_trans(below, small)`, where the reader wants
to know what is in the middle. The formatter doesn't decide this.

## Order of work

1. Rules 1 to 5 and the messages. This helps every proof there is.
2. Tactics as defaults, run at the call.
3. Rewrite one file, `lib/std/analysis/calculus/derivative.hthr`, and read it.
   Only then decide about the others.
4. The tactic for signs and apartness, with `x⁻¹` and `/`.

## Open

- **A name alone, or a mark.** `K.half_pos` says nothing about having left something
  out. `K.half_pos(..)` would, at the price of new syntax. I would take the plain name:
  the statement is right there, and the message covers mistakes.
- **Parts of `∧`.** From `h: 0 < x ∧ x < 1`, `K.half_pos` doesn't find `h.left`.
  `linarith` does look inside. I would leave it out at first, since
  `have ⟨pos, small⟩ := h;` puts both in scope.
