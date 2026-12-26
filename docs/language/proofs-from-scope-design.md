# Leaving out proofs that are in scope

Status: built 2026-12-23, in `crates/elab-v2-arena/src/scope.rs`. Issue:
[proofs-from-the-context](../../issues/proofs-from-the-context.md).

Most hypotheses that a proof passes along could be found by looking. This says when
they can be left out, what is found, and what happens when several fit.

## What it looks like

Each of these is a real line of the library.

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

It doesn't use lemmas or compute, and runs no tactic that the theorem doesn't name. So
what was found is always one name, and one can say which.

**4. If several fit.** Once the statement is settled, any proof of it will do, and the
nearest is taken. But a choice can also show in what comes after:

```
theorem t({ m, u: K }, hm: 0 <= m, hu: 0 < u, hw: 0 < m): … {
    let ⟨v, pv, hv⟩ := K.small_factor(_, _);      // hv: m * v <= u, or m * v <= m ?
```

Then there must be only one. If the proof goes on with `linarith`, which needs to know
`hv`, it is an error that names `hu` and `hw`. If it ends with `⟨v, hv⟩`, the goal says
which one is meant, and it checks. Taking the nearest would mean that a new hypothesis
changes what the rest of the proof is about.

In a function the proof is part of the value: `K.inv(x, h)` and `K.inv(x, g)` are two
terms. There the **oldest** proof of a statement is used, so that a hypothesis added later
changes nothing that was found before (decided 2026-12-23). `x⁻¹` finds its proof in the
same way, with a [tactic](division-design.md#which-proof). Two cases are an error, in a
function as well as in a statement:

```
fn between<K: OrderedField>(x: K, { y: K }, h: x < y) → K { y - x }
fn above<K: OrderedField>(x: K, h: ∃ y: K, x < y) → K { … }

between(x, _)    // with h: x < y and g: x < z
error: both `h` and `g` fit `_`, and they say different things, which changes this value. Write the one that you mean

above(x, _)
error: `_` needs a proof of `∃ y: K, x < y`, and that contains an answer, so the value depends on which proof it is. Write it
```

In a proof nobody asks which one it was. A type that holds data, such as `Vec(A, n)`, is
never searched for.

## Propositions vs. data (`prop inductive` and `prop struct`)

Ordinary `inductive` and `struct` declarations represent data (`Fin`, `BitVec(8)`,
`Option`, `List`, `Array(A, n)`), and data is never guessed from scope. Built-in
propositions (`=`, `≡`, `Empty`/`Void`, `Unit`, `∥P∥`, and `∀` into a proposition) are
always propositions; `∃` carries a witness and stays restricted to proof position.

A user-defined relation or proof record declares itself a proposition with the contextual
`prop` modifier before `inductive` or `struct`:

```
prop inductive Le(m: Nat): Nat → Sort {
    Refl: Le(m, m),
    Step(n: Nat, h: Le(m, n)): Le(m, Succ(n)),
}

prop struct Sorted(xs: List<Nat>) {
    ok: ∀ i, j: Nat, i < j → ...,
}
```

- `prop` combines with `priv` (`priv prop inductive`, `priv prop struct`) and is allowed
  on members of a `mutual { … }` block.
- `prop` is contextual: it is only recognized directly before `inductive` or `struct`, so
  existing parameters, fields, functions, and module paths named `prop` keep working.
- `Family::prop` is recorded during elaboration and hydrated across module boundaries via
  `BlockForm::of`, so scope search always treats a `prop`-declared family as a
  proposition (even with multiple constructors or no value arguments).
- **Strict rule (`holds_data_in`):** Every unmarked `inductive` or `struct` is treated as
  data by default and is never guessed from scope. Only built-in propositions (`=`, `≡`,
  `Empty`/`Void`, `Unit`, `∥P∥`, built-in orders, `∀` into a proposition, and `∃` in proof
  position) and declarations marked `prop inductive` / `prop struct` (including `And`, `Or`,
  and `Iff` in `std::core::logic`) are searched in scope.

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
the call**, with the caller's hypotheses. A caller can still write a proof. The caller's
file doesn't have to mention `omega`. A default that isn't a tactic, such as
`b: Nat := 7`, stays as it is.

The tactic is a name alone. `by omega(n)` is refused, since `n` means nothing at the
call. Defaults of struct fields still run once, at the struct.

`x⁻¹` and `x / y` work like this. The class says `h: x < 0 ∨ 0 < x := by positivity`, and
[division](division-design.md) says what that tactic knows.

There is no new kind of parameter. `{ h: 0 < x }` would say "never written" where a
plain `h` can be left out anyway.

## When nothing is found

The message says what is missing, and what in scope is about the same names:

```
error: `K.mul_pos` needs `0 < y`, and nothing in scope proves it
    theorem t({ x, y: K }, hx: 0 < x, hy: 0 <= y): 0 < x * y { K.mul_pos }
                                                               ^^^^^^^^^
in scope:
  hy: 0 <= y
```

With a tactic, it also says why that failed:

```
error: `small` needs `0 < d`. Nothing in scope proves it, nor does `by omega`:
theorem a(n, d: Nat, h: 0 <= d): 0 < n + d { small(n, d) }
                                             ^^^^^
omega: counterexample to 0 < d [d = 0]
```

If a tactic fails after a choice that wasn't clear, its message ends with a line about
that choice.

## What was measured

- **How much it finds.** `lib/std` passes about 1,900 hypotheses to theorems by name,
  counting only the forms that a script can recognize. I replaced 420 of them with `_`,
  one at a time. 406 are found. Matching with the goal alone finds about 35.
- **What it doesn't find.** 14. Twelve stand in the arguments of `linarith`, as in
  `by linarith(K.mul_nonneg(h, _))`, where `_` already means that `linarith` picks. One
  is the argument of a recursive call, and one could be either of two hypotheses.
- **What it costs others.** All 409 files of `lib/std` as they were give the same output
  byte for byte, and take as long as before.
- **What it costs where it is used.** Checking `derivative.hthr` takes 3% more
  instructions than before the rewrite.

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

1. Rules 1 to 5 and the messages. Done.
2. Tactics as defaults, run at the call. Done.
3. [derivative.hthr](../../lib/std/analysis/calculus/derivative.hthr) written this way,
   to read. Done. Whether to do the other files is open.
4. The tactic for signs and apartness, with `x⁻¹` and `/`. [Done](division-design.md).

## Decided

- **No mark.** `K.half_pos` doesn't show that something was left out, and
  `K.half_pos(..)` would. Minus prefers the plain name (2026-12-23): proofs have no side
  effects, and are closer to data.

## Open

- **Parts of `∧`.** From `h: 0 < x ∧ x < 1`, `K.half_pos` doesn't find `h.left`.
  `linarith` does look inside. It is left out for now, since
  `have ⟨pos, small⟩ := h;` puts both in scope.
