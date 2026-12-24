---
title: Make equality orientation matter only at explicit elimination boundaries
status: open
labels: [frontend,proofs,elaboration,ergonomics,research,design]
area: language
created: 2026-08-19
updated: 2026-12-24
---

Equality is symmetric as a proposition, but proof APIs often make the writer
care whether the available term has type `a = b` or `b = a`. This is sometimes
essential at `j`/transport, yet it can become incidental friction in rewriting,
constructor equations, and goal-directed proof steps. Lean exhibits this bite
occasionally even though choosing the direction is rarely the mathematical
point.

Research how Heather can keep orientation explicit at genuine elimination
boundaries while making routine consumers symmetric. This is not a proposal to
change the kernel's oriented `Id`: `j` still transports from a fixed endpoint.
Candidate surface/elaboration approaches include:

- a goal-directed rewrite that selects the direction from occurrences in the
  goal and reports ambiguity rather than guessing through both;
- theorem/application elaboration that may insert `sym` when exactly one
  orientation satisfies an expected equality argument;
- symmetric interfaces for common equality combinators, while retaining
  explicitly directed variants for predictable proof terms;
- a uniform convention for generated constructor equations, with cheap
  adapters at their consumers.

The design must study ambiguity, rewrite loops/term growth, inference stability,
diagnostics, and whether automatic symmetry obscures a genuinely intended
direction. Positional `if let` keeps the established `scrutinee = pattern`
convention in the meantime ([[let-else-sugar]]).

## Acceptance

- Collect several real sites where a bare `sym` is merely orientation tax and
  several where direction carries information.
- Prototype at least goal-directed rewriting and expected-argument symmetry;
  compare predictability and generated terms.
- State exactly which operations may try the reverse direction and how
  ambiguity is diagnosed.
- Preserve an explicit, stable route to oriented `j`/transport.

## The count, 2026-12-24

**How often is an equation turned round in `lib/std`, and where could one leave it out?** 2,234 times, in 282 files. Counted are `sym`, `flip` and their seven copies (`nflip`, `int_flip`,
`path_sym`, `tree_flip`, `backwards`, `data_sym`, `eq_sym`), and only for `=`. A script read the text and looked at what each one stands in. About 90 were read by hand, and nothing was
compiled. So take the numbers as rough.

What the checker knows depends on when it looks at the goal. A call checks its arguments from left to right, and compares its result with the goal at the end. Only if the declaration
fails, all of it is checked once more with the goal first (`retry_forward` in `crates/elab-v2-arena/src/lib.rs`).

| What is known where the equation stands | | | With the proposal |
|---|---|---|---|
| Both sides, at once | 818 | 37 % | The turn can go |
| Both sides, if the goal is read first | 361 | 16 % | It can go, and the declaration is checked twice |
| One side, if the goal is read first | 442 | 20 % | It stays, or goes with a wider rule |
| Both, but the direction means something: `J`, `rw`, `tree_subst`, `eq_subst_l` | 260 | 12 % | It stays |
| Neither, or the text doesn't show it | 353 | 16 % | Mostly stays |

**Both sides, at once.** The statement is written down, as in [table.hthr](../lib/std/memory/table.hthr#L114):

```heather
have first: place(homes, q.snd) = q := sym(_, _, placed(q, mem_head(q, t)));      // today
have first: place(homes, q.snd) = q := placed(q, mem_head(q, t));                 // with the proposal
```

**Both sides, if the goal is read first.** The last step of a `trans(_, _, _, …)`, as in [whole.hthr](../lib/std/memory/heap/whole.hthr#L533). The step before says where it begins, and the goal
says where it ends:

```heather
have place: 512 * p.toNat() = B := trans(_, _, _, cong(λ(q: Nat) => 512 * q, _, _, page), sym(_, _, start));      // today
have place: 512 * p.toNat() = B := trans(_, _, _, cong(λ(q: Nat) => 512 * q, _, _, page), start);                 // with the proposal
```

**One side.** The first step of a `trans(_, _, _, …)`. In [add_left_comm](../lib/std/finite/multiset.hthr#L133) the goal is `m + (n + k) = n + (m + k)`, and the proof begins with
`sym(_, _, add_assoc(m, n, k))`. The checker wants `m + (n + k) = ?` there, and doesn't know yet where the step goes.

**The direction means something.** `by rw(sym(_, _, w))` replaces the right side of `w` by the left one ([bit_levels.hthr](../lib/std/data/tree/bit_levels.hthr#L199)), and is better written `by rw(-w)`.

What follows from it:

- The narrow rule, both sides known, takes out between a third and a half. It is also the safe one, since it is only tried where there is an error now.
- The wider rule, one side known, brings up to 20 % more. But the straight way can fit by accident there, since the other side is open, and the error comes at a later step. Begin
  with the narrow one.
- In a `calc`, both sides of each step are written, so no step needs a turn, and nothing is checked twice. That is the better end for a long `trans`.
- `h.symm` is needed in any case, for the other half.
- The error has to name the equation as it was given, not the turned one.

`≈` isn't in the count. It is turned about 530 times, with `same_sym(…)`, `K.symm(h)`, `C.hsym(…)` and others.

## Log

- 2026-12-24: Closed: merged into [[special-forms-as-declarations]]. It gives `sym(h)` its short form, which is most of this
- 2026-12-24: Open again. Minus: "I have considered making so `a = b` and `b = a` are just automatically converted between, but its more complexity." The proposal is the second candidate above: where a whole
  equation is expected, both types are known and the straight way fails, the elaborator tries `h.symm` and writes it into the proof. `rw(h)` keeps its direction, and the kernel stays as it is. First count how many of the
  1,610 lines in `lib/std` with `flip`, `sym` or `symm` get shorter. Question 408 in `docs/questions.md`.
- 2026-12-24: Decided. Minus said yes to the narrow rule (question 408): only where both sides are known, only after the straight way fails, written into the proof by the elaborator, and nothing in the kernel. `rw(h)` keeps its direction.

## What is there (2026-12-24)

Minus agreed to the narrow rule. Where a whole equation is expected, both of its sides are known and the straight way fails, the elaborator writes the turn into the proof,
the same one that `h.symm` and `calc` use. The kernel knows nothing of it. If the two texts are the same crosswise, the straight way isn't compared at length first.
Where neither fits, the error is the one of the straight way. `crates/k1-cli/tests/turned.rs` says what isn't turned: an equation with an open side, one inside an
implication, other relations, and what `rw` takes.

**What it costs**, measured on `440496b74`. Nothing for `lib/std` as it is: the elaborator and the kernel take the same number of steps as before. Then a script took out turns in a copy of `lib/std`,
of the forms `sym(_, _, h)` and `flip(h)`, and kept what still checked. 370 of 908 can go, so 41 %. That copy takes about 3 % more CPU time, 6 % more in its declarations.
Twenty declarations take 84 % of the difference, most of them in `std::memory::heap`: `hidden_more` goes from 0.5 to 370 ms. There the turn stood in `trans(_, _, _, sym(_, _, h), g)`.
One side is still open when `h` is looked at, and it takes long to find that `after.away(q)` isn't `s.away(q)`, because both unfold to the bits of a word. So:

- Whoever takes out turns measures too (`scripts/perf diff`), and leaves `h.symm` or writes a `calc` where checking gets slower.
- The other way would be to compare less when one side fits crosswise and the other is open. That changes what the straight way finds, so it isn't done.

## What is left

Taking the turns out of `lib/std`, which waits for the freeze, and the one name each for `sym`, `flip` and their copies.
