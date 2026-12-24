---
title: "Take the result of a call apart: which way did it go?"
status: open
thread: Refine hypotheses through calls in case splits
labels: [tactics, elaborator, matching, proofs, lost-in-cutover]
area: tactics
milestone: [tac-general]
created: 2026-11-17
updated: 2026-12-24
---

A program that returns an `Option` is proved by taking its result apart: from `run(x) = Some(c)` one learns which way the
call went, with a fact for each test on the way. `cases h;` and `invert h;` did that, on 105 lines of the old library, and
gave the facts names. Today:

```
struct Out { code: Nat, names: Nat }
inductive St { Leaf(w: Nat), Seq(a: St, b: St) }
fn emits(s: St, p, n: Nat) → Option<Out> {
    match s {
        Leaf(w) => if w <= 7 { Some(Out::mk(p + 1, n)) } else { None },
        Seq(a, b) => match emits(a, p, n) { None => None, Some(c) => emits(b, c.code, c.names) },
    }
}
```

| From `h` | Wanted | Today |
|---|---|---|
| `Some(x) = Some(c)`, `None = Some(c)`, `(a && b) = true` | `x = c`; anything; both parts | `by ground()` uses them |
| `run(n, x) = Some(c)`, no recursion | `c < n` and the like | `by ground(run)` |
| the same | the facts themselves: `∃ d, x = Some(d) ∧ c = d + 1 ∧ d < n` | `ground` fails, since it can't find `d` |
| `emits(Seq(a, b), p, n) = Some(c)` | `emits(a, p, n) = Some(d)` and `emits(b, d.code, d.names) = Some(c)` | fails. `ground(emits)` goes on and splits `a` and `b` into `Leaf` and `Seq` |
| the same, with the claim for `a` and `b` as facts | `p <= c.code` | fails for the same reason |

So compilers, parsers and decoders, which are such pipelines, are taken apart by hand.

## Wanted

- One way to say it, by a pattern, so that the reader sees the names:
  `let ⟨d, first, rest⟩ := cases h;` for the only way that can lead to `Some(c)`, or a `match` if several can. Minus decides the spelling.
- It opens the function **once** at the constructor and stops there: recursive calls stay calls.
- It goes through `if`, `match` on a call, `e?`, `&&`, `||`, `!` and `Result`.
- `ground` follows the same rule: it doesn't split a variable only because a recursive call waits for it.

The cut list drops `cases` as a statement "or moves it into `by`" (`docs/kernel/k1-language-cut-list.md`). It wasn't moved.
A whole proof along a function is [[induct-through-result-matches]]. The equation of a `match` arm is [[match-arm-equation-k1]].

Old code: `git show legacy-final-2026-12:crates/elab/src/hypothesis_cases.rs` and `hypothesis_invert.rs` beside it.

The text before the move to K1: `git show legacy-final-2026-12:issues/cases-on-hypothesis-tactic.md`.

## From the audit of 2026-12-24

- The audit counts `cases h;` 72 times in 15 files and `invert h;` 33 times in 8. `docs/kernel/k1-language-cut-list.md` dropped the two words as statements, and allows them as a tactic.
