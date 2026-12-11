# conv/mismatch

The kernel refused a declaration: at the position shown, a term's type and
the type expected there do not convert. Conversion compares the two after
reduction, so this says the two sides are not *definitionally* equal, which
is stronger than not being equal.

The message names the declaration and, when the elaborator recorded where
the comparison happened, what it compared: "`refl` needs both sides to be
definitionally equal, but `1 + 1` and `3` are not".

## Usual causes

- A `refl` (or `trivial`, `decide`) on an equation that is true but not by
  computation: `n + 0 = n` computes, `0 + n = n` does not, at an open `n`.
- A claim that is false.
- Two separately computed values compared by `refl`; conversion unfolds both
  sides in lockstep and may run out of budget first (`kernel/out-of-fuel`).

## What to do

- Prove the equation instead of computing it: `rewrite` with a lemma,
  `trans`/`sym`, `ring`, `omega` (`docs/proof-guide.md` §3, §5).
- State one equation per computed value (`docs/proof-patterns.md` §1).
- A refusal with no recorded site (the span is the whole declaration) is
  never only your mistake: some elaborator route compared nothing. File it
  with `scripts/issue`.
