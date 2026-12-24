---
title: The kernels must not refuse what the rules allow
status: open
labels: [kernel,conversion,metatheory,testing]
area: kernel
created: 2026-12-17
updated: 2026-12-24
---

A kernel can also be wrong by refusing a correct proof. Soundness proofs and tests that hunt for false theorems don't see that. Lean's kernel had such a case: its equality was not transitive, so it refused valid proofs, and a machine-checked consistency proof couldn't notice (`docs/surveys/rocq4all-survey.md` §3.1).

Where K1 could refuse too much:

- A quick answer that says "no" where it should go on. The fast kernel compares the arguments of two calls before it unfolds them, and it takes shortcuts for numbers and words (`docs/kernel/k1-fast-kernel-design.md` §7).
- Limits. A wrong claim about a number in the thousands already ends at one:

```heather
theorem wrong(c: Nat): leb(3000, c) = leb(3001, c) { Refl() }
// the kernel reached its nesting limit before it could decide this declaration. It may still be correct.
```

  At 1000 it answers "no". The message is honest, but a true claim of that shape could meet the same limit.
- Irrelevance and η, when the type of a comparison is computed in two ways.

The two kernels are compared on verdicts, and `docs/trust-base.md` says what a disagreement means. No statement says that either decides the rules.

## Wanted

1. **Ask the library's own questions again.** During a full check, take a sample of accepted comparisons. For `a = b` ask `b = a`. For `a = b` and `b = c` ask `a = c`. Anything but "yes" or a limit is a bug, in terms that somebody wrote.
2. **A quick path never says "no".** Go through each one and write that a failed attempt falls through to the full comparison. A test that switches each off and compares verdicts would hold it.
3. **State completeness.** If the rules make two terms equal, enough steps find it. It needs normalisation as an assumption, and even so it rules out an equality that isn't transitive. `lean/k1` is the place.

## Done when

Points 1 and 2 are tests, and point 3 is a statement in `lean/k1`, proved or marked as open.

The text before the move to K1: `git show legacy-final-2026-12:issues/kernel-conversion-completeness.md`.

## From merged issues

- [[run-elimination-meet]]: It came up in proofs about UTF-8: `leb(0x800, code)` and `leb(0xD800, code)` with an unknown `code` unfold one level for each number. The true form checks today at 55,296. A false claim in a proof about code points gets the message about nesting and not "these are different".
- [[kernel-failed-conversion-cost]]: A false claim should cost about as much as finding the difference. Tried on 2026-12-24: a wrong field after 320 updates of a struct, and two words doubled 30 times, are refused in under a second. Not tried: a false claim about the end of a long x86 run, which took the old kernel 150 seconds.
