---
title: The order of theorems decides whether a file is elaborated twice
status: open
labels: [performance,modules,elaboration]
area: infrastructure
created: 2026-12-24
updated: 2026-12-24
---

In `lib/std/analysis/functions/approx/log.hthr` at 44443d7d9, the theorem `log_of_scaled` stands before
`le_of_square_inverse`. Put it after that theorem, and the check takes 4.7 seconds in
place of 0.6. `heather check --profile` then shows the phase `load imports all`: the file
starts over with all imports, and everything is elaborated again.

The step that causes it is `log::pow(by positivity, a)` for `log(2 ^ a) ≈ K.of_nat(a) * log(2)`.
With the same theorem directly after the imports, or after shorter theorems, nothing starts
over. I didn't find a small file that shows it.

[[lazy-import-restarts]] left one case: a declaration with default arguments that is found
to be needed after others were elaborated. `log(y)` has one, the proof of `0 < y`, so
this is probably that case. The new functions `sqrt(x)`, `log(y)` and `power(x, r)` all have
such an argument, so it will be met more often.

Wish: a declaration with a default argument is loaded with the first declaration of the
file, if a token names it, or loading it late keeps what was elaborated before.

The file gives these proofs by name now, so it is elaborated once. [[loading-on-demand-misses-facts]]
is about the same second pass for other reasons.
