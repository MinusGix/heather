---
title: Put log at floats off the rounding grid, read through exp's Padé gap
status: closed
labels: [mathematics,reals,float]
area: mathematics
milestone: [float-transcendental]
created: 2026-10-31
updated: 2026-12-24
---

exp's gap is done (`Format::exp_off_grid`, lib/std/num/float/pade.hthr).
log's is the same bound read through exp, as flean's `LogTermination.lean`
does. It needs a law the library does not have: `CReal::log_rat` is defined
as the atanh sum, and `exp(log q) ≈ q` is now `CReal::exp_log_rat` (lib/std/analysis/real/real_log.hthr, [[exp-log-inverse]]).

The argument, once that law exists:

- `Format::off_grid_of_apart` reads apartness only at the two ends `g`,
  `g'` of the cell holding a rational approximation of the real. So a
  per-point apartness is enough. There is no need for one distance over the
  whole grid.
- For a grid point `g ≠ 0`, `CReal::exp_apart_lattice(g)` puts `exp(g)` a
  fixed distance from every point of the lattice `2^-d Z`, and so from `q`,
  a float value. If `log q` were within `ε` of `g`, then `q = exp(log q)`
  would be within `exp(|g| + 1)·ε` of `exp(g)`. That needs exp to be
  monotone, or Lipschitz on a bounded interval, at `CReal` arguments,
  which is done (`CReal::exp_lt`, `CReal::exp_dev`; [[elementary-functions-at-reals]]).
- `g = 0` is `q = 1`, log's exact case
  ([[float-log-one-exact]]), answered before the search.
- The log boxes need narrowing as exp's do ([[exp-box-narrowing]]), or the
  total version searches over `CReal::enclosed`, as `Float::exp_total`
  does.

## What it assumes from elsewhere
- **[[elementary-functions-at-reals]]** owns `exp(log q) ≈ q`, and exp at
  real arguments with its monotonicity.

## Log

- 2026-10-31: exp at real arguments is monotone and Lipschitz on bounded sets now (`CReal::exp_le`, `CReal::exp_lt`, `CReal::exp_dev`, lib/std/num/float/elementary_real.hthr), so the second bullet's half is done. Still blocked on `exp(log q) ≈ q`: [[elementary-functions-at-reals]] says why it is not cheap.
- 2026-11-01: Blocked on [[exp-log-inverse]] now; exp's monotonicity and Lipschitz bound at real arguments are done.
- 2026-11-01: Unblocked: `CReal::exp_log_rat(q, pos): exp(log_rat(q, pos)) ≈ ofRat(q)` is in lib/std/analysis/real/real_log.hthr ([[exp-log-inverse]]).
- 2026-11-05: gardener: cites a file it shares with [[real-functions-and-derivatives]] (`lib/std/analysis/real/real_log.hthr`).
- 2026-12-24: Closed: merged into [[exp-box-narrowing]]. One need: the search for a correctly rounded exp or log ends.
