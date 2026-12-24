---
title: A subtype for unsigned P3109 data at the API boundary
status: open
labels: [mathematics,floating-point]
area: mathematics
milestone: [math-float]
created: 2026-11-26
updated: 2026-12-23
---

An unsigned P3109 format is the half of a signed one that isn't negative
(`docs/library/float-p3109-design.md`, D2). Projection and codes keep unsigned results from
being negative (`project_unsigned_nonneg`, `p3109_decode_datum`), but nothing stops a user
from building a negative float of an unsigned format by hand.

Add a thin type at the edge of the API: a float with a proof of `float_unsigned`
(`lib/std/float/p3109/codes.hthr`). `p3109_decode`, `p3109_encode` and the unsigned
projection take and return it. The proofs stay on the signed format.

The text before the move to K1: `git show legacy-final-2026-12:issues/float-unsigned-subtype.md`.
