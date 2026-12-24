---
title: Go both ways between points on the line and real numbers
reviewed: 2026-12-23
milestone: math-reals
---
## Done when
Give Heather a point described by the open intervals it lies in and ask for decimal approximations as precise as you like. Turning that number back into a point gives you the same point.

## Evidence
Heather already turns a Cauchy real into a point and proves which intervals contain it. We still need the trip back.

## Remaining
Use successively narrower intervals to build a sequence of approximations. Show both round trips work without assuming a general choice principle.

## Resume
Start from `CReal::formal_point` in `lib/std/topology/locale/real_point.hthr`. Extract an interval of requested width from a cover and prove the centre sequence is Cauchy. Check equality by interval membership.

## Handoff
See [[localic-real-points-are-cauchy]], [[closed-interval-compact-sublocale]] and `docs/library/localic-reals-design.md`. Check current point definitions before following the issue’s older names.
