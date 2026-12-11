# kernel/out-of-fuel

The kernel's conversion exhausted its budget before deciding whether two
types are equal. The claim may be true; the kernel gave up computing it.

## Usual causes

- Comparing two separately computed values by `refl`: conversion unfolds
  both sides a step at a time, so cost grows with both
  (`docs/proof-patterns.md` §1).
- Running a loop or recursion at a large constant by conversion.
- A verdict (`b = True`) whose computation is genuinely large.

## What to do

- Evaluate a closed fact once (`b = True` by `refl`) and use that equation,
  rather than restating it per use.
- Instantiate a generic lemma whose statement is syntactic instead of
  computing at a constant.
- Measure before restructuring: `heather check --cache --only mod::name --timings f.tsv`
  and `scripts/timings` (`docs/proof-patterns.md` §7).
