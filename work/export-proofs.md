---
title: Use a Heather library theorem in a Lean or Rocq proof
reviewed: 2026-12-23
milestone: export-fragment
---
## Done when
You can pick a Heather theorem about lists, export it with everything it uses and cite it from a new proof in Lean or Rocq. You can see exactly which assumptions came along.

## Evidence
The old toolchain had an exporter to Lean and Rocq that handled 3,833 of 3,921 library declarations. It read the old kernel's terms and went away with it. Today `heather wire` writes a file and its imports as kernel declarations, which is the right starting point, and nothing translates them further.

## Remaining
Write the translation for today's kernel. It is a smaller language than before, so more of it should carry over. Then try a real downstream proof, document the supported part, and give a useful reason when a dependency falls outside it.

## Resume
Take one theorem from `lib/std/data/list/facts.hthr`, write it with `heather wire`, and translate the declarations by hand to Lean. Universe levels, the proof-irrelevant equality and records are where to look closely. That list is the design.

## Handoff
See [[heather-proof-export]], [[export-typed-translation]] and [[export-codata-m]]. The old exporter is `git show legacy-final-2026-12:crates/export`, with its Lean and Rocq preludes. `docs/library/export-fragment-design.md` has the results. Keep the first example small enough for a reader to repeat.
