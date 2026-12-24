---
title: instance_match declines List with hole-match-Wf/Sigma: the largest remaining decline row, unattributed
status: closed
labels: [elaboration,representation,performance]
area: language
created: 2026-09-15
updated: 2026-12-24
---

After the name-see-through slice (docs/elaborator/closed-argument-and-parameter-domain-spelling-design.md §5.1) the largest `instance_match` decline on `docs/showcase/calc_parser.hthr` is `List hole-match-Wf/Sigma` (32 341 rows): a `Wf`-headed template against a genuinely Σ-headed subject, so not a spelling pair of the name/quote kind. `Or`/`Result`/`Option` decline with `hole-match-Sum/Sigma` at the sum spine, the same shape. Probably `tag_of`'s documented structural over-reach (a tag read walking into a Σ/Sum finds an inner declaration's tag and `instance_match` is asked about the wrong declaration) — in which case the rows are listing noise and the fix is to stop asking, not to match; or a real unnamed instantiation. Attribute with `HEATHER_GENDEF_DECLINES=1` and the former pair before deciding. Related: [[elaborator-canonical-type-spelling]], [[tag-types-collide-with-lowerings]].

## Log

- 2026-11-05: gardener: cites a file it shares with [[parser-certified-composition-cost]] (`docs/elaborator/closed-argument-and-parameter-domain-spelling-design.md`).
- 2026-12-24: Closed: this can't come up any more. It is about telling an encoded list type from an encoded pair type. docs/kernel/k1-spec.md: `List` is a constant, so instance search sees its name
