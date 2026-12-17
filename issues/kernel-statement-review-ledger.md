---
title: A human-owned ledger of trusted statements, and the .k0 format defined by a printer (Gap B2)
status: open
labels: [kernel,metatheory,design,tooling]
area: kernel
created: 2026-12-17
updated: 2026-12-17
---

`docs/surveys/rocq4all-survey.md` §3.6 and §3.7. Rocq4All is, by its own
account, AI-written proofs under human-owned specifications, which is
Heather's situation. Its controls are cheap and specific, and Heather has
only part of them.

## The statement ledger

Their `TO_REVIEW.md` lists every change to a *statement* (a typing rule, a
headline theorem, an assumption) as awaiting the human's ruling, apart from
the proofs; decisions taken without a ruling are listed as such; a design
note that reaches a choice belonging to the human ends in an explicit stop.
Their review-surface files restate the headline theorems as a page of
module types.

For Heather: one short file per trust root that a person can read in a
sitting and that changes only under review.

- Ψ's rules: the ledger (`docs/kernel/type-theory-ledger.md`) is close;
  what it lacks is a "changed since last review" mark.
- K0: `Declarative.lean` and the statements of `checkEnv_sound` and the
  consistency theorems, extracted to one file.
- Each advertised root theorem (K0.5's `_start` soundness, the compiled
  certificates): its statement as printed from the certificate.

And the checks that keep it honest, as `scripts/` lanes: no `sorry`/axiom
beyond a pinned list (`k0_lean` has this informally); a list of statements
proved in one place and assumed in another; the assumptions of each
headline theorem archived per release.

## The certificate format as a printer (Gap B2)

Rocq4All's input format is defined by a printer written in the
specification language, with `parse ∘ print = id`, injectivity of the
printer and disjointness of dialects proved, and a back-translation that
shows the reader what was checked. `docs/kernel/trust-and-bootstrap-status.md`
Gap B2 is the same hole on Heather's side: `Wire.lean` is unverified and a
root's statement is not shown to anyone. Copy the shape: a `.k0` printer
beside `Declarative`, the round trip against `Wire.decode`, and a command
that prints a root's statement from the certificate.

Related, from the same survey: [[kernel-conversion-completeness]], [[kernel-reference-conversion-mode]], and [[export-ndjson-third-party-kernels]] (statement readback for exported theorems).

## Log
