---
title: Send exported proofs to independent Lean kernels through NDJSON (Rocq4All, nanoda, con-leche)
status: open
labels: [translation,tooling,design]
area: heather-in-lean-coq
milestone: [export-fragment]
created: 2026-12-17
updated: 2026-12-17
---

`docs/surveys/rocq4all-survey.md` §4. The export's kernel route now has a
second exit: `crates/export/prelude/Ndjson.lean` replays a `.hxk` into
Lean's kernel and hands the accepted names to Lean's own exporter
(`LeanExport.dumpEnv`, Lean 4.35 or later), which writes a closed
environment in the lean4export NDJSON format. That is the input of the
independent kernels of Lean's theory: Rocq4All (verified in Rocq, sound and
complete for its specification under stated assumptions), con-leche,
nanoda, Lean4Lean, and the Lean Kernel Arena
(`docs/surveys/lean-kernels-survey.md`). `scripts/export-recheck --ndjson`
writes `Exported.ndjson`, `Sweep.ndjson` and `KernelModel.ndjson`, and hands
each to the checkers named by `ROCQ4ALL` (Rocq4All's proved `checker.exe`),
`ROCQ4ALL_FAST` (its `fast_checker.exe`) and `NANODA`. As of 2026-12-17 the
proved checker accepts the first two and gets no verdict on the third
inside an hour; the fast one and nanoda accept all three (survey §4.2).

What an ACCEPT is worth is in the survey's §4.3: the translated theorems are
theorems of Lean's theory, with Heather's kernel out of their trusted base
and the statement translation (`crates/export` and `prelude/Hx.lean`) in it.

## What is left

1. **A root-driven export.** The route is driven by three tests
   (`nat_fragment.rs`, `library_sweep.rs`, `library_wide.rs`). To send the
   theorems Heather advertises (the K0 corpora of
   `docs/kernel/trust-and-bootstrap-status.md`, the compiled-code
   certificates, a named library theorem and its cone), export has to take
   roots: a command under `heather export` beside `k0` and `web` that
   writes the `.hxk` for the closure of given declarations. Measure first
   how much of each K0 root's cone is inside the fragment.
2. **The whole library.** `--wide --ndjson` writes `Wide.ndjson` with the
   declarations Lean rejects left out. Record its size and which checkers
   take it inside this machine's rails.
3. **A checker matrix with pinned versions.** Lean's own kernel
   (`leanchecker`), nanoda, con-leche, Rocq4All fast and safe: one table of
   file × checker × verdict in the design's §7, each with the commit and the
   command. A disagreement between two of them on a Heather file is worth
   reporting upstream.
4. **Rocq4All's side condition.** Its proved Lean round trip assumes
   `lean_admissible` (`export/theories/LeanAdmissible.v` there). The proved
   checker reports `Exported` and `Sweep` admissible; `KernelModel` is not
   decided, because that checker does not finish the file (item 7).
5. **Statement readback.** For each advertised theorem, print the Lean
   statement it was exported as, next to the Heather statement, for a
   person to read. The exported statement is the one thing every checker
   takes on trust.
6. **Keep the build recipe alive.** The survey's §4.4 records how the
   checker was built here without opam; Rocq4All moves daily. The binaries
   of 2026-12-17 were built with most proofs skipped (`-vos`); a verdict
   meant for publication needs a build that checks them, or a binary from
   their CI.
7. **The proved checker on a large file.** `checker.exe --lean` spent an
   hour of CPU translating `KernelModel.ndjson` (391k records) without
   checking a declaration, where `fast_checker.exe` translates it in half
   a minute. Report it upstream with the file, and try splitting the
   export by module so that each file is small enough for the proved
   checker.

## Log

- 2026-12-17: nanoda 0.4.33 (ammkrn/nanoda_lib 7aa17cf) accepts Exported, Sweep and KernelModel (167, 1048 and 5298 declarations with the prelude and Init, no axiom permitted) and refuses a copy of Exported with one numeral changed; `NANODA=` in scripts/export-recheck. Its printer gives statement readback (`NANODA_PRINT`), which showed every binder named `x`; HxKernel.lean now names them by nesting height. Carrying Heather's binder names in .hxk is left (item 5).
- 2026-12-17: Rocq4All has not run: building its checker in a cloud session was stopped after about two hours. Its head (2daecf4) needs a Rocq master from before 2026-11-06 (rocq PR #22509) and pins nothing; Rocq 4402a03e + Stdlib 22fcaa2 + Equations dd41505 got through pcuic and 173 of the 391 safechecker files the extraction needs, with proofs skipped. Use a prebuilt binary or an overnight build; details in docs/surveys/rocq4all-survey.md §4.4.
- 2026-12-17: Rocq4All 2daecf4 built (Rocq 4402a03e, Stdlib 22fcaa2, Equations dd41505; proofs skipped in 635 of 739 files, so its theorems were not re-checked) and run through scripts/export-recheck --ndjson. Proved checker.exe --lean: Exported and Sweep ACCEPT, both admissible (lean_roundtrip_proved), --explain read-back agrees; KernelModel no verdict, stopped at the 3600 s CPU rail still in LeanTranslate. fast_checker.exe --lean --template-first: all three ACCEPT (KernelModel 5242 declarations in about a minute). Both reject the corrupted Exported (--bisect: Heather.main.big). Script gained ROCQ4ALL_FAST and ROCQ4ALL_FILES.
