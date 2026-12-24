---
title: A theorem named like a record's field makes modules compile twice
status: open
labels: [performance,modules]
area: infrastructure
created: 2026-12-24
updated: 2026-12-24
---

A theorem or function with the name of a record's field, such as `Range::start` for `record Range { start: Linear, size: Nat }`, makes modules that use the record compile twice. Nothing says so except a phase in `--profile`.

## Reproduction

Put this before the first `namespace Range` in `lib/x86/Thread/Ranges.hthr`:

```
theorem Range::start(r: Range): r == r { Refl() }
```

Then check `lib/x86/Thread/Programs/Memcpy.hthr` with `--profile FILE`. Four modules have the phase "start over with all imports": `Calls` (4.8 s), `Copy` (2.2 s), `Insn::StringSteps` (6.3 s) and `Programs::Memcpy` (6.4 s, and about 1 s without the theorem).

Three modules with a record, such a theorem and a use of the field don't show it. I tried `r.start`, `Range(start = …)`, `Range::mk`, `with`, a pattern and a use of the theorem.

## Cause

Not known. `build` in `crates/k1-modules/src/lib.rs` first compiles with only the imports that are needed (`index.compile`), and if that fails for any reason, again with all of them. The reason is thrown away. Real ambiguity is no error in the second attempt, so the lazy importer probably sees two candidates where the full one sees one.

## Done when

- The modules above don't start over with that theorem.
- `--profile` says why a module started over, so that the next cause is easier to find.

See also [[lazy-import-restarts]].
