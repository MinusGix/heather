---
title: Separate unit of native compilation (per-function cached Native(f)) from optimizer inlining
status: open
labels: [native, perf, optimizer]
area: heather-in-heather
milestone: [nc-reader]
created: 2026-12-26
updated: 2026-12-26
---

Today `by read` defaults to inlining every non-recursive callee that is not `register native`d, and `crates/k1-cli/src/build/native/routines.rs` only splits callees into separate routines after hitting the 90M/100M kernel-step limit during trial builds.

To work around that, hand-maintained modules (`lib/native/find.hthr`, `lib/native/lines.hthr`, `lib/native/paged.hthr`, `lib/native/routines.hthr`) manually pre-register specific stdlib helpers as `register native` (and `paged.hthr`/`routines.hthr`/`lines.hthr` also carry legacy pre-generic wrapper+`Refl()` tails). This couples two concerns at the wrong layer:

- **Build-time caching / separate compilation** should apply uniformly to *any* non-trivial function (stdlib or user code) — splitting recursive or looping/large functions upfront into content-addressed per-function cached `Native(f)` modules so builds never repeat 90M-step trials or special-case stdlib helpers.
- **Inlining for runtime speed** should be decided by the **optimizer** (`lib/native/optimize/placing.hthr` / `program.hthr`) using loop-depth and size heuristics rather than being coupled to `by read` registration (where forcing a `Code::call` inside a tight loop like `utf8_valid` causes a 5x slowdown, while `placed_in(tiny(...))` only re-inlines tiny bodies).

## Done when

1. `routines.rs` splits and caches per-function `Native(f)` modules uniformly by content hash without hand-maintained stdlib wrapper lists.
2. The optimizer's inlining pass (`placed_in`) re-inlines hot/small callees (especially inside loops) using a principled cost model, not just `tiny`.
3. Hand-maintained stdlib pre-registration shims (`lib/native/{find,lines,paged,routines}.hthr`) are retired or reduced strictly to genuine runtime/OS boundary primitives.
