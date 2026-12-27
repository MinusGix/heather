---
title: Separate unit of native compilation (per-function cached Native(f)) from optimizer inlining
status: closed
labels: [native, perf, optimizer]
area: heather-in-heather
milestone: [nc-reader]
created: 2026-12-26
updated: 2026-12-27
---

Today `by read` defaults to inlining every non-recursive callee that is not `register native`d, and `crates/k1-cli/src/build/native/routines.rs` only splits callees into separate routines after hitting the 90M/100M kernel-step limit during trial builds.

To work around that, hand-maintained modules (`lib/native/find.hthr`, `lib/native/lines.hthr`, `lib/native/paged.hthr`, `lib/native/routines.hthr`) manually pre-register specific stdlib helpers as `register native` (and `paged.hthr`/`routines.hthr`/`lines.hthr` also carry legacy pre-generic wrapper+`Refl()` tails). This couples two concerns at the wrong layer:

- **Build-time caching / separate compilation** should apply uniformly to *any* non-trivial function (stdlib or user code) — splitting recursive or looping/large functions upfront into content-addressed per-function cached `Native(f)` modules so builds never repeat 90M-step trials or special-case stdlib helpers.
- **Inlining for runtime speed** should be decided by the **optimizer** (`lib/native/optimize/placing.hthr` / `program.hthr`) using loop-depth and size heuristics rather than being coupled to `by read` registration (where forcing a `Code::call` inside a tight loop like `utf8_valid` causes a 5x slowdown, while `placed_in(tiny(...))` only re-inlines tiny bodies).

## Done when

1. `routines.rs` splits and caches per-function `Native(f)` modules uniformly by content hash without hand-maintained stdlib wrapper lists.
2. The optimizer's inlining pass (`placed_in`) re-inlines hot/small callees (especially inside loops) using a principled cost model, not just `tiny`.
3. Hand-maintained stdlib pre-registration shims (`lib/native/{find,lines,paged,routines}.hthr`) are retired or reduced strictly to genuine runtime/OS boundary primitives.

## Resolution (2026-12-27)

1. **Uniform upfront per-function splitting & content-addressed caching** (`crates/elab-v2-arena/src/given.rs`, `crates/k1-modules/src/lazy.rs`, `crates/k1-cli/src/build/native/{routines,program}.rs`, `crates/k1-cli/src/build/native.rs`):
   - Added `Module::reachable_calls` (with `Client::elaborate_native`) to discover the concrete instantiated runtime call graph upfront — including class projections, `register native` rewrite equations, `::loop` helpers, and first-argument closure-constructor specializations (`λ (x: A) => f<...>(g(x))`).
   - `routines.rs` splits recursive, looping, rewrite-target-around-routine, and large (`eff_size >= 45`) callees upfront into per-function deterministic virtual modules `chosen_routines::u_<sha256_16(path)>` with minimal domain-scoped imports (`library: true` for stdlib units, shared via `workspace.library`). Retains the step-budget trial loop only as a safety net.
2. **Proved cost-model optimizer inlining** (`lib/native/optimize/{placing,program}.hthr`, `lib/native/compile.hthr`, zero axioms):
   - Replaced `tiny`-only inlining with `inlineable` / `placed_by_cost` / `placed_by_cost_runs`, weighing real operation cost (ignoring constants and zero-cost views), call-site loop nesting depth (`0`, `1`, `>= 2`), single- vs multi-call sites, and caller size (`caller_warm_budget = 256`).
   - Verified with 6 kernel-checked `Refl()` theorems (`lib/native/examples/{inlining,optimized}.hthr`) and x86-64 disassembly tests (`crates/k1-cli/tests/separate_compilation.rs`): `utf8_valid`-style helpers split upfront and re-inline cleanly into hot loops with zero `call` instructions while cold multi-call sites remain calls.
3. **Retired stdlib pre-registration shims**:
   - Deleted `lib/native/find.hthr` and `lib/native/routines.hthr`.
   - Reduced `lib/native/paged.hthr`, `lib/native/in_bytes.hthr`, and `lib/native/lines.hthr` strictly to runtime page-layout helpers (`zero_room`, `stack_from`, `out_page`) and `by read` streaming rewrite equations (`Paged::{write_append,says_number,says_error}`, `InBytes::*`, `Text::some_of`).
   - Updated `bench/programs/grep_word/grep_word.hthr`, `bench/search/near.hthr`, and `docs/native/compiler-design.md`.
