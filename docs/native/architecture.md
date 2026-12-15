# Native Compiler Architecture (Current State)

Last updated: **2026-12-15** (`305b040ac`). See the [priority graph and parallel work](priorities.md).

A one-page map of Heather's **actual** native compilation pipelines today,
replacing the need to piece together state across the 40 historical design
notes and roadmaps in `docs/native/`. For high-level priorities and cross-area
dependencies, see [`docs/research-tree-map.md`](../research-tree-map.md).

---

## 1. The Stack at a Glance

```text
   (A) Primary Path: `owned fn`                        (B) Legacy Path: `runtime fn` (converging onto bytes_level)
   ────────────────────────────                        ───────────────────────────────────────────────────────────
   owned fn (lib/lang/ownership/owned.hthr)            runtime fn (lib/native/runtime/)
     │ reflect → Body / Stmt (level 1 meaning)           │ reflect → FunctionIR
     ▼                                                   ▼
   checker.hthr (zero-axiom check_sound → level 2)     function_ir_replay / optimize (plan replayer + RuleEntry)
     │                                                   │
     ▼                                                   ├──► (old) function_ir_lower ──► x86/ELF / crates/linked
   placement.hthr (zero-axiom placement_sound)           │       (being retired: issues/bytes-level-translation.md)
     │                                                   │
     │             ┌── bytes_level_from_function_ir ◄────┘  (fits all 17 linked programs)
     ▼             ▼
   ┌────────────────────────────────────────────────────────────────────────────┐
   │  CANONICAL IR: `bytes_level` (`lib/native/bytes_level/`)                   │
   │  • Pure word ops (`Compute` = FunctionIR word nodes)                       │
   │  • First-class references (`Loc`), byte `Heap`, `Load`/`Store`/`Offset`    │
   │  • Heap allocation (`Alloc`), plain loops, general recursion, Linux `Sys`  │
   │  • One fuel-monotone `run`, one refinement relation `Refines(p, q)`        │
   │  • Proved plan-replayer optimizer (`bytes_level_replay/search`, PR #930)   │
   └────────────────────────────────────────────────────────────────────────────┘
                                     │
                 untrusted register planner (`bytes_level_plan.hthr`)
                 checked by proved lowering (`bytes_level_lower.hthr`)
                                     │
                                     ▼
   ┌────────────────────────────────────────────────────────────────────────────┐
   │  x86-64 Machine Model & Contracts (`lib/std/arch/x86_64/`, `lib/std/os/`)  │
   │  • 120+ canonical GNU `as` forms (`x86_64.hthr`, `x86_64_memory_operand`)  │
   │  • `EndToEnd` at the reflected program (`owned_spec.hthr`, `spec_closed`) │
   │  • `linux_x86_64_wp.hthr` + `elf64.hthr` + coinductive `CoTree`/`Eutt`     │
   └────────────────────────────────────────────────────────────────────────────┘
         │                           │                            │
         ▼                           ▼                            ▼
   Static Linux ELF          System V `.s` / `.o`          Foreign `.o` Lifting
   (`compile-owned --elf`)   (`compile-owned --asm`,       (`heather lift-obj`:
   cat, untab, wc_c,         `crates/linked/generated/`    ELF bytes → `Prog`,
   self-allocating filters   via `OWNED.tsv` / `EXPORTS`   checked via `assemble`
   after Fresh Stage 5)      + libc drop-in `memchr`)      by `refl`, Mode 1 D3)
```

---

## 2. Native artifacts and proof boundaries

For `owned fn`, the default claim starts at the reflected program.
[Source pins](../../lib/lang/ownership/owned_pin.hthr) extend it to guarded
`List<u64>` reads and writes, [word folds](../../lib/lang/ownership/owned_pin_loop.hthr)
and [indexed updates](../../lib/lang/ownership/owned_pin_mut_loop.hthr)
on request. [Direct System V entries](../../lib/native/bytes_level/bytes_level_sysv.hthr)
cover fall-through at offset zero, including register extensions and up to
two full-width stack words. A [checked frame](../../lib/native/bytes_level/bytes_level_sysv_frame.hthr)
also covers a narrow seventh argument on a seven-word entry. The
[hidden result pointer proof](../../lib/native/bytes_level/bytes_level_sysv_sret.hthr)
covers a slice returning three words, including the result stores. Jumps and
other frame shapes remain outside the proof.
[Two worked examples](../../lib/_tests/lang/ownership/owned_pin_tests.hthr)
compose the source pin, `EndToEnd` and the adapter. `SpecTotal` discharges
the reflected preconditions. Functional properties such as map lookup laws
require their own proofs.

| Surface / Artifact | Location | Verified Chain |
|---|---|---|
| **Linked Rust exports (`owned fn`)** | `crates/linked/generated/OWNED.tsv`, `owned.rs` (`uf_find`, `uf_union`) | `owned fn` → `placement` → `bytes_level` → `EndToEnd` + closed-form `SpecTotal` (`spec_closed.hthr`); safe Rust wrappers emitted only when `<p>_pres_total` is kernel-checked. |
| **Linked Rust exports (`runtime fn`)** | `crates/linked/generated/EXPORTS.tsv`, `exports.rs` (`sha256_*`, `sha512_*`, `scan_token`, `scan_tokens`, span helpers) | `runtime fn` → `FunctionIR` + plan-replayer optimizer → x86 `.s`. All 20 entries across 17 programs also translate and lower via `bytes_level_from_function_ir.hthr`. |
| **Drop-in C `.o` replacements** | `examples/owned-native/dropin.hthr` (`memchr8`), `nested.hthr` (`sort_u64`), `crates/cli/tests/native_dropin.rs` | `compile-owned --asm` → GNU `as` → `.o` linked behind libc's `memchr` signature (20k differential tests + `qsort` comparison). |
| **Foreign `.o` lifting & Mode 1 equivalence** | `crates/cli/src/lift_obj.rs`, `examples/owned-native/{mode1,mode1_loop}.hthr`, `crates/cli/tests/native_lift_obj.rs` | Real Ubuntu default-flag `gcc -O2` leaves & byte-scan loops lifted & checked through `assemble` by `refl`; straight-line Mode 1 (`max_u64` via `by bv_decide()` + auto counterexample) and looping Mode 1 (`sum_bytes` via `x86_64_loop_runs.hthr`). |
| **Imperative `owned fn` kernels & Linux ELF filters** | `examples/owned-native/{arith,filters,kernels,nested,records}.hthr` | Loops (`while`/`for`, auto-`decreases`), `xs[i]` auto-bounds, `/`/`%`, `.as_u8()` casts, flat enums, `match`, packed `List<Tok>`, `wc_c` / `cat` / `untab` static ELFs. |
| **Legacy GNU tool corpus** | `lib/native/native_tools.hthr` (`cat`, `head`, `yes`, `echo`, `tr`, `wc`) | `Source` → `native_compile*` → static ELF (regression corpus from `hih-tools`). |

---

## 3. Settled Direction & Where to Read Deeper

- **Shared backend** — the [translation theorem and checks](../../issues/bytes-level-translation.md) cover the linked corpus. Production `compile-x86` still uses FunctionIR lowering. Migrate those exports before simplifying [local widths](../../issues/bytes-level-single-width-locals.md).
- **Dynamic allocation** — `Fresh`, arena lowering and `EndToEndArena` support [vector growth and rehash demos](../../lib/native/data/poly_arena_containers_native.hthr). Reusable growth operations and general rehash preservation remain open.
- **Deep-dive living specs (authoritative):**
  - Principles: [`docs/compilation-vision.md`](../compilation-vision.md)
  - Ownership & 3-level stack: [`docs/language/ownership-design.md`](../language/ownership-design.md)
  - `compile-owned` CLI & certificates: [`docs/native/owned-native-cli.md`](owned-native-cli.md)
  - Proved optimizer design & consolidation: [`docs/native/optimizer-design.md`](optimizer-design.md)
  - Two-anchor verified drop-in `.o` design: [`docs/native/verified-drop-in-equivalence-design.md`](verified-drop-in-equivalence-design.md)
