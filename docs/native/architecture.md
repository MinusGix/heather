# Native Compiler Architecture (Current State)

Updated **2026-12-16**. See the [priority graph and parallel work](priorities.md).

A one-page map of Heather's **actual** native compilation pipelines today,
replacing the need to piece together state across the 40 historical design
notes and roadmaps in `docs/native/`. For high-level priorities and cross-area
dependencies, see [`docs/research-tree-map.md`](../research-tree-map.md).

---

## 1. The Stack at a Glance

Runtime span programs still optimize FunctionIR before translation.
Owned programs reach the same IR through placement. Both use the
[shared optimization schedule](optimizer-design.md#completion-through-optimization)
before register planning and checked machine lowering. See the [scanner example](optimizer-design.md#worked-example-for-the-scanner-guard)
for how this affects branch selection and bounds checks.

The [shared word emitter](../../lib/native/backend/backend_words.hthr)
owns register contents, value facts, placement operations and instruction
proofs. It consumes the common `Node`, `Port` and `Valuation` definitions.
Production certificates use `backend_words::File` and `backend_words::Place`.
The [straight-line adapter](../../lib/native/function_ir/function_ir_lower.hthr)
re-exports those same declarations for existing fixtures and adds
`Region::lower` and its correctness proof. Production support excludes
the adapter. Branch and call lowering still share `function_ir_lower_calls`.

```text
   (A) Primary Path: `owned fn`                        (B) `runtime fn` (all linked programs share lowering)
   ────────────────────────────                        ───────────────────────────────────────────────────────────
   owned fn (lib/lang/ownership/owned.hthr)            runtime fn (lib/native/runtime/)
     │ reflect → Body / Stmt (level 1 meaning)           │ reflect → FunctionIR
     ▼                                                   ▼
   checker.hthr (zero-axiom check_sound → level 2)     function_ir_replay / optimize (plan replayer + RuleEntry)
     │                                                   │
     ▼                                                   ├──► function_ir_reference ──► differential tests
   placement.hthr (zero-axiom placement_sound)           │
     │                                                   │
     │             ┌── bytes_level_from_function_ir ◄────┘  (17/17 linked programs)
     ▼             ▼
   ┌────────────────────────────────────────────────────────────────────────────┐
   │  CANONICAL IR: `bytes_level` (`lib/native/bytes_level/`)                   │
   │  • Pure word ops (`Compute` = FunctionIR word nodes)                       │
   │  • First-class references (`Loc`), byte `Heap`, `Load`/`Store`/`Offset`    │
   │  • Heap allocation (`Alloc`), plain loops, general recursion, Linux `Sys`  │
   │  • One fuel-monotone `run`, one refinement relation `Refines(p, q)`        │
   │  • Shared optimizer replay (`bytes_level_pipeline`)                       │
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

The two front ends reach the same machine model. They make different
claims about their source.

- **Owned functions** · `EndToEnd` starts at the reflected program. A
  [source proof](../../lib/lang/ownership/owned_pin_auto.hthr) checks the
  result and write-back at declared input and output encoders. The CLI
  [composes the proof](../../crates/cli/src/owned/entry.rs) with the actual
  placement, optimizer replay and public adapter. `SpecTotal` discharges
  the reflected preconditions. All 85 linked owned exports supply both
  proofs. A [separate client test](../../crates/cli/tests/linked_exports.rs)
  checks for an equation that spells out the source call independently.
  Higher-level properties such as map laws require their own proofs.
- **Runtime functions** · The generator proves an evaluation or file
  update equation at the source function. For each linked program the kernel
  also checks translation, completion, placement, code and public labels.
  An optimization must [preserve the executable result](../../lib/native/function_ir/function_ir_eval_rewrites.hthr).
  A [writer](../../lib/native/bytes_level/bytes_level_from_function_ir_write.hthr)
  must preserve the sizes of all buffers and agree on every byte.
- **System V** · All 85 linked owned exports have checked public adapters.
  These include [direct entry](../../lib/native/bytes_level/bytes_level_sysv.hthr),
  [normalized stack arguments](../../lib/native/bytes_level/bytes_level_sysv_many.hthr)
  and [three to nine scalar results](../../lib/native/bytes_level/bytes_level_sysv_wide.hthr).
  The compiler also checks [guarded calls](../../lib/native/bytes_level/bytes_level_sysv_guard.hthr)
  with [private arrays and stack words](../../lib/native/bytes_level/bytes_level_sysv_array_stack.hthr),
  including [hidden destinations](../../lib/native/bytes_level/bytes_level_sysv_array_wide.hthr)
  and [mixed borrowed results](../../lib/native/bytes_level/bytes_level_sysv_view.hthr).
  [Window pins](../../lib/lang/ownership/owned_pin_window.hthr) relate the
  returned bounds and implicit lengths to source slices. Reading through
  a returned address requires a live loan. A [borrowed record](../../lib/_tests/lang/ownership/owned_record_view_tests.hthr)
  returns one address with no length. The source pin checks both fields,
  the adapter proof checks the address slot, and a [held-loan proof](../../lib/_tests/native/bytes_level/bytes_level_sysv_view_tests.hthr)
  lets a caller read the original bytes under the lending conditions.
  The compiler emits the same adapter bytes the certificate checks.
  For unguarded calls, the [placed frame proof](../../lib/native/bytes_level/bytes_level_placed.hthr)
  accounts for the selected private frame and its callees. The caller
  still supplies the entire argument area. [Incoming loads](../../lib/native/bytes_level/bytes_level_incoming_copy.hthr)
  skip unused words. The Rust generator rejects uncertified assembly
  and inconsistent stack headers. Runtime entries have separate
  [offset and memory contracts](../../lib/native/function_ir/function_ir_sysv_spans.hthr).
  Assembly, linking and loading remain assumptions.
- [The default evaluator](../../lib/native/bytes_level/bytes_level.hthr)
  [resolves each routine](../../lib/native/bytes_level/bytes_level_resolve.hthr)
  before execution. Both `run` and `run_peak` use the same scalar layout.
  When the [width check](../../lib/native/bytes_level/bytes_level_widths.hthr)
  passes, the frame stores one word per source id. A mixed routine
  [assigns scalar slots per id](../../lib/native/bytes_level/bytes_level_slots.hthr).
  Each assignment reads the old frame before replacing any slots.
  Binding a word, loading or receiving a syscall result replaces only
  its destination row. Stores and copies keep every row. References
  stay separate in both layouts.
  - [Width analysis](../../lib/native/bytes_level/bytes_level_demands.hthr)
    starts at word results, branch bits, loop turns, effectful operations
    and partiality checks. It propagates each demanded width backwards
    through the producers of that id. The optimizer uses the same analysis.
    A dead result needs no slots. A dead division still checks the divisor.
  - [Completeness](../../lib/native/bytes_level/bytes_level_demands_sound.hthr)
    follows from a finite bound on distinct (width, id) pairs. Each changing
    round adds a new pair. The first stable round covers every producer.
    The result is the least set closed under these demands that contains
    the root reads. Both arms of a branch contribute even when a particular
    run takes just one.
  - [`Routine::slot_plan_complete`](../../lib/native/bytes_level/bytes_level_slots_check.hthr)
    proves the indexed slots cover every read for arbitrary natural-number
    ids. Compact checks, mixed slots and optimizer replay share the
    [same index](../../lib/native/bytes_level/bytes_level_agree.hthr).
    Mixed routines use this plan directly. [Execution and depth](../../lib/native/bytes_level/bytes_level_resolve_sound.hthr)
    agree with the [reference specification](../../lib/native/bytes_level/bytes_level_views.hthr)
    for every program, fuel, entry, argument list, heap and world.
  - [Native lowering](../../lib/native/bytes_level/bytes_level_words_lower.hthr)
    uses one [call and stack proof](../../lib/native/bytes_level/bytes_level_words_return.hthr)
    for both layouts. Each dispatch selects the same [frame](../../lib/native/bytes_level/bytes_level_native_frame.hthr)
    for the return, stop and depth obligations. A compact caller can
    enter a mixed callee and vice versa.
  - [Mixed frames](../../lib/native/bytes_level/bytes_level_slots_frame.hthr)
    supply the emitter with the value of each live operand from its
    own slot. The emitter also asks for equations for dead instructions
    and unused parameters. The proof completes those missing observations
    from a witness for the current body, keeping its scalar callee callbacks.
    This adds no slots or instructions. The emitter still checks whether
    it can place each operation at its requested width.
  - [Runtime certificates](../../crates/cli/src/native/verified/shared.rs)
    use `Program::placed_scalar_tracks` for mixed translations. For a
    compact translation, `width_cons` joins each checked head to the
    proof for its exact suffix. The kernel checks the translation and
    placement in both cases. [Completion transport](../../lib/native/bytes_level/bytes_level_completion.hthr)
    lets every exported entry use the optimized program's `PlacedTracks`
    proof with its exact code and room table. Recursion by levels has
    its own proof.
  - [Public contracts](../../lib/native/bytes_level/bytes_level_routines.hthr)
    use the scalar induction for guarded programs and arena allocation.
    [Emission](../../lib/native/bytes_level/bytes_level_emission.hthr)
    supplies the instruction and placement facts. The optimizer and
    FunctionIR translation still use the reference semantics to compare
    programs that may give different widths to the same id.
  - [Scalar leaf lowering](../../lib/native/bytes_level/bytes_level_words_leaf.hthr)
    derives the register assignment from the final scalar locals. Fresh
    ids let it walk that assignment back through the leaf. An arithmetic
    node needs its result equation only at its declared width. A reference
    contributes its address. This supplies the existing x86 emitter with
    its facts, including for fused operations.
  - [Structured lowering](../../lib/native/bytes_level/bytes_level_words_body.hthr)
    uses the same register assignment across a sequence and the selected
    branch arm. Fresh ids keep the condition's low bit stable. Every loop
    pass gets a fresh assignment. Only the words selected by `Again` or
    `Leave` cross its boundary. Calls bind returned words and references
    in the caller's scalar locals.
  - [Stops](../../lib/native/bytes_level/bytes_level_words_stop.hthr)
    cover exits and fuel exhaustion, including a completed prefix followed
    by a stopped call or pass. [Routine proofs](../../lib/native/bytes_level/bytes_level_words_return.hthr)
    use these facts and the completed runs directly for fixed placements
    and guarded calls.
  - [Scalar call depth](../../lib/native/bytes_level/bytes_level_words_peak.hthr)
    counts the return address on entry to a call. Sequences and loop passes
    take the maximum along the executed path. [Guarded lowering](../../lib/native/bytes_level/bytes_level_words_lower.hthr)
    uses `stop_rooms(f, peak)` to cover both frame use and the callee's
    entry check. `lower_tracks` allows a guard stop with an I/O prefix
    when room is short. `lower_tracks_at` rules it out at the full bound.
    Fixed placements use a constant room table. A separate
    [compatibility proof](../../lib/native/bytes_level/bytes_level_words_peak_sound.hthr)
    proves equal peaks and equal room requirements for every checked run.
  - [Memory instructions](../../lib/native/bytes_level/bytes_level_views.hthr)
    carry a byte count and two ids. A load zero-extends 1, 2, 4 or 8 bytes
    to a word. A store takes the low bytes of a word. The checker verifies
    the byte count and the reference and word operands. The
    [translator](../../lib/native/bytes_level/bytes_level_from_function_ir.hthr)
    uses its reserved address and word temporaries for narrower FunctionIR
    values. A four-byte swap now has this shape.

    ```text
    Load(4, w, p) → Resize(64 → 32) → ByteSwap(32) → Resize(32 → 64) → Store(4, q, x)
    ```

    Eight-byte transfers skip both conversions. [The proof](../../lib/native/bytes_level/bytes_level_from_function_ir_sound.hthr)
    tracks the heap and every original local across the extra instructions.
    [Forwarding](../../lib/native/bytes_level/bytes_level_replay.hthr) a
    narrow reload truncates and extends the stored word through a temporary
    that replay checks is dead.
  - [Function::explicit_reads](../../lib/native/bytes_level/bytes_level_casts.hthr)
    starts above the function's ids and carries whole-word bindings through
    control flow. It converts narrow reads with a fresh `Resize` before
    extension and uses `node_demands` for arithmetic and comparisons. A repeated operand
    shares its temporary. Store indices stay at 64 bits. Branch conditions
    and loop exit tests read one bit. A join keeps only facts common to
    both arms.
    [`translate_words_same`](../../lib/native/bytes_level/bytes_level_casts_sound.hthr)
    proves that `translate_words` resolves every successful rewritten
    translation to a `ScalarProgram` with equal answers and call depths.
    `translate_direct` requests a compact `WordProgram` and can still fail
    its width check. The native compiler keeps its original translation.
  - For a [mixed-width shift](../../lib/_tests/native/bytes_level/bytes_level_casts_tests.hthr),
    the old 8-bit view shifts the low byte of the **input**. The pass
    retains the wide shift and computes the narrow shift separately when
    the input is still available. With 256 and a shift of four, these
    results are 16 and 0.
  - [`explicit_program_same`](../../lib/native/bytes_level/bytes_level_casts_sound.hthr)
    proves that applying the pass to every function preserves FunctionIR
    execution and definedness for any entry, arguments and buffers.
    [Fresh ids](../../lib/native/bytes_level/bytes_level_casts_fresh.hthr)
    leave every original local observable at every width. The
    [region proof](../../lib/native/bytes_level/bytes_level_casts_regions.hthr)
    tracks whole words through branches, loop passes and calls. A short
    return can leave a destination unchanged, so only a guaranteed write
    can restore a lost whole-word fact.
- [Checked copy selection](../../lib/native/bytes_level/bytes_level_copy_select.hthr)
  and [execution](../../lib/native/bytes_level/bytes_level_copy_run.hthr)
  cover a scoped computation followed by a 16-byte copy. The proof derives
  the source window from the input and checks readability before choosing
  the transfer. Arbitrary `Copy` instructions still fail lowering.

| Surface / Artifact | Location | Verified Chain |
|---|---|---|
| **Linked Rust exports (`owned fn`)** | `crates/linked/generated/OWNED.tsv`, `owned.rs` (`uf_find`, `uf_union`) | `owned fn` → `placement` → `bytes_level` → `EndToEnd` → `_source_sysv_entry` at the public bytes. A safe wrapper also requires `_pres_total` (`SpecTotal`). |
| **Linked Rust exports (`runtime fn`)** | `crates/linked/generated/EXPORTS.tsv`, `exports.rs` (`sha256_*`, `sha512_*`, `scan_token`, `scan_tokens`, span helpers) | `runtime fn` → `FunctionIR` → shared bytes-level optimizer → x86 `.s`. All 17 linked programs go through `Program::lower`. Certificates cover 20 public System V labels, including all four labels on the reader scanner. |
| **Drop-in C `.o` replacements** | `examples/owned-native/dropin.hthr` (`memchr8`), `nested.hthr` (`sort_u64`), `crates/cli/tests/native_dropin.rs` | `compile-owned --asm` → GNU `as` → `.o` linked behind libc's `memchr` signature (20k differential tests + `qsort` comparison). |
| **Foreign `.o` lifting & Mode 1 equivalence** | `crates/cli/src/lift_obj.rs`, `examples/owned-native/{mode1,mode1_loop}.hthr`, `crates/cli/tests/native_lift_obj.rs` | Real Ubuntu default-flag `gcc -O2` leaves & byte-scan loops lifted & checked through `assemble` by `refl`; straight-line Mode 1 (`max_u64` via `by bv_decide()` + auto counterexample) and looping Mode 1 (`sum_bytes` via `x86_64_loop_runs.hthr`). |
| **Imperative `owned fn` kernels & Linux ELF filters** | `examples/owned-native/{arith,filters,kernels,nested,records}.hthr` | Loops (`while`/`for`, auto-`decreases`), `xs[i]` auto-bounds, `/`/`%`, `.as_u8()` casts, flat enums, `match`, packed `List<Tok>`, `wc_c` / `cat` / `untab` static ELFs. |
| **Legacy GNU tool corpus** | `lib/native/native_tools.hthr` (`cat`, `head`, `yes`, `echo`, `tr`, `wc`) | `Source` → `native_compile*` → static ELF (regression corpus from `hih-tools`). |

---

## 3. Settled Direction & Where to Read Deeper

- **Shared backend** — the [translation theorem and checks](../../issues/bytes-level-translation.md) cover the linked corpus. Both CLI compilers and ELF workers, including manual placements, lower through `bytes_level`. The [optional reference compiler](../../lib/native/function_ir/reference/README.md) supplies old plans to the [comparison harness](../../scripts/bytes-level-compare). The production loader excludes it. [Memory accesses](../../issues/bytes-level-single-width-locals.md) now use one word at every transfer size.
- **Dynamic allocation** — `Fresh`, arena lowering and `EndToEndArena` support [vector growth and rehash demos](../../lib/native/data/poly_arena_containers_native.hthr). Reusable growth operations and general rehash preservation remain open.
- **Deep-dive living specs (authoritative):**
  - Principles: [`docs/compilation-vision.md`](../compilation-vision.md)
  - Ownership & 3-level stack: [`docs/language/ownership-design.md`](../language/ownership-design.md)
  - `compile-owned` CLI & certificates: [`docs/native/owned-native-cli.md`](owned-native-cli.md)
  - Proved optimizer design & consolidation: [`docs/native/optimizer-design.md`](optimizer-design.md)
  - Two-anchor verified drop-in `.o` design: [`docs/native/verified-drop-in-equivalence-design.md`](verified-drop-in-equivalence-design.md)
