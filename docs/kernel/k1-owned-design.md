# `heather-owned` — from a pure declaration to a certified System V export

**Proposal for [the K1 cut list, §4](k1-language-cut-list.md#4-separate-crates-heather-owned-typed-generate-and-c99-codegen).** At `b63c8313b`, `rg -l '^owned fn' lib | wc -l` finds 92 files. Preserve the single source definition. An `owned fn f` gives clients a checked pure K1 function `f` and, on successful certification, a generated `Compile(f, obj)` instance carrying `EndToEnd` for the exact object and entry symbol. Pure evaluation and proofs about `f` remain available if native compilation fails.

## Who owns each step?

| Component | Receives | Produces |
|---|---|---|
| Surface adapter and pure elaborator | Definition with spans and binder positions | Checked pure declaration and body, plus separate ownership annotations keyed by binder and expression IDs. Model mutation as explicit input and output values in parameter order. |
| `heather-owned` (new sibling) | Checked prefix, function ID and instantiation, erased preconditions, annotation table, target ABI | Validated linear control flow, layout and call plan, proof obligations, candidate object and typed certificate declarations. No ownership rules in the kernel or math elaborator. |
| `k1-codegen` and object toolchain | Supported pure code and export plan | Strict freestanding C99, header and candidate object. Initially reuse the existing scalar and slice paths. |
| K1 library and `k1-arena` | Formal machine and memory semantics, exact object bytes, derivations for each pass | Replay the proof and check the instance at the requested type. Only the checked instance authorizes a certified export. |
| Driver | Export request and checked artifacts | Stage the object, header and certificate together. Recheck their binding on cache hits. Report the failing span or machine offset on refusal. |

The current [build driver](../../crates/k1-cli/src/build.rs) invokes `cc` or `gcc` on C99 at `-O2`. It does **not** validate the resulting machine instructions. Start with that path for compatibility. Keep the compiler, optimizer and Rust certificate producer outside the proof's trusted base.

## Input contract and validation

| Input | Required check | Consequence |
|---|---|---|
| Checked declaration and body | Resolve all IDs in the same prefix. Fix universe and data instantiations, callee contracts and termination evidence. Check the pure types of the result and each returned mutable component. | Reject opaque bodies without a checked implementation, unsupported higher-order data and unbounded loops. |
| Proof binders, including `∥P∥` (`Squash P`) | Record the exact proposition and binder dependencies before erasure. Require a checked erasure argument for plain proofs. Use squash only through legal eliminations, with a proved decision or recovery lemma where required. | No proof words in the ABI. Keep the premise in the theorem. Remove a guard only with evidence for that index and current slice length. A public checked wrapper must establish any premise it does not require from its caller. |
| Ownership and layout table | Match each move, shared view, `&mut`, subrange and stack allocation to a typed place. Specify element width, alignment, length, capacity, lifetime and result provenance. | Reject stale annotations, unsupported representations and escaping local storage. Carry required disjointness and span validity into the call contract. |

Track each place as available, moved, shared or exclusively lent, with regions expressed as allocation plus byte intervals. A move consumes the owner. An exclusive loan suspends the parent until the last use of the reborrow. Overlapping live regions require shared reads or a disjointness proof. Reject use after move, conflicting writes and partial initialization. At joins reconcile initialization and outstanding loans on **every** incoming edge. Require a loop invariant or tail call to restore the ownership state, with a checked decrease. Calls transfer only the regions in the callee contract and return the promised owners. Emit evidence for the frame of untouched memory.

[Erased-proof fixtures](../../lib/_tests/lang/ownership/owned_erased_proof_tests.hthr) give precise acceptance tests. Counts below are reflected IR parameters before ABI expansion.

| Function | Parameters after erasure | Joins / length reads | Reason |
|---|---:|---:|---|
| `get_unchecked` | 2 | 0 / 0 | The caller supplies the index bound. A slice and an index occupy three machine words. |
| `copy_at` | 3 | 0 / 0 | Both bounds follow from the conjunction. The two mutable spans still require exclusive access. |
| `copy_half` | 3 | 1 / 1 | Only the source bound is known. Retain the destination check. |

## Lowering and proof obligations

| Step | Representation | Evidence |
|---|---|---|
| Slice | [`AbiType::U64Slice`](../../crates/k1-codegen/src/c99/exports.rs) recognizes a list of kernel naturals. Pass `const uint64_t *` and `size_t` in elements. A null pointer requires length zero. Slice results use `out, capacity` and return elements written. | Relate each word to its pure value. Check alignment, accessible extent, nonwrapping byte arithmetic and capacity. Extend to writable spans only after proving the update and frame. |
| Structure of arrays | Flatten records into field buffers with a common logical length and a fixed field order, as in [native containers](../../lib/native/data/poly_soa_containers_native.hthr). | Zipping the buffers reconstructs the logical sequence. A field write preserves all other fields and rows. |
| Stack arrays | Lower `List::on_stack(v, N)` to private aligned scratch, with checked constant size and initial fill. Follow [stack fixtures](../../lib/_tests/lang/ownership/owned_stack_tests.hthr) for width, frame limit, recursion and escape refusals. | Prove definite initialization, sufficient stack, separation from caller data and no returned stack pointers. Count padding, spills and outgoing calls. |
| System V AMD64 | Assign integer words to RDI, RSI, RDX, RCX, R8, R9, then stack slots. Return a scalar or count in RAX. Align RSP to 16 bytes before calls. | Model entry, return address, stack restoration and callee-saved registers. Prove the observable return value, writable memory and unchanged frame. |

### What the certificate must establish

For every permitted placement and initial state satisfying the ABI, representation and erased premises, executing the exported symbol **returns** with a result and mutable outputs representing the pure application of `f`. Execution respects memory permissions, preserves the frame and meets the calling convention. Include sufficient resources and arithmetic bounds explicitly. A possible trap on a valid input defeats this statement. Use a separate specified error result or refuse certification.

1. Encode the object bytes, symbol, ABI and layout as K1 data. Check ELF section bounds and entry selection inside the proof. Initially accept only self-contained code with no relocations or external calls. Later quantify over permitted relocations, data and linked callee contracts as in [placement soundness](../../lib/lang/ownership/placement_sound.hthr).
2. Compose checked lemmas from pure evaluation through erasure, ownership, layout and machine execution. Validate the **actual** instruction stream against the plan, including branches, loop invariants and termination. A C-level proof alone leaves the compiler step open.
3. Build typed arena declarations for the evidence and `Compile` instance. Replay with zero axioms, compare the conclusion with the driver's expected `EndToEnd(f, bytes, symbol, ABI, premises)`, and compare the delivered bytes exactly. A digest only indexes the cache. Changing an instruction, symbol, premise or layout must invalidate reuse.

## Rollout gates

| Phase | Deliverable | Exit test |
|---|---|---|
| 0 | Existing `heather-k1 build <file> --export <fn> --obj <out.o> --header <out.h>` with `U64Slice` | Run a C caller against the [reverse sum loop](../../crates/k1-codegen/src/c99/fast.rs), including empty spans and overflow. Label these objects uncertified. |
| 1 | Certify one read-only sum export | Require representable inputs and a sum fitting `u64`. Prove the accumulator equals the consumed suffix sum, the remaining length decreases and the overflow trap is unreachable. Replay independently and reject a mutated object. |
| 2 | Erased bounds and mutable spans | Match all three IR fixtures, prove returned heap updates and reject aliased `copy_at` arguments. |
| 3 | SoA, stack arrays and linked calls | Replay a container update and a stack-table example. Reject escaping scratch, excessive frames and unproved relocations. |
