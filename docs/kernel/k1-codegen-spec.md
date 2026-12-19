# K1 extraction and the relocatable object contract

Proposal against `def72bcab`. Start with one pure export and one x86-64
Linux target. A backend can emit a usable object before anyone proves its
correctness. Reserve **verified replacement** for a theorem covering the
actual bytes, adapter and caller contract. No new trusted K1 primitive.

## What must survive the port

Physical lines at this revision include comments and tests.

| Existing path | Contract to preserve |
| --- | --- |
| `crates/elab/src/datarepr.rs` (2,793) | Generates ordinary checked declarations for a carrier, abstraction, invariant and operations keyed by the inductive instantiation. |
| `crates/elab/src/function_ir_source.rs` (114) and `function_ir_cert.rs` (1,535) | Untrusted reflection of word functions and rendering of region certificates. Region validity alone cannot establish source semantics. |
| `crates/cli/src/native.rs` (2,647) and `crates/cli/tests/native_dropin.rs` (395) | The drop-in test invokes `compile-owned --asm`, checks the EndToEnd report, assembles with GNU as and links C clients for search, sort and CRC. |
| `crates/cli/src/audit_obj.rs` (822) | Separates lifting exact bytes from checking a named contract with axioms denied. |

[Native architecture](../native/architecture.md) places ownership checking
and placement above the byte heap machine in
`lib/native/bytes_level/bytes_level.hthr`. Preserve its word, memory and
frame semantics when lowering. The contracts in
`lib/lang/ownership/{spec_world,owned_spec}.hthr` and machine model in
`lib/std/arch/x86_64/x86_64_stack.hthr` are porting references. Their legacy
proofs do not certify a new extractor or arbitrary backend.

## Input and erasure

Accept a checked declaration stream, export roots, target profile and
representation table. Replay first. Retain the original checked bodies and
nominal descriptors alongside the checked prefix. `crates/k1/src/lib.rs`
(242 lines) stores a non-reducible Def as Kind::Opaque, losing the body.
`crates/k1-arena/src/replay.rs` (229) returns counts. Neither interface alone
supplies extraction input. Provide one read-only view of nodes, binders,
types and declaration roles for both stores. Relocate slots to stable
identities before caching. Reject holes, missing computational bodies,
unapproved dependencies and unresolved representations. Track assumptions
through **all** dependencies, including erased proofs and layout facts.

For each reachable specialization compute a runtime shape and a live
binder mask. Seed demand from results and effects. Propagate backwards
through calls, captures, fields, branch tests and recursive groups to a
fixed point. Keep a source-binder to optional runtime-local map. Rewrite
definitions, partial applications and callers with the same mask. Specialize
type arguments before deleting them. Reject unbounded specialization or
a live type case with no finite representation plan. Require equal branch
join shapes or an explicit checked tagged representation.

Use the implemented rules in `crates/k1/src/{expr,check,reduce,nominal}.rs`
(309, 311, 198, 444 lines) over the draft [K1 spec](k1-spec.md).

| Checked form | Runtime rule |
| --- | --- |
| Sort, Pi, Sigma, type constructors, levels, motives | Consume as static information. Erase type and universe parameters after specialization. Retain value indices used by computation, including step arguments. |
| Var, Const, Lam, App | Look up live slots. Lift lambdas with their live free variables. Direct-call known saturated functions. Capture supplied arguments for partial calls and apply excess arguments to the result. |
| Pair, Fst, Snd, Triv | Pack live components in declaration order. Remap projections. Zero components give unit, one can use its carrier internally. |
| Id, Refl, J | Erase path evidence only with a checked transport rule. For J on known Refl emit the base. For open J require a proof that transport preserves the runtime relation for the whole motive, else reject. Equal byte sizes alone are insufficient. |
| SEq, SRefl, Squash, MkSquash, ElimSquash | Erase strict evidence and packed witnesses. ElimSquash returns another Squash. No payload escapes. |
| Empty, SEmpty, ElimEmpty, ElimSEmpty, UnsquashEmpty | There is no general Unpack node. UnsquashEmpty only yields Empty. Eliminate dead edges with a checked impossibility proof. Reject reachable absurdity, including at an unchecked FFI boundary. |
| IndBlock | Resolve Const spines via Kind::Ctor and Rec. Keep the constructor tag when observable, live fields and any needed parameter values. Switch on the target and supply the chosen minor its retained fields and demanded IHs. For recursive function fields delay the IH under its telescope. |
| CoIndDecl | Corec packages state, live indices, captures and a step table. Proj alone calls its selected step. Wrap recursive results as new states under the same table, delaying telescope arguments. Specialize a known table to direct calls. |
| Zero, Succ, NatLit, ElimNat | Use mathematical naturals. Lower iteration to a loop carrying predecessor and accumulator when strict evaluation is justified. Preserve delayed recursive results otherwise. |

K1 has no impredicative Prop or blanket irrelevance for Id. A nominal
“proof” can be inspected by Rec. Drop a field only if its uses disappear
or a checked representation lemma makes them irrelevant. In particular
ordinary Acc can drive recursion. Removing the witness requires proving
the replacement loop computes the same result and terminates on the
specified inputs. Keep type checking and conversion unchanged.

## K1-IR v1

A monomorphic, simply typed block language. Number functions, layouts,
blocks and locals with checked u32 indices. Blocks take typed parameters
for joins. Every local has one definition dominating its uses. One module
owns the following tables, with an explicit version and target layout.

```text
Shape  = Unit | World | Nat | Word(width) | Ref(region, permission, layout)
       | Record(layout) | Sum(layout) | Closure(signature)
Layout = fields[Shape] | variants[(tag, fields[Shape])]
Fn     = (signature, captures[Shape], entry, blocks[])
Block  = (params[Shape], bindings[(local, Shape, Op)], Term)
Op     = literal | word(op,args) | nat(op,args) | pack(layout,tag?,args)
       | field(value,index) | close(fn,captures) | call(fn,args) | apply(value,args)
       | foreign(import,world,args) | offset(ref,bytes) | load(ref) | store(ref,value) | reserve(region,size,align)
Term   = return(value) | jump(block,args) | switch(value,arms,default)
```

Define a deterministic interpreter over locals, an explicit call stack and
region-indexed byte arrays. Pure ops leave memory unchanged. Sequence memory
ops in binding order. Validate arity, widths, switch coverage, variant
refinement before projection, initialization, alignment, bounds and live
permissions. An invalid access is a fault and a failed verification goal.
Fuel exhaustion is inconclusive. Cyclic data layouts require indirection.
Closures are code plus environment. A thunk is a nullary closure. Represent
a dynamic step table as a record of closures. First-order targets must
specialize or defunctionalize every indirect call. Keep foreign effects in
separately specified imports with explicit world transitions. Each foreign
call consumes one World token and returns a fresh one alongside its result.
Exclude foreign calls from pure exports.

NatLit has a u64 payload, yet Succ can exceed it. Use an unboxed u64 Nat
only under a proved bound on **all** intermediates. Otherwise use an exact
limb implementation in a hosted profile or reject the specialization.
BitVec and u8/u16/u32/u64 are proposed library representations. Require a
checked abstraction and operation lemmas for each width. Use unsigned
modulo arithmetic, explicit signed operations, zero for logical shifts by at least the width and
checked division preconditions. Mask narrow results. Reject unsupported
widths until a limb lowering exists. Never inherit C undefined behavior,
LLVM poison or accidental truncation.

## Export manifest and Linux profile

Pin each export to source identity and specialization, layout proofs, IR
version, target triple, endianness, compiler flags, ISA, calling convention,
symbol name/version/binding, signature, allowed imports and section rules.
Record field offsets, size, alignment, padding policy, tag values, argument
classification, extension and return convention including hidden pointers.
Generate C declarations and static assertions for size, alignment and
offsets against the target headers. Start with integers and pointer-length
spans. Pass C structs by pointer until aggregate classification is supported.
Do not expose internal tags, closures or Rust layout.

Specify valid ranges, zero-length/null policy, address arithmetic, overlap,
initialization, ownership transfer, error results, observable writes and
frame conditions per symbol. Shared inputs permit reads. An exclusive span
has one live writer and no conflicting reader. Thread permissions through
branches and calls, return or consume each unique owner once. Reject escaping
stack references. Prove these facts or enforce them in the adapter before
calling the core. Raw pointer validity remains a caller precondition.

* **Kernel leaf** uses registers, bounded stack and caller buffers only.
  No heap, GC, RC, libc, TLS, unwinding, implicit helpers or syscalls.
  Check the complete call graph and generated object for stack bounds,
  imports, red-zone use and forbidden instructions. Pin Kbuild configuration,
  instrumentation, stack alignment, callee saves and architecture restrictions
  including no red zone on x86-64. Require target build and objtool checks
  where enabled. A Rust shim must be freestanding `no_std`.
* **Explicit arena** takes caller storage, capacity and cursor. Checked
  aligned bump allocation returns a defined error on exhaustion. Prove
  lifetimes through reset and specify partial writes on failure. Kernel
  callers opt in via the signature. No hidden fallback allocator.
* **Hosted** may use explicit retain/release for shared acyclic objects
  behind a separate runtime ABI. Reject cycles or give them region ownership.
  No managed handle crosses the C boundary.

First fixture from `examples/owned-native/dropin.hthr` and
`native_dropin.rs:88–102` is `memchr8(s, s_len, c, n) -> u64`.
The C adapter for `memchr(const void *, int, size_t)` passes n twice,
narrows c to a byte and returns `s+k` for k < n, otherwise null. Prove
first match or n, no out-of-range read, no writes and the pointer result,
including n = 0. The existing test adapter increments a counter. Exclude
that instrumentation from a no-write replacement. Test boundary lengths,
high bits of c and duplicate hits with builtins disabled.

## Evidence attached to an object

Expose one backend operation `emit(validatedIR, manifest) -> (object, evidence?)`.
C, LLVM, Cranelift or a port of the bytes-level lowering may propose code.
Keep optimization plans, serializers and backend choice outside K1. Use
canonical length-bounded tables and a small interpreter as the first
Heather-in-Heather replacement. Verify in layers.

1. **Extraction.** For each export and inputs related by the representation
   invariant, prove IR execution terminates without faults and yields a
   related source result and allowed memory trace. Use pointwise application
   for closures and finite projection traces for coinduction. Recheck proof
   terms against the exact source and IR literals.
2. **Object.** Parse ELF relocatable sections, symbols, imports, addends and
   relocations. Bind the theorem to actual code and data bytes including
   adapters, entry offsets and permitted link placements. Check relocation
   ranges and resolution, rejecting unsupported records. Prove machine
   execution implements the IR relation, restores the ABI frame and respects
   the stack budget for every allowed placement. Revalidate after linker
   rewrites or exclude them. Assembly text or a digest alone cannot do this.
3. **Replacement.** Under the published precondition, every allowed call
   must return with an allowed observation (result, visible memory and effect
   trace). For binary refinement show replacement observations are a subset
   of the original's allowed observations on that domain. Two total proofs
   against a common deterministic observable spec suffice. A loose common
   postcondition does not. Bind the original theorem to the actual foreign
   bytes too. Report stronger preconditions and unproved shims explicitly.

Follow [the legacy drop-in design](../native/verified-drop-in-equivalence-design.md).
Require axiom-free replay for unconditional claims. List modeled hardware,
loader and environment assumptions. Label output with missing proofs as
experimental and report exactly which layers checked.

## Decisions before porting lib/

| Freeze now | First acceptance test |
| --- | --- |
| Relevance, open J restrictions, opaque-body retention and specialization keys | Reject live axioms and unsupported transports. Erase a proof field while preserving a computed index. |
| Exact Nat versus bounded words, BitVec corner cases and representation obligations | Compare max-u64 successor, wraparound, wide shifts and zero divisors to their source contracts. |
| Ownership, error and effect signatures, C layout and target profiles | Link the search adapter, then a mutable sort span and a padded struct. Reject overlap violations, layout drift and implicit runtime calls. |
| Observable behavior, proof scope and versioned evidence format | Mutate a byte, symbol, relocation and precondition independently. Each must invalidate the corresponding claim. |

Before selecting an optimizing backend, run closed examples through
`k1::Env::whnf` recursively on demanded fields, the IR interpreter and
linked harness. Compare decoded outputs, finite stream prefixes and memory
frames. Include partial applications, mutual recursion and erased arguments.
Treat timeouts as unresolved. Differential agreement is a regression gate.
The proof obligations above remain for each verified export.
