# Same C return, different machine interfaces

[libuv 1.52.1](https://docs.libuv.org/en/v1.x/misc.html#c.uv_buf_init)
warns callers not to depend on the order of `uv_buf_t` members.
Its constructor [`uv_buf_init`](https://github.com/libuv/libuv/blob/1cfa32ff59c076ffb6ed735bbc8c18361558661f/src/uv-common.c)
takes a `char *` and an `unsigned int`. It assigns both to a local
struct and returns the struct by value.

The four builds have byte-identical expanded **function definitions**.
All agree on a 16-byte result type with alignment eight. Even that
much agreement is insufficient to call a different build.

| x86-64 target | Field offsets and sizes | Where the arguments arrive | Where to find the result |
| --- | --- | --- | --- |
| Linux, [System V](https://gitlab.com/x86-psABIs/x86-64-ABI) | `base` at 0, eight bytes. `len` at 8, eight bytes. | RDI holds the pointer, ESI the length | RAX holds the pointer, RDX the zero-extended length |
| Windows, [Microsoft x64](https://learn.microsoft.com/en-us/cpp/build/x64-calling-convention#return-values) | `len` at 0, four bytes. `base` at 8, eight bytes. | RCX holds a hidden result address, RDX the pointer, R8D the length | In the caller's storage. RAX gives back its address. |

The length field resolves to `unsigned long` in both expansions.
On Linux it uses `size_t` in the record declaration and on Windows
it uses `ULONG`. The input is 32 bits in both. To see which widths
matter, try the length `0xffffffff`. On Linux a sign extension would
give 18,446,744,073,709,551,615. The checked answer is 4,294,967,295
on both systems.

## How the proof connects the files

1. [Find the inputs](../../examples/c/aggregate.py) in recorded CMake
   builds. Recheck the expansion and that the selected object is
   exactly the archive member. Save the unsigned typedef, struct
   declaration and definition separately. [Ask the same driver](../../examples/c/aggregate/probe.inc)
   about the signature, field types, offsets, alignment and sizes.
2. [Read the selected text](../../examples/c/aggregate/source.hthr)
   with Heather. The reader binds the formals and local, checks
   the spelling of the members and identifies the assignments.
   It accepts either order of the two fields. [Evaluation](../../examples/c/aggregate/value.hthr)
   begins with two uninitialized members. Reading back a struct
   with a missing field gives no result. Copying a pointer keeps
   its allocation identity and lifetime. The constructor never
   dereferences it, so null and one-past pointers are meaningful.
3. [Compute the ABI](../../examples/c/aggregate/lower.hthr) from the
   fields and the chosen data model. The System V case uses Heather's
   existing layout and return classifier. The Microsoft rule is
   restricted to these plain C records. Each result has to agree
   with the measurements. This step does not treat the source
   assignment order as a promise about the order of machine stores.
4. [Prove membership and execution](../../examples/c/aggregate/file.hthr)
   for each named symbol. The bytes below are the input to the
   decoder, grouped by instruction. The [generator](../../examples/c/aggregate_proof.py)
   proposes the run. The kernel checks it.

| Object | Bytes from entry through return |
| --- | --- |
| GCC 14.2, ELF | `89f0 4889c2 4889f8 c3` |
| Clang 22.1.8, ELF | `4889f8 89f2 c3` |
| MinGW-w64 GCC 14, COFF | `4889c8 448901 48895108 c3` |
| Clang 22.1.8, Windows GNU target, COFF | `4889c8 48895108 448901 c3` |

The two COFF objects write the two fields in opposite orders.
[Both proofs](../../examples/c/aggregate/windows.hthr) recover the
same fields and preserve the original bytes everywhere else. In
particular the four padding bytes at offsets 4 through 7 keep their
old values. That last property belongs to these instructions.
The C interface does not promise it. Clients should compare fields.

## What a caller can use

`Certificate::implements` quantifies over every valid pointer in the
model and every 32-bit length. It gives a terminating machine run,
the C value, its length as a number, and the [return relation](../../examples/c/aggregate/call.hthr).
The caller supplies the encoding of its pointers, the argument registers,
the loaded code and sound permissions, a low return address and clear
direction flag. The Windows proof needs the result storage apart from
the return slot. A real call must also provide suitable live storage,
alignment and the rest of the ABI. The proof grants no access through
`base`. Constructing a buffer is separate from using it for I/O.

The choice of target, preprocessing, binding the selected declarations
to the surrounding translation unit, correspondence of the measured
layout to the actual client and placing the code at the call address
remain explicit obligations. The Windows builds use the
[libuv compatibility flags](c-source-survey.md#what-worked-on-unchanged-sources)
and Wine. This run does not cover Microsoft's `cl.exe`.

## Independent checks

* Both proofs replayed in the arena kernel with zero axioms. At the
  original revision the two Linux objects used 18,006 declarations
  and 25,061 entries, the two Windows objects 18,016 and 25,071.
* In each profile the checker rejected three changes. Set the length
  to zero, replace the pointer with null, or exchange the declarations
  while keeping total size and alignment. The last case defeats a
  size-only ABI check.
* A [C client](../../examples/c/aggregate/caller.c) built by either
  compiler called the archive built by either compiler on the same
  ABI. Each run compared 34 choices of pointer with 131,076 length
  samples including repetitions and extremes. All **35,652,672**
  calls across the eight links returned the expected fields.
  The linked clients provide tests. The universal proof starts at
  the callee in the supplied object.

[Repeat the experiment](../../examples/c/README.md#compare-a-struct-return)
